// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: ButterSim argument/DTT/WAR/fan-tree allocation
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Mohammad A. Nili
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3BtrSimDAllocateArgs.h"

#include "common/V3BtrSimGraph.h"

#include <algorithm>
#include <map>
#include <set>
#include <sstream>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS
// and e.g. V3Gate.cpp/V3Order.cpp's own use of it) - toggle with '--debugi-V3BtrSimDAllocateArgs N'
// (or the coarser '--debug'/'--debugi N' for every pass at once). Kept as permanent UINFO
// instrumentation so argument/DTT/WAR/fan-tree allocation decisions can
// be inspected on any workload without adding ad-hoc debug prints.
//
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================

namespace {

constexpr int kMaxArgSlots = 5;  // 40 bytes / 8 bytes per register (Sec 5)
constexpr int kMaxParents = 8;  // Hardware fan-in limit (Sec 6)
constexpr int kMaxChildren = 64;  // Software fan-out threshold (W3-3 / S3: kills 25..64-child relays while keeping >64 parallel trees)
// Width of a descriptor's parent mask (btrsim_runtime.h's own parent-bit comment). Equal to
// kMaxParents, but a distinct constant deliberately: they bound different things - that one
// counts a vertex's inbound EDGES, this one counts the BITS those edges consume, and a
// multi-word direct edge consumes one bit per word. Conflating them is exactly the mistake
// tests/stress/stress.v caught.
constexpr int kMaxParentBits = 8;
// Fan-tree chunks are built ONE slot short of each hardware limit above, deliberately.
// Allocation itself adds a release (WAR) edge to a freshly-built gather/distribute node
// whenever that node's own relay edge spills to tile memory - the node's body performs
// that write, so the node itself is what has to be held back (see maybeAddWarEdge()). A
// node built right at the limit is therefore pushed over it by its own release edge and
// gets rebuilt next round; the rebuild's new relay spills too, earning its own release
// edge, and so on for a level per round - the infinite regress this file's history
// records as a steady "2 new relays every round, never decreasing after 256 rounds"
// oscillation. Reserving the slot up front means the release fits and the node is final
// once built, which is what lets a release edge anchor to the vertex that really does the
// writing instead of to a stand-in neighbor. Same idea, and same "hold one back for edges
// this pass has not created yet" reasoning, as projectConsumerBitBudget()'s
// kLateEdgeReserve.
constexpr int kFanChunkParents = kMaxParents - 1;
constexpr int kFanChunkParentBits = kMaxParentBits - 1;
constexpr int kFanChunkChildren = kMaxChildren - 1;
// Small heuristic instruction-cost estimates for synthesized (non-AST-backed) tasks -
// a DTT is just "copy up to 5 registers to memory, then one push_args call"; a fan
// gather/distribute node just relays/sums a handful of already-received values. Neither
// worked example gives a cost figure for these (V3InstrCount, used for everything else,
// has no AST node to run on), so these are simple, deliberately-conservative constants.
constexpr uint32_t kDttInstrCost = 12;
constexpr uint32_t kFanNodeInstrCost = 8;

int wordsForBits(uint32_t bitWidth) { return static_cast<int>((bitWidth + 63) / 64); }

// Fan-tree attribution for the current allocate() run - see BtrSimFanTreeCause in the header.
// A file-static counter rather than a threaded-through parameter because buildFanTrees() is
// called from allocate()'s convergence loop and every level of every tree would otherwise
// have to carry it; this pass is single-threaded (VL_MT_DISABLED) like the rest of ButterSim.
BtrSimFanTreeCause s_fanTreeCause;

// Total 64-bit-btrsim-word footprint of one dynamic-array variable's full extent - see
// V3BtrSimPartition.cpp's own copy of this exact function for the full derivation and the
// real bug this exact formula caused (elementCount * per-element *word* count - every
// element gets a full 64-bit btrsim-word regardless of its own width, matching
// V3BtrSimDEmitTask.cpp's own wordsPerElement()/addressing scheme exactly - NOT
// widthTotalBytes()/8, which assumes tight byte-packing and silently under-reserves,
// corrupting whatever memory sits right after this array's own reservation). Duplicated
// locally per this file's own established convention for small single-purpose helpers
// (wordsForBits() above, findEdge() below).
uint32_t arrayWordCount(const AstVar* varp) {
    AstNodeDType* const dtypep = varp->dtypep();
    if (!dtypep) return 1;
    const uint32_t elements = dtypep->arrayUnpackedElements();
    const uint32_t perElemWords = (dtypep->width() + 63) / 64;
    return elements * perElemWords;
}

// Per-tile static bump allocator (Sec 5 "Static Bump Allocator"): one running word-offset
// counter per TileId, shared across every memory-consuming edge/DTT for that tile.
// Also deduplicates identical same-tile producer broadcast spills (W3-2 / S2a) so a
// producer spilling the exact same word sequence to multiple same-tile consumers writes
// the shared slot once while every consumer still adds its own WAR release edge.
class TileMemAllocator final {
    struct SharedSpillField {
        const AstVar* varp;
        int varWord;
        int spillWord;
        int bitOffset;
        int bitWidth;
        bool operator<(const SharedSpillField& o) const {
            return std::tie(varp, varWord, spillWord, bitOffset, bitWidth)
                   < std::tie(o.varp, o.varWord, o.spillWord, o.bitOffset, o.bitWidth);
        }
    };
    struct SharedSpillKey {
        int tileId;
        const BtrSimTaskVertex* producerp;
        bool isCrossCycle;
        int wordCount;
        std::vector<SharedSpillField> fields;
        bool operator<(const SharedSpillKey& o) const {
            return std::tie(tileId, producerp, isCrossCycle, wordCount, fields)
                   < std::tie(o.tileId, o.producerp, o.isCrossCycle, o.wordCount, o.fields);
        }
    };

    std::unordered_map<int, int> m_nextWord;
    std::map<SharedSpillKey, int> m_sharedSpills;

public:
    int allocate(int tileId, int wordCount) {
        int& next = m_nextWord[tileId];  // Default-constructs to 0 on first use
        const int offset = next;
        next += wordCount;
        return offset;
    }

    int allocateSharedSpill(int tileId, const BtrSimTaskVertex* producerp, bool isCrossCycle,
                            const std::vector<BtrSimVarSegment>& segs,
                            const std::vector<BtrSimPackedField>& packed, int directWords,
                            int remainingWords) {
        SharedSpillKey key{tileId, producerp, isCrossCycle, remainingWords, {}};
        if (!packed.empty()) {
            for (const BtrSimPackedField& f : packed) {
                if (f.payloadWord >= directWords) {
                    key.fields.push_back(SharedSpillField{
                        f.varp, f.varWord, f.payloadWord - directWords, f.bitOffset, f.bitWidth});
                }
            }
        } else {
            int curW = 0;
            for (const BtrSimVarSegment& seg : segs) {
                for (int w = 0; w < seg.wordCount; ++w, ++curW) {
                    if (curW >= directWords) {
                        key.fields.push_back(SharedSpillField{
                            seg.varp, seg.wordOffset + w, curW - directWords, 0, 64});
                    }
                }
            }
        }
        const auto it = m_sharedSpills.find(key);
        if (it != m_sharedSpills.end()) return it->second;
        const int relayWords = isCrossCycle ? remainingWords * 2 : remainingWords;
        const int memOffset = allocate(tileId, relayWords);
        m_sharedSpills.emplace(std::move(key), memOffset);
        return memOffset;
    }
};

// True for a synthetic EXTERN placeholder (a primary input's stand-in source vertex, see
// V3BtrSimGraph.cpp's externVertexFor()). Recognized by its label prefix, the same
// convention Phase 6 already dispatches on (V3BtrSimDEmitTask.cpp's own "EXTERN"/"SINK"
// prefix checks) - these vertices are the one kind that never gets a generated task body,
// so they can never be a push_args target.
bool isExternVertex(const BtrSimTaskVertex* vtxp) {
    return vtxp->isSynthetic() && vtxp->name().rfind("EXTERN", 0) == 0;
}

// True if 'top' is reachable from 'fromp' by following SAME-CYCLE outEdges only. Identical
// in spirit to V3BtrSimDCoarsen's canReach() (Phase 3) - kept as its own copy since the two
// passes share no common header for it and these graphs remain small enough that a fresh
// traversal per check is cheap.
//
// The same-cycle restriction is the whole point, and it used to be missing. This function's
// only caller is maybeAddWarEdge()'s dedup: "the writer already depends on the reader, so it
// cannot overwrite before the reader has read - no WAR edge needed". That conclusion holds
// only if every hop of the path is same-cycle. A path that crosses a cycle boundary says the
// writer's NEXT firing waits for this reader, which is no constraint at all on the writer's
// firing in the cycle the reader is reading in - the two are simply unordered, and on a design
// with feedback (i.e. any CPU) almost every pair of vertices is connected by some cross-cycle
// path, so the old walk deduplicated away nearly every WAR edge it was asked about.
//
// That was picorv32's fetch bug: 'mem_state's commit wrote its tile-memory word at offset 7 of
// every cycle while a fan-in gather read that same word at offset 10 of the same cycle, so
// every consumer downstream of that gather saw mem_state one cycle EARLY. mem_la_read was then
// computed from a next-cycle mem_state, and the fetch address stopped advancing correctly.
// The commit had 'parents=ARG0' - no WAR parent at all - because a cross-cycle path from the
// gather back to it looked like protection.
//
// WAR edges themselves are provisionally cross-cycle here (Phase 5 finalizes the real
// classification), so they are not followed. That is the safe direction: it can only cause a
// redundant WAR edge, which canReach()'s dedup then drops on a later convergence round, never
// a missing one.
bool canReach(BtrSimTaskVertex* fromp, BtrSimTaskVertex* top) {
    if (fromp == top) return true;
    std::vector<BtrSimTaskVertex*> stack{fromp};
    std::unordered_set<BtrSimTaskVertex*> visited{fromp};
    while (!stack.empty()) {
        BtrSimTaskVertex* const vp = stack.back();
        stack.pop_back();
        for (V3GraphEdge& edge : vp->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            BtrSimTaskVertex* const nextp = edge.top()->as<BtrSimTaskVertex>();
            if (nextp == top) return true;
            if (visited.insert(nextp).second) stack.push_back(nextp);
        }
    }
    return false;
}

bool canReachInOneCrossCycleRaw(BtrSimTaskVertex* fromp, BtrSimTaskVertex* top) {
    if (fromp == top) return true;
    std::unordered_set<BtrSimTaskVertex*> vis0{fromp};
    std::unordered_set<BtrSimTaskVertex*> vis1;
    std::vector<std::pair<BtrSimTaskVertex*, int>> stack{{fromp, 0}};
    while (!stack.empty()) {
        const auto cur = stack.back();
        stack.pop_back();
        BtrSimTaskVertex* const vp = cur.first;
        const int hops = cur.second;
        for (V3GraphEdge& edge : vp->outEdges()) {
            const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            if (ep->isWar()) continue;
            BtrSimTaskVertex* const nextp = ep->top()->as<BtrSimTaskVertex>();
            if (nextp->isArrayBarrier()) continue;
            const int nextHops = hops + (ep->isCrossCycle() ? 1 : 0);
            if (nextHops > 1) continue;
            if (nextp == top && nextHops == 1) return true;
            auto& vis = (nextHops == 0) ? vis0 : vis1;
            if (vis.insert(nextp).second) stack.push_back({nextp, nextHops});
        }
    }
    return false;
}

// Collects the real (non-fan-gather, non-array-barrier) vertex/vertices that a WAR-back
// edge should actually anchor to when its would-be target is a synthetic fan-in gather
// node - see maybeAddWarEdge()'s comment below for why. Walks recursively through any
// chain of nested gather nodes (Algorithm 5 builds multiple tree levels once a single
// target has more than kMaxParents*kMaxParents parents), stopping at the first
// non-gather, non-barrier vertex on each path - which may be a real task, an EXTERN
// placeholder, or a DTT, all protected identically by the caller once collected.
// isArrayBarrier() recurses the exact same way as isFanGather() here (a barrier's own
// "ancestors" are the real writers feeding it) - see maybeAddWarEdge()'s own comment for
// why a dynamic-array barrier needs the identical treatment, not a separate mechanism.
// 'visited' guards against (structurally not expected, but cheap to guard) collecting
// the same ancestor twice.
void collectRealAncestors(BtrSimTaskVertex* vp, std::vector<BtrSimTaskVertex*>& out,
                          std::unordered_set<BtrSimTaskVertex*>& visited) {
    if (!visited.insert(vp).second) return;
    if (!vp->isFanGather() && !vp->isArrayBarrier()) {
        out.push_back(vp);
        return;
    }
    for (V3GraphEdge& edge : vp->inEdges()) {
        collectRealAncestors(edge.fromp()->as<BtrSimTaskVertex>(), out, visited);
    }
}

// Symmetric to collectRealAncestors() above, but for the fan-OUT side - see
// maybeAddWarEdge()'s comment below for why a WAR edge's *reader* side needs the same
// treatment when it is a synthetic fan-out distribute node, or (isArrayBarrier(), same
// reasoning) a dynamic-array barrier. Walks recursively forward through any chain of
// nested distribute/barrier nodes (outEdges(), not inEdges()), stopping at the first
// real vertex on each path.
void collectRealDescendants(BtrSimTaskVertex* vp, std::vector<BtrSimTaskVertex*>& out,
                            std::unordered_set<BtrSimTaskVertex*>& visited) {
    if (!visited.insert(vp).second) return;
    if (!vp->isFanDistribute() && !vp->isArrayBarrier()) {
        out.push_back(vp);
        return;
    }
    for (V3GraphEdge& edge : vp->outEdges()) {
        collectRealDescendants(edge.top()->as<BtrSimTaskVertex>(), out, visited);
    }
}

// Adds a cross-cycle empty WAR edge readerp -> writerp, unless the ordering it would
// enforce is already implied by an existing chain of RAW edges (Algorithm 4's
// "IsTransitiveRAW" check; Sec 5 "WAR Analysis & Bootstrapping": "performs graph
// reachability analysis to add WAR edges selectively"). writerp is either a freshly
// created DTT task (cross-tile case) or the original producer (same-tile spill case) -
// see allocateOneEdge() below for why both need this, even though Algorithm 4's literal
// pseudocode only shows it for the DTT case.
//
// Note on convergence: 'writerp' can be a synthetic fan-in gather node - when this
// is called from allocateOneEdge()'s same-tile branch on a gather's own aggregate relay
// edge to its target. Anchoring the WAR edge directly to it is unsafe, because a gather
// node has no *stable* identity across allocate()'s WAR-overflow convergence rounds:
// adding a parent to an already-8-parent gather node forces buildFanTrees() to re-tree
// it next round into a *brand-new* gather node wrapping the *same* underlying real
// parents - which relays the identical (still-overflowing) payload onward and so needs
// the exact same WAR-back protection again, this time against a vertex that has never
// had one before (canReach()'s dedup can never match a vertex that didn't exist last
// round), repeating forever. The actual hazard being protected against - the gather
// re-firing and re-writing spilled memory before its target has finished reading it -
// can only happen once the gather's *own* real inputs are ready again, so protecting
// those real inputs directly (walking back via collectRealAncestors() above) gives the
// identical guarantee transitively, anchored to vertices that are never recreated -
// letting canReach()'s dedup work as intended and terminating the convergence loop.
//
// Symmetric bug, found the same way immediately after fixing the above (the fan-in
// fix alone was *not* sufficient - tests/dtt/dtt.v kept oscillating): 'readerp' can
// likewise be a synthetic fan-out distribute node - when this is called on a
// distribute node's own *incoming* aggregate relay edge (sourcep -> distp, once that
// edge itself overflows and needs WAR protection against its own producer re-sending).
// Anchoring the WAR edge's reader side directly to distp is unsafe for the exact same
// reason: it adds a *child* to distp, and once distp already has 8 real children, that
// forces buildFanOutTree() to re-tree distp next round into a brand-new distribute node
// wrapping the *same* 8 real children - which needs the identical protection against
// the identical producer again, forever (empirically confirmed: this is precisely what
// tests/dtt/dtt.v's tile0->tile4 chain does, level after level, each new distribute node
// structurally identical to the last). Distp's firing is what actually completes the
// read (it consumes the producer's data and immediately relays it onward in the same
// firing), so redirecting to distp's real descendants (its actual downstream children,
// walked via collectRealDescendants() above) gives the identical guarantee - each real
// child's firing implies distp already fired - anchored to vertices that are never
// recreated, exactly mirroring the fan-in fix.
// Real edge case found and fixed (surfaced only once designs got big enough for the
// gather/distribute redirects above to run against real, multi-producer/multi-consumer
// traffic - tests/stress/stress.v, not either smaller fan-tree test): 'readerp' can turn out
// to equal 'writerp' - e.g. a gather's own real ancestor (found via
// collectRealAncestors()) can be the exact same vertex as the original reader the WAR
// edge is being added on behalf of, if that vertex both feeds the gather *and*
// (transitively, possibly through other WAR edges already added this same run) ends up
// downstream of it. This is not a bug to fix by preventing it - it's semantically
// vacuous by construction, not a defect: a WAR edge protects a *future* firing of
// writerp from clobbering data readerp is still reading from *this* firing, but a
// task's own firing is atomic (its own read, compute, and write all happen within one
// invocation) - a task can never race against itself, so "wait for readerp" is always
// already true when readerp is writerp itself. Silently skipping it (rather than
// asserting, which is what an earlier version of this function did until this exact
// case was caught) is therefore correct, not a masked error.
void maybeAddWarEdge(BtrSimTaskGraph& graph, BtrSimTaskVertex* readerp, BtrSimTaskVertex* writerp,
                     bool allowOneCycleRaw = false) {
    UINFO(7, "maybeAddWarEdge reader=" << readerp->name() << " writer=" << writerp->name());
    if (readerp == writerp) return;
    // An EXTERN placeholder has no generated task body at all (Phase 6 never emits one -
    // it stands for a value a hand-written harness supplies per cycle, per the Testbench
    // Lowering rule), so there is no "next firing of the writer" for a WAR edge to hold
    // back, and nothing that could ever be a push_args target. Adding one is not merely
    // useless but fatal: Phase 6 dies with "push_args target 'EXTERN ...' has no assigned
    // function name". Confirmed real on picorv32.v (a single WAR edge, reader=a tile-0
    // fan-in gather, writer=EXTERN mem_rdata) once an unrelated allocation fix gave that
    // design enough same-tile memory traffic on TILE_MAIN - where every EXTERN is pinned -
    // to reach this path for the first time. Whatever ordering the harness itself needs
    // between cycles is the harness's own responsibility, exactly as it already is for
    // every other EXTERN-sourced value.
    // This is the mirror of the reader-side gap splitSinkOverflow() already closes for
    // SINK vertices (which likewise have no body to re-arm a memory relay's WAR edge).
    if (isExternVertex(writerp)) return;
    // A dynamic-array BARRIER vertex (isArrayBarrier()) is the ONE kind of endpoint this
    // function still redirects away from, and it is not a stand-in for the real endpoint
    // the way the fan-node redirects were (see the two blocks below): a barrier has no
    // generated body at all, so it never reads or writes anything and there is nothing
    // about its own firing to hold back. Its real writers ARE the writer set and its real
    // readers ARE the reader set. One *particular* call site (allocate()'s
    // array-WAR-protection step) calls this with the barrier itself as 'readerp', which is
    // why the reader side needs the same expansion - the barrier's own (same-cycle,
    // always-immediate) firing completing says nothing about whether a cross-cycle real
    // reader has finished reading yet. The two sides are NOT symmetric, though: see the
    // reader-side isArrayBarrier() branch below for the real, confirmed bug found in an
    // earlier version that protected only one representative reader.
    // A fan-in GATHER used to be redirected here too, to one of its own real ancestors,
    // on the reasoning that "the gather can only re-fire once its real inputs are ready
    // again, so protecting an input protects the gather transitively". That reasoning is
    // WRONG whenever the gather's inputs arrive cross-cycle, which is the common case (a
    // gather aggregating register reads). Worked through on tests/warchain/warchain.v's
    // own graph: the release edge R -> A holds back A's firing in cycle k+1, but the
    // gather's firing in cycle k+1 consumes A's delivery from cycle k, which has already
    // happened - so the gather is free to re-fire and clobber the word R is still reading.
    // The substitution silently costs exactly one cycle, and auditWarCoverage() reports it
    // as a 2-cross-hop release path (R -cross-> A -cross-> gather).
    //
    // The gather's own body is what writes the spilled words, so the gather itself is the
    // only correct anchor. What made that unsafe before was stability, not semantics: a
    // gather sitting exactly at the 8-parent/8-bit limit is pushed over it by the very
    // release edge being added here and gets rebuilt, and the rebuild's own relay spills
    // and earns another release edge, a level per round forever. kFanChunkParents/
    // kFanChunkParentBits remove that by reserving the slot when the gather is built, so
    // falling through to the ordinary path below is now both correct and terminating.
    if (writerp->isArrayBarrier()) {
        // A BARRIER is a different case from a gather and still redirects: it has no body
        // at all (V3BtrSimDEmitTask's buildReal(): it "receives all parent signals, immediately
        // relays a zero-payload signal to every child"), so it never writes anything and
        // there is nothing about its own firing to hold back. Its real writers are the tasks
        // that actually write the array's storage - substituting them is not standing in for
        // the writer, it IS the writer set.
        // Only one representative ancestor is needed, not all of them (a real
        // correctness-preserving optimization, found necessary - not just nice-to-have -
        // after the "redirect to every real ancestor" version above caused a genuine
        // combinatorial blowup on this session's stress test: a gather redirected N-wide
        // multiplies against however many DTT chunks each call site's own overflowing
        // edge needs, and that product compounds again across allocate()'s WAR-overflow
        // convergence rounds, reaching hundreds of thousands of calls and climbing on a
        // design no larger than 182 source vertices - confirmed via a temporary call
        // counter, not assumed). Semantically this loses nothing: a gather only fires
        // once *all* of its real inputs have arrived, so blocking any *one* of them is
        // already sufficient to block the gather - blocking every one is redundant, not
        // more correct.
        std::vector<BtrSimTaskVertex*> realAncestors;
        std::unordered_set<BtrSimTaskVertex*> visited;
        collectRealAncestors(writerp, realAncestors, visited);
        // Sorted by stable creation-order id() before taking .front() - the exact same
        // reason as buildFanInTree()/buildFanOutTree()'s own id()-sort:
        // collectRealAncestors() walks inEdges() in raw insertion
        // order, which drifts across allocate()'s WAR-overflow convergence rounds as
        // this exact chain of gather/distribute/barrier nodes gets repeatedly rebuilt -
        // without sorting, the representative .front() picks can differ round to
        // round, defeating maybeAddWarEdge()'s own canReach() dedup (which only
        // recognizes "already protected" for the *exact* real-vertex pair used before)
        // and preventing convergence on dynamic arrays with many real writers
        // (e.g. tests/regfile/regfile.v, 128) where a BARRIER's
        // own WAR-redirect chain (as opposed to an ordinary fan-gather/fan-distribute
        // chain, which this exact fix already covers) got deep/unstable enough to
        // matter.
        std::sort(realAncestors.begin(), realAncestors.end(),
                  [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) { return ap->id() < bp->id(); });
        if (!realAncestors.empty()) maybeAddWarEdge(graph, readerp, realAncestors.front());
        return;
    }
    // A fan-out DISTRIBUTE used to be redirected here as well, to one of its own real
    // descendants, on the reasoning that "a distribute reads its source data itself,
    // atomically, before relaying to any child, so any one child having fired implies that
    // read already completed". Same defect as the gather redirect just above, mirrored:
    // that implication only holds when the distribute's link to that child is SAME-CYCLE.
    // When it is cross-cycle (a relayed register read - buildFanOutTree() copies each
    // child's own flag, so this is routine), the child's firing in cycle k implies the
    // distribute fired in cycle k-1, and a release edge anchored to the child holds the
    // writer back only to k+1-after-k, i.e. one cycle short of the distribute's own read.
    // The distribute's own firing IS the read, so the distribute itself is the correct
    // anchor; kFanChunkChildren reserves the child slot its release edge needs, which is
    // what used to make anchoring here churn (a rebuilt distribute wrapping the same
    // children, needing the identical protection again, level after level - tests/dtt/dtt.v's
    // tile0->tile4 chain).
    if (readerp->isArrayBarrier()) {
        // EVERY real descendant, not one representative - a real, confirmed correctness
        // bug back when this file used one representative here the way the (now removed)
        // fan-distribute redirect did. A barrier's own task body
        // does *no* read of the array at all (V3BtrSimDEmitTask.cpp's buildReal(): a
        // barrier "receives all parent signals, immediately relays a zero-payload
        // signal to every child") - the real reads happen independently, in each real
        // descendant's own, separately-scheduled task, *after* receiving the barrier's
        // signal. So "one descendant has fired" says nothing about whether any *other*
        // descendant has even started reading yet - unlike a true fan-distribute node,
        // a barrier's descendants are not linked by a shared atomic read, since the
        // barrier itself never performs one.
        //
        // Confirmed via a real, reproducible race, not guessed: tests/gatedreg/gatedreg.v has
        // two independent real readers of 'mem' feeding the same barrier (one
        // computing rdata's real output, one serving only as this file's own WAR-
        // protection representative for the write commit) - only the representative
        // was ever protected here, so the *other* reader could (observed in roughly 1
        // of 10 repeated runs of the identical binary - a genuine thread-scheduling-
        // dependent race, not deterministic) read the *next* cycle's already-committed
        // write instead of the current cycle's pre-write value, since nothing ever
        // stopped the commit from firing before that second reader had read at all.
        //
        // Fixed by protecting *every* real descendant individually, not just one -
        // still bounded, not a re-introduction of the combinatorial blowup the
        // single-representative optimization above was added to fix: the number of
        // real descendants is fixed per design (the actual count of real readers),
        // not something that grows across allocate()'s own convergence rounds the way
        // a repeatedly-rebuilt gather/distribute chain does, and canReach()'s existing
        // dedup still prevents any redundant re-adding of an already-covered pair.
        std::vector<BtrSimTaskVertex*> realDescendants;
        std::unordered_set<BtrSimTaskVertex*> visited;
        collectRealDescendants(readerp, realDescendants, visited);
        std::sort(realDescendants.begin(), realDescendants.end(),
                  [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) { return ap->id() < bp->id(); });
        // Only tail readers (maximal under same-cycle reachability) need direct WAR
        // edges when an array barrier has a high reader fan-out (> kMaxParents): if
        // r ->+_same r2, r2 cannot fire in cycle k until r has already completed, so
        // holding back writerp until r2 completes transitively protects r.
        if (realDescendants.size() <= static_cast<size_t>(kMaxParents)) {
            for (BtrSimTaskVertex* const descp : realDescendants) maybeAddWarEdge(graph, descp, writerp);
            return;
        }
        for (BtrSimTaskVertex* const descp : realDescendants) {
            bool hasDescendantReader = false;
            for (BtrSimTaskVertex* const otherp : realDescendants) {
                if (otherp != descp && canReach(descp, otherp)) {
                    hasDescendantReader = true;
                    break;
                }
            }
            if (!hasDescendantReader) maybeAddWarEdge(graph, descp, writerp);
        }
        return;
    }
    if (canReach(readerp, writerp)) return;
    if (allowOneCycleRaw && canReach(writerp, readerp)
        && canReachInOneCrossCycleRaw(readerp, writerp)) {
        return;
    }
    // isCrossCycle is only provisional here - true is a safe default (it's what excludes
    // this edge from V3BtrSimPrioritize's initial computeHopDepths() call), but the real
    // same-cycle/cross-cycle classification depends on final depths and isn't known until
    // V3BtrSimPrioritize (Phase 5) runs; see its finalizeWarCycleClassification().
    BtrSimTaskEdge* const edgep = new BtrSimTaskEdge{&graph, readerp, writerp, 0, /*isCrossCycle:*/ true};
    edgep->isWar(true);
    UINFO(6, "  new WAR edge reader=" << readerp->name() << " writer=" << writerp->name());
}

// The list of (var, wordOffset, wordCount) segments describing which original RTL
// variable(s) each word of 'edgep's payload represents, usable uniformly whether
// 'edgep' is a plain single-variable edge or a fan-in/fan-out relay's aggregate (Sec 6),
// and regardless of whether that payload travels entirely direct, entirely via memory,
// or (a same-tile spill) a mix of both. Once allocated, a plain edge's own words are
// always contiguous within its own var()'s layout - the first argSlotCount() of them
// direct, the remaining memWordCount() in tile-local memory (see allocateOneEdge()
// below) - so one segment spanning argSlotCount()+memWordCount() words, starting at
// wordOffset(), correctly describes the whole thing; V3BtrSimDEmitTask.cpp (Phase 6) is
// the one place that actually needs to split "which word came from where" back apart,
// which it does word-by-word from the *same* edge's own argSlotCount() directly, not
// from this segment list - this list only ever needs to answer "which original
// variable/offset is this". A fan-in/fan-out relay's own aggregate segments (set
// explicitly by buildFanInTree()/buildFanOutTree() below) already cover this exactly
// the same way, by concatenating each child's own effectiveSegments() in turn - see
// their own comments for why the two must stay consistent (a real bug, not just a
// design note: buildFanInTree()/buildFanOutTree() re-aggregating an *already-allocated*
// child whose own effectiveSegments() silently dropped or undercounted its
// memory-resident words previously desynced a gather/distributor's own inbound-vs-
// outbound word totals - caught via a real crash on a synthetic wide/cross-tile test,
// not exercised by any design tried before that, none of which had a same-tile spill
// or a multi-round (WAR-driven) re-aggregation of an already-allocated edge at once).
// Before V3BtrSimDAllocateArgs::allocate() has run at all (this pass's own first,
// pre-allocation fan-tree build - see below), no edge has argSlot()/memOffset() decided
// yet, so the whole (still-undivided) payload is treated as real, undecided data
// pending that decision.
// Slices [startWord, startWord+wordCount) out of a concatenated segment list (each
// segment covering a contiguous run starting right after the previous one).
std::vector<BtrSimVarSegment> sliceSegments(const std::vector<BtrSimVarSegment>& segs, int startWord,
                                            int wordCount) {
    std::vector<BtrSimVarSegment> out;
    int pos = 0;
    for (const BtrSimVarSegment& seg : segs) {
        const int segStart = pos;
        const int segEnd = pos + seg.wordCount;
        pos = segEnd;
        const int lo = std::max(startWord, segStart);
        const int hi = std::min(startWord + wordCount, segEnd);
        if (lo >= hi) continue;
        out.push_back(BtrSimVarSegment{seg.varp, seg.wordOffset + (lo - segStart), hi - lo});
    }
    return out;
}

// Real bug found and fixed (confirmed via a precise, matching-numbers trace on
// tests/stress/stress.v's wide_sum fan-out chain, not guessed): once an edge that is itself a
// fan-tree aggregate (segments() non-empty, set by buildFanInTree()/buildFanOutTree())
// gets allocated with a *cross-tile* split, allocateOneEdge()'s cross-tile branch only
// ever sets argSlotCount() (the direct portion) on the edge itself - the remaining,
// DTT-chunked portion is delivered by *separate* DTT chunk vertices with their own sync
// edges directly to this edge's consumer, and is deliberately never reflected via
// setMemWords() on this edge (see allocateOneEdge()'s own comment for why: memWordCount()
// on a plain edge means "spilled to *this* tile's memory by *this* edge's own producer",
// which is only true for the same-tile case). Returning segments() unsliced for such an
// edge - the previous behavior - therefore returns its *original, pre-split* total,
// silently including the DTT-delivered remainder as if it still flowed through this edge.
// That over-count only matters when this edge is later *redirected* (wrapped by a further
// fan-tree level, in buildFanInTree()/buildFanOutTree()'s own aggregation loop): the
// redirect's own newp->setArgSlots()/setMemWords() calls only ever copy the *direct*
// portion forward (oldp->argSlotCount()), never the DTT-delivered remainder (which keeps
// arriving via its own already-existing, unrelated path) - so the new wrapper's aggregate
// ends up counting that remainder twice: once (correctly) via its own still-existing DTT
// chunks, and once (wrongly) via this over-counted contribution. Concretely, on
// tests/stress/stress.v: a cross-tile 8-word relay (5 direct + 3 via one DTT chunk) got
// redirected by a later round into a new distribute node - the redirect correctly carried
// the 5 direct words forward, but this function's un-sliced segments() also contributed
// the *full* original 8, inflating that one child's contribution by exactly the 3
// DTT-delivered words; two such children in the same design (tests/stress/stress.v's wide_sum)
// summed to exactly the observed 6-word (32-vs-26) discrepancy - confirmed by direct
// arithmetic against the traced numbers, not assumed. Fixed by checking "is this edge
// allocated" *first*: once allocated, the true "still flows through this edge" total is
// always argSlotCount()+memWordCount() - segments(), when present, must be *sliced down*
// to that same total (its first N words, matching allocateOneEdge()'s own direct-then-
// memory ordering) rather than returned whole.
std::vector<BtrSimVarSegment> segmentsFromPacked(const std::vector<BtrSimPackedField>& packed) {
    std::vector<BtrSimVarSegment> out;
    out.reserve(packed.size());
    for (const BtrSimPackedField& f : packed) {
        out.push_back(BtrSimVarSegment{f.varp, f.varWord, 1});
    }
    return out;
}

std::vector<BtrSimVarSegment> effectiveSegments(const BtrSimTaskEdge* edgep) {
    if (edgep->isWar()) return {};  // Pure sync signal, no payload
    if (!edgep->packedFields().empty()) {
        return segmentsFromPacked(edgep->packedFields());
    }
    const bool allocated = edgep->argSlot() != -1 || edgep->memOffset() != -1;
    if (allocated) {
        const int words = edgep->argSlotCount() + edgep->memWordCount();
        if (words <= 0) return {};
        if (!edgep->segments().empty()) return sliceSegments(edgep->segments(), 0, words);
        return {BtrSimVarSegment{edgep->var(), edgep->wordOffset(), words}};
    }
    // Not yet allocated: segments(), when present, already *is* the whole (still-
    // undivided) aggregate - nothing to slice yet, allocateOneEdge() hasn't decided the
    // direct/memory/DTT split at this point.
    if (!edgep->segments().empty()) return edgep->segments();
    return {BtrSimVarSegment{edgep->var(), edgep->wordOffset(), wordsForBits(edgep->bitWidth())}};
}

bool isArrayLikeVar(const AstVar* varp) {
    if (!varp) return true;
    const AstNodeDType* const dtypep = varp->dtypep();
    return !dtypep || dtypep->arrayUnpackedElements() > 1;
}

int wordsPerElement(const AstVar* varp) {
    return std::max(1, wordsForBits(varp && varp->dtypep() ? varp->dtypep()->width() : 64));
}

// Significant (non-padding) bits in one word of 'varp' - 1 for a 1-bit flag, not 64.
// For an unpacked array, varp->width() is the per-element bit width and wordOffset is
// elemIdx * wordsPerElement(varp) + elemWordIdx, so reduce modulo wordsPerElement(varp).
int significantBitsOfWord(const AstVar* varp, int wordOffset) {
    if (!varp || !varp->dtypep()) return 64;
    const int elemWord = isArrayLikeVar(varp) ? (wordOffset % wordsPerElement(varp)) : wordOffset;
    const int remaining = static_cast<int>(varp->width()) - 64 * elemWord;
    if (remaining <= 0) return 0;
    return std::min(64, remaining);
}

std::vector<BtrSimPackedField> packPayload(const std::vector<BtrSimVarSegment>& segs,
                                         const BtrSimTaskVertex* producerp,
                                         const BtrSimTaskVertex* consumerp) {
    if (consumerp->name().rfind("SINK", 0) == 0) return {};
    if (isExternVertex(producerp)) return {};
    std::vector<BtrSimPackedField> fields;
    std::vector<int> usedBits;
    int unpackedWords = 0;
    for (const BtrSimVarSegment& seg : segs) {
        if (!seg.varp || !seg.varp->dtypep()) return {};
        for (int w = 0; w < seg.wordCount; ++w) {
            ++unpackedWords;
            const int bits = significantBitsOfWord(seg.varp, seg.wordOffset + w);
            if (bits <= 0 || bits > 64) return {};
            int placedWord = -1;
            for (size_t b = 0; b < usedBits.size(); ++b) {
                if (usedBits[b] + bits <= 64) {
                    placedWord = static_cast<int>(b);
                    break;
                }
            }
            if (placedWord < 0) {
                placedWord = static_cast<int>(usedBits.size());
                usedBits.push_back(0);
            }
            const int bitOffset = usedBits[placedWord];
            fields.push_back(
                BtrSimPackedField{seg.varp, seg.wordOffset + w, placedWord, bitOffset, bits});
            usedBits[placedWord] += bits;
        }
    }
    if (fields.empty()) return {};
    const int packedWords = static_cast<int>(usedBits.size());
    if (packedWords >= unpackedWords) return {};  // No saving - leave the layout alone
    return fields;
}

// How many 64-bit payload words this edge really occupies - its packed word count when it has
// a packed layout, one per (var, word) otherwise. Anything reasoning about descriptor capacity
// has to ask this rather than counting segments, or a packed edge is charged for the words
// packing just saved.
int payloadWordCount(const BtrSimTaskEdge* edgep) {
    if (!edgep->packedFields().empty()) return edgep->packedWordCount();
    int words = 0;
    for (const BtrSimVarSegment& seg : effectiveSegments(edgep)) words += seg.wordCount;
    return words;
}

// Places up to 'wordsNeeded' words into the consumer's remaining direct-register budget
// (Sec 5 "lowest-indexed sequential ordering": "the first signals encountered... up to
// 40 bytes... are assigned to ARG0-ARG4"). This budget is shared across *all* of a
// consumer's incoming edges, not per-edge - confirmed against stress_test.cpp's
// testbench, which receives direct contributions from four different producer tasks
// that collectively (not individually) fill all 5 slots. Returns how many words were
// actually placed (0..wordsNeeded) and advances *slotsUsedp accordingly.
//
// Bounded by a SECOND budget as well, which is not the same as the 5-register one: the
// consumer's parent mask is 8 bits, one per parent, and a descriptor delivering N argument
// registers sets N of those bits ("this single call causes 5 parents to be received at the
// same time"). So a multi-word direct edge costs one bit PER WORD, while every payload-free
// parent costs exactly one. A vertex can therefore satisfy the 8-parent fan-in limit and still
// overflow its 8-bit mask - confirmed real on tests/stress/stress.v, where a FANIN gather had 8
// parents but needed 12 bits: one 5-word direct edge plus seven payload-free ones.
//
// 'directBudgetp' is how many more direct words this CONSUMER may take before its 8-bit parent
// mask overflows, computed once per consumer by projectConsumerBitBudget() below and decremented
// here. It cannot be derived locally: the DTT chunks that carry whatever does not go direct are
// created by this very allocation, so a count of the consumer's current edges under-reports its
// final parent count - which is exactly how tests/stress/stress.v ended up needing 12 bits.
//
// Note the direction of the trade-off, which is not the intuitive one: a direct word costs one
// mask bit, while a DTT chunk carries up to five words for a single bit. Memory is therefore
// five times CHEAPER in mask bits and registers are cheaper in latency, so direct words are
// granted greedily but capped, and the surplus goes to memory - which the caller already does
// for anything that did not fit in a register.
int allocateDirectWords(int* slotsUsedp, int* directBudgetp, int wordsNeeded, bool isSink) {
    // A SINK is exempt: its payload MUST stay in registers. A SINK has no generated body, so it
    // cannot read tile memory, and it cannot re-arm the WAR edge a memory relay would need -
    // which is precisely why splitSinkOverflow() exists to break a wide SINK into several
    // 5-word ones instead of relaying it. Letting the bit budget push a SINK's words into memory
    // gave tests/rv32i's own debug_regs sinks a zero-argument signature, i.e. no way to deliver
    // anything to the harness at all. Exempting them is safe on the budget's own terms: a SINK
    // has one producer and at most 5 words, so 5 bits is its worst case.
    if (isSink) {
        const int direct = std::min(wordsNeeded, std::min(1, kMaxArgSlots - *slotsUsedp));
        *slotsUsedp += direct;
        return direct;
    }
    // The budget counts bits SPENT RELATIVE TO leaving this edge entirely in memory, not direct
    // words. That distinction matters: a single-word edge costs its consumer exactly one bit
    // either way (as a register, or as a one-word DTT chunk), so taking it direct is free and
    // must not consume budget - charging for it capped tests/resetlast's four one-word inputs at
    // three and broke a design that was never near any limit.
    const auto memCost
        = [](int words) { return words > 0 ? (words + kMaxArgSlots - 1) / kMaxArgSlots : 0; };
    const int costAllMemory = std::max(1, memCost(wordsNeeded));
    int direct = std::min(wordsNeeded, kMaxArgSlots - *slotsUsedp);
    const auto costWith = [&](int d) { return d + memCost(wordsNeeded - d); };
    while (direct > 0 && costWith(direct) - costAllMemory > *directBudgetp) --direct;
    *slotsUsedp += direct;
    *directBudgetp -= std::max(0, costWith(direct) - costAllMemory);
    return direct;
}

// Splits 'wordsRemaining' words of edgep's payload (already reduced by whatever went
// direct) into up-to-5-word DTT chunks (Algorithm 4's cross-tile branch): each chunk
// becomes its own synthetic task, landing in consumerp's tile memory, with the
// selective-WAR treatment applied per chunk. 'segs' describes which original
// variable(s) 'wordsRemaining' (starting at word 'baseWordOffset' within 'segs')
// represents - needed by V3BtrSimDEmitTask (Phase 6) to know which local variable/slice
// each DTT's body and its consumer's memory read correspond to; sliced onto both the
// payload edge (producer -> DTT) and the sync edge (DTT -> consumer), since Phase 6
// will need it from the consumer's side (to reconstruct the variable from tile memory)
// just as much as from the DTT's own body's side.
void buildDttChunks(BtrSimTaskGraph& graph, TileMemAllocator& tileMem, BtrSimTaskVertex* producerp,
                     BtrSimTaskVertex* consumerp, const std::vector<BtrSimVarSegment>& segs,
                     const std::vector<BtrSimPackedField>& packed, int baseWordOffset,
                     int wordsRemaining, bool origIsCrossCycle) {
    UINFO(6, "buildDttChunks producer=" << producerp->name() << " consumer=" << consumerp->name()
              << " baseWordOffset=" << baseWordOffset << " wordsRemaining=" << wordsRemaining
              << " origIsCrossCycle=" << origIsCrossCycle);
    int chunkIdx = 0;
    int chunkWordOffset = baseWordOffset;
    while (wordsRemaining > 0) {
        const int chunkWords = std::min(wordsRemaining, kMaxArgSlots);
        std::vector<BtrSimPackedField> chunkPacked;
        std::vector<BtrSimVarSegment> chunkSegs;
        if (!packed.empty()) {
            for (const BtrSimPackedField& f : packed) {
                if (f.payloadWord >= chunkWordOffset
                    && f.payloadWord < chunkWordOffset + chunkWords) {
                    BtrSimPackedField rebased = f;
                    rebased.payloadWord -= chunkWordOffset;
                    chunkPacked.push_back(rebased);
                }
            }
            chunkSegs = segmentsFromPacked(chunkPacked);
        } else {
            chunkSegs = sliceSegments(segs, chunkWordOffset, chunkWords);
        }

        std::ostringstream label;
        label << "DTT tile" << producerp->tileId() << "->tile" << consumerp->tileId()
              << " chunk" << chunkIdx;
        BtrSimTaskVertex* const dttp = new BtrSimTaskVertex{&graph, label.str()};
        dttp->tileId(consumerp->tileId());  // Sec 5: "DTT_Task.TileId = Consumer.TileId"
        dttp->instrCost(kDttInstrCost);

        BtrSimTaskEdge* const payloadEdgep
            = new BtrSimTaskEdge{&graph, producerp, dttp, static_cast<uint32_t>(chunkWords * 64)};
        payloadEdgep->setArgSlots(0, chunkWords);
        payloadEdgep->setSegments(chunkSegs);
        if (!chunkPacked.empty()) payloadEdgep->setPackedFields(chunkPacked);

        const int memOffset
            = tileMem.allocate(consumerp->tileId(), origIsCrossCycle ? chunkWords * 2 : chunkWords);
        BtrSimTaskEdge* const syncEdgep
            = new BtrSimTaskEdge{&graph, dttp, consumerp, 0, origIsCrossCycle};
        syncEdgep->setMemWords(memOffset, chunkWords, consumerp->tileId());
        syncEdgep->setSegments(chunkSegs);
        if (!chunkPacked.empty()) syncEdgep->setPackedFields(chunkPacked);

        // Selective WAR: Consumer -> DTT, cross-cycle, unless already transitively implied.
        maybeAddWarEdge(graph, consumerp, dttp, /*allowOneCycleRaw:*/ true);

        wordsRemaining -= chunkWords;
        chunkWordOffset += chunkWords;
        ++chunkIdx;
    }
}

// A SINK consumer can never participate in WAR protection the way an ordinary
// memory-writing relay (a same-tile spill or a DTT) requires: a SINK has no
// generated body at all (Phase 6's "Testbench Lowering" rule - see emitTask()'s own
// dispatch), so it can never call push_args to signal "I've finished reading" back
// into the graph. Routing a SINK's overflow through buildDttChunks()'s own memory
// path is therefore unsafe: maybeAddWarEdge() correctly inserts a WAR edge
// protecting the DTT's *next* write against the SINK's read, btrsim_setup() correctly
// bootstraps that edge's cycle-0 need (no real "cycle -1" sender exists) - but
// nothing ever re-arms it for cycle 1 onward, since the SINK side of that edge never
// fires again. Confirmed via a real, reproducible deadlock on tests/rv32i/rv32i.v's own
// debug_regs SINK (1024 bits, needing 3 DTT chunks beyond its first 5 direct words)
// once a harness actually drove more than one cycle - every earlier design's own
// SINK fit within 5 words, so this was never reachable before. Fixed by never
// letting a SINK's payload touch memory at all: the overflow becomes one or more
// *additional*, independent SINK vertices instead, each fed via an ordinary direct-
// arg edge from the same producer - conceptually the same idea already used when
// one *variable* has multiple real writers (each gets its own edge into one shared
// SINK), just applied to width overflow from a single writer instead. A human-
// written harness receives one callback per resulting SINK rather than one unified
// callback - exactly like dmem_addr/dmem_we/dmem_wdata already arrive as three
// separate SINKs for the same design, nothing new about the *shape* of the harness
// contract, just about how many independent entry points one logical output needs.
void splitSinkOverflow(BtrSimTaskGraph& graph, BtrSimTaskVertex* producerp,
                        BtrSimTaskVertex* origSinkp, const std::vector<BtrSimVarSegment>& segs,
                        int baseWordOffset, int wordsRemaining, bool origIsCrossCycle) {
    UINFO(6, "splitSinkOverflow producer=" << producerp->name()
              << " origSink=" << origSinkp->name() << " baseWordOffset=" << baseWordOffset
              << " wordsRemaining=" << wordsRemaining);
    const string varName
        = (!segs.empty() && segs.front().varp) ? segs.front().varp->prettyName() : "?";
    int extraIdx = 0;
    int wordOffset = baseWordOffset;
    while (wordsRemaining > 0) {
        const int chunkWords = 1;
        std::vector<BtrSimVarSegment> chunkSegs = sliceSegments(segs, wordOffset, chunkWords);

        std::ostringstream label;
        label << "SINK " << varName << " extra" << extraIdx;
        BtrSimTaskVertex* const sinkp = new BtrSimTaskVertex{&graph, label.str()};
        sinkp->tileId(origSinkp->tileId());  // Always TILE_MAIN, matching the original SINK
        sinkp->instrCost(1);
        sinkp->isSink(true);  // A split SINK is still a SINK - see BtrSimTaskVertex::isSink()
        sinkp->sinkVarp(origSinkp->sinkVarp());

        BtrSimTaskEdge* const edgep = new BtrSimTaskEdge{
            &graph, producerp, sinkp, static_cast<uint32_t>(chunkWords * 64), origIsCrossCycle};
        edgep->setArgSlots(0, chunkWords);
        edgep->setSegments(chunkSegs);

        wordsRemaining -= chunkWords;
        wordOffset += chunkWords;
        ++extraIdx;
    }
}

// Implements Algorithm 4 (AllocateArgsAndDTTs) for one edge - either an ordinary
// producer/consumer edge, or (post Algorithm-5-first-pass, see allocate() below) a
// fan-in gather's/fan-out distributor's own aggregate relay edge, treated exactly the
// same way: this function never distinguishes the two, it just works from
// effectiveSegments()'s uniform view of "what does this edge's payload consist of."
//
// Same-tile memory spills share the exact same cross-cycle WAR hazard as cross-tile
// DTT spills: cycle N+1's writer must not overwrite tile memory before cycle N's reader
// finishes reading it. The same-tile branch below therefore applies maybeAddWarEdge(),
// targeting the original producer directly instead of a synthetic DTT task.
void allocateOneEdge(BtrSimTaskGraph& graph, TileMemAllocator& tileMem, BtrSimTaskEdge* edgep,
                     int* slotsUsedp, int* directBudgetp) {
    BtrSimTaskVertex* const producerp = edgep->fromp()->as<BtrSimTaskVertex>();
    BtrSimTaskVertex* const consumerp = edgep->top()->as<BtrSimTaskVertex>();
    // Captured before any mutation below, via the "not yet allocated" branch of
    // effectiveSegments() - the whole, still-undivided payload's real segment(s).
    const std::vector<BtrSimVarSegment> segs = effectiveSegments(edgep);
    int segsWords = 0;
    for (const BtrSimVarSegment& seg : segs) segsWords += seg.wordCount;

    // The payload's real size is its SEGMENT WORD COUNT, not wordsForBits(bitWidth()).
    // The two agree for an ordinary single-segment edge (effectiveSegments() derives that
    // segment's own wordCount from exactly this bitWidth()), but NOT once
    // addOrMergeDataEdge() has merged several dependencies between one (writer, reader)
    // pair onto this edge: it appends one segment per dependency and grows bitWidth() by
    // each one's width in BITS, while each segment needs its own whole 64-bit word in the
    // push_args payload (wordAt in V3BtrSimDEmitTask::buildRelay(), and the per-word
    // reconstruction loops, are all keyed by (var, wordOffset)). So for two distinct
    // narrow variables merged onto one edge, bitWidth() can be 16 while the real payload
    // is 2 words - and wordsForBits(16)==1 would allocate room for only the first,
    // silently dropping the rest (effectiveSegments() then slices its own segment list
    // down to the allocated count, so the loss is invisible downstream).
    //
    // Confirmed on picorv32.v, not reasoned about: a coalesced producer merged
    // 'mem_la_write' and a 1-bit __VdfgRegularize temp onto one edge (bitWidth()==2, two
    // segments); a fan-in gather aggregated it correctly as 2 words, allocation then
    // shrank it to 1, and Phase 6 died with "relay task 'FANIN gather(8) -> tile4' has no
    // buffered word for outgoing edge ..." because the gather could no longer supply the
    // word its own outbound relay had already promised. Using the segment count makes
    // allocation agree with effectiveSegments(), which every other consumer of an edge's
    // payload already treats as authoritative (see its own comment).
    // Pack narrow fields into shared words BEFORE the direct-versus-memory decision, so the
    // decision is made on the payload's real size: an edge whose nine 1-bit flags fit in one
    // register never spills, and therefore never needs a memory relay, a DTT chunk, or the
    // WAR release edge that goes with one. Doing it afterwards would save bytes on the wire
    // and none of the scaffolding, which is where the actual cost is.
    std::vector<BtrSimPackedField> packed = edgep->packedFields();
    if (packed.empty()) {
        packed = packPayload(segs, producerp, consumerp);
        if (!packed.empty()) edgep->setPackedFields(packed);
    }
    const int totalWords = packed.empty() ? segsWords : edgep->packedWordCount();
    UINFO(6, "allocateOneEdge producer=" << producerp->name() << " consumer=" << consumerp->name()
              << " bitWidth=" << edgep->bitWidth() << " totalWords=" << totalWords
              << " (wordsForBits(bitWidth)=" << wordsForBits(edgep->bitWidth())
              << ") segsAlreadySet=" << edgep->segments().size());
    UINFO(6, "  effectiveSegments() total=" << segsWords << " words across " << segs.size()
              << " segments");
    if (totalWords == 0) return;  // Already an empty sync/WAR edge; nothing to allocate

    const int directWords
        = allocateDirectWords(slotsUsedp, directBudgetp, totalWords,
                              edgep->top()->as<BtrSimTaskVertex>()->name().rfind("SINK", 0) == 0);
    if (directWords > 0) {
        edgep->setArgSlots(*slotsUsedp - directWords, directWords);
        edgep->bitWidth(static_cast<uint32_t>(directWords * 64));
    } else {
        edgep->bitWidth(0);
    }
    // Deliberately does *not* call edgep->setSegments() here (unlike a DTT chunk or a
    // fan-tree aggregate, which always do): effectiveSegments() derives a plain edge's
    // segment(s) directly from var()/wordOffset()/argSlotCount()/memWordCount() once
    // allocated, covering *both* the direct and memory-resident portions uniformly
    // (see its own comment) - setting segments() here to just the direct slice would
    // make effectiveSegments()'s own first check return that partial slice instead,
    // silently losing the memory-resident remainder for any later caller (a real bug
    // this exact shape caused - see effectiveSegments()'s comment).

    const int remainingWords = totalWords - directWords;
    if (remainingWords == 0) return;

    if (consumerp->name().rfind("SINK", 0) == 0) {
        // See splitSinkOverflow()'s own comment for why a SINK's overflow can never
        // be allowed through memory (same-tile spill or cross-tile DTT) at all -
        // checked before the tileId branch below, since a SINK is always pinned to
        // TILE_MAIN and would otherwise fall into whichever of the two memory-based
        // branches happens to match its producer's own tile.
        splitSinkOverflow(graph, producerp, consumerp, segs, directWords, remainingWords,
                          edgep->isCrossCycle());
        // Same reasoning as the cross-tile DTT branch below: once every overflow word
        // has been handed to a new SINK vertex, this edge itself carries only its own
        // (possibly zero) direct portion - see that branch's own comment for why a
        // stale, un-cleared segments() would otherwise let a later caller double-count
        // the now-elsewhere-delivered remainder.
        if (edgep->argSlotCount() == 0) {
            edgep->setSegments({});
            edgep->setPackedFields({});  // Carries nothing now - see setSegments() above
        }
        return;
    }

    if (producerp->tileId() == consumerp->tileId() && !isExternVertex(producerp)) {
        // Intra-tile memory spill (Sec 5: "no DTT is generated; the producer writes
        // directly to local L2 memory and sends an empty RAW push_args"). The spilled
        // portion is memory-resident from here on, found via this same edge's own
        // memOffset()/memWordCount() (effectiveSegments() already covers it).
        //
        // NOT for an EXTERN producer, even when the tiles match (every EXTERN is
        // pinned to TILE_MAIN, so any MAIN-resident consumer matches): "the producer
        // writes directly to local L2 memory" assumes the producer HAS a generated
        // body, and an EXTERN placeholder never does - the harness can push a
        // descriptor's argument words, but it can never write tile memory, so the
        // spilled words would simply never be written. Found real on picorv32's P=19
        // rebuild ('EXTERN mem_rdata -> FANIN gather(8) [mem0+1]' left btrsim_task152
        // reading mem_rdata==0 forever, wedging the memif); the DTT branch below is
        // already EXTERN-clean - a DTT chunk is a real generated task whose argument
        // words the harness pushes exactly like any other EXTERN consumer's (the
        // established mem_ready -> btrsim_dtt shape), and the DTT's own body does the
        // memory write. Same family as maybeAddWarEdge()'s and splitSinkOverflow()'s
        // bodiless-endpoint exemptions above.
        // Twice the words for a CROSS-CYCLE relay: it is double-buffered by cycle parity (see
        // V3BtrSimDEmitTask.cpp's relayMemRef()). A cross-cycle relay's reader wants the value the
        // writer produced in the PREVIOUS cycle, but a single word is overwritten by the writer
        // in the reader's own cycle - and whether the reader sees the old or the new value then
        // depends on nothing more than which of them happens to sit earlier in the cycle. On
        // picorv32 that is exactly how 'mem_state' arrived a cycle early at every consumer past
        // its commit's own position: written at offset 8, read at offset 11 of the same cycle.
        // A WAR edge cannot fix it (see finalizeWarCycleClassification()); two buffers remove
        // the conflict outright, because writer and reader use opposite parities.
        const int memOffset = tileMem.allocateSharedSpill(
            producerp->tileId(), producerp, edgep->isCrossCycle(), segs, packed, directWords,
            remainingWords);
        edgep->setMemWords(memOffset, remainingWords, producerp->tileId());
        maybeAddWarEdge(graph, consumerp, producerp, /*allowOneCycleRaw:*/ true);
    } else {
        // Cross-tile: DTTs (Sec 5: "the compiler duplicates DTTs per destination tile").
        // The overflow portion starts 'directWords' words into 'segs' (or 'packed'). Pass this
        // edge's own isCrossCycle() through - see buildDttChunks()'s own comment on its sync
        // edge for why a DTT chunk's relay must preserve it, not default to false.
        buildDttChunks(graph, tileMem, producerp, consumerp, segs, packed, directWords,
                       remainingWords, edgep->isCrossCycle());
        if (edgep->argSlotCount() == 0) {
            edgep->setSegments({});
            edgep->setPackedFields({});  // Carries nothing now - see setSegments() above
        } else if (!packed.empty()) {
            std::vector<BtrSimPackedField> directPacked;
            for (const BtrSimPackedField& f : packed) {
                if (f.payloadWord < directWords) directPacked.push_back(f);
            }
            edgep->setPackedFields(directPacked);
            edgep->setSegments(segmentsFromPacked(directPacked));
        }
    }
}

bool canReceiveLateWarEdge(const BtrSimTaskVertex* consumerp) {
    for (const V3GraphEdge& outEdge : consumerp->outEdges()) {
        const BtrSimTaskEdge* const oep = outEdge.as<BtrSimTaskEdge>();
        if (oep->isWar() || payloadWordCount(oep) == 0) continue;
        const BtrSimTaskVertex* const succp = outEdge.top()->as<BtrSimTaskVertex>();
        if (succp->isSink() || succp->isArrayBarrier()) continue;
        if (payloadWordCount(oep) > kMaxArgSlots) return true;
        int succWords = 0;
        int succParents = 0;
        for (const V3GraphEdge& inEdge : succp->inEdges()) {
            succWords += payloadWordCount(inEdge.as<BtrSimTaskEdge>());
            ++succParents;
        }
        if (succWords > kMaxArgSlots || succParents > kMaxParents) return true;
    }
    return false;
}

int projectConsumerBitBudget(const BtrSimTaskVertex* consumerp) {
    int minBits = 0;
    for (const V3GraphEdge& edge : consumerp->inEdges()) {
        const BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
        const int words = payloadWordCount(edgep);
        minBits += words > 0 ? (words + kMaxArgSlots - 1) / kMaxArgSlots : 1;
    }
    const int lateEdgeReserve = canReceiveLateWarEdge(consumerp) ? 1 : 0;
    return kMaxParentBits - minBits - lateEdgeReserve;
}

void allocateArgsAndDtts(BtrSimTaskGraph& graph, TileMemAllocator& tileMem,
                          std::unordered_map<BtrSimTaskVertex*, int>& slotsUsedOf) {
    std::vector<BtrSimTaskVertex*> consumers;
    for (V3GraphVertex& vtx : graph.vertices()) consumers.push_back(vtx.as<BtrSimTaskVertex>());
    for (BtrSimTaskVertex* const consumerp : consumers) {
        std::vector<BtrSimTaskEdge*> inEdges;
        for (V3GraphEdge& edge : consumerp->inEdges()) inEdges.push_back(edge.as<BtrSimTaskEdge>());
        for (BtrSimTaskEdge* const edgep : inEdges) {
            if (edgep->packedFields().empty() && !edgep->isWar()) {
                const BtrSimTaskVertex* const producerp = edgep->fromp()->as<BtrSimTaskVertex>();
                const std::vector<BtrSimPackedField> packed
                    = packPayload(effectiveSegments(edgep), producerp, consumerp);
                if (!packed.empty()) edgep->setPackedFields(packed);
            }
        }
        int& slotsUsed = slotsUsedOf[consumerp];  // Persists across calls; 0 on first use
        int directBudget = projectConsumerBitBudget(consumerp);
        for (BtrSimTaskEdge* const edgep : inEdges) {
            allocateOneEdge(graph, tileMem, edgep, &slotsUsed, &directBudget);
        }
    }
}

void allocateNewRelayEdges(BtrSimTaskGraph& graph, TileMemAllocator& tileMem,
                           std::unordered_map<BtrSimTaskVertex*, int>& slotsUsedOf,
                           const std::vector<BtrSimTaskEdge*>& newRelayEdges) {
    for (BtrSimTaskEdge* const edgep : newRelayEdges) {
        BtrSimTaskVertex* const consumerp = edgep->top()->as<BtrSimTaskVertex>();
        if (edgep->packedFields().empty() && !edgep->isWar()) {
            const BtrSimTaskVertex* const producerp = edgep->fromp()->as<BtrSimTaskVertex>();
            const std::vector<BtrSimPackedField> packed
                = packPayload(effectiveSegments(edgep), producerp, consumerp);
            if (!packed.empty()) edgep->setPackedFields(packed);
        }
    }
    for (BtrSimTaskEdge* const edgep : newRelayEdges) {
        BtrSimTaskVertex* const consumerp = edgep->top()->as<BtrSimTaskVertex>();
        int& slotsUsed = slotsUsedOf[consumerp];
        int directBudget = projectConsumerBitBudget(consumerp);
        allocateOneEdge(graph, tileMem, edgep, &slotsUsed, &directBudget);
    }
}

// --- Algorithm 5: k-ary Fan-in / Fan-out Tree Construction -----------------
//
// Runs *before* allocateArgsAndDtts() above (see allocate() at the bottom of this
// file), not after, and is called a second time afterward. This ordering - a real
// correction versus this project's original Phase 4 implementation - is required for
// two independent reasons, found while building V3BtrSimDEmitTask (Phase 6):
//
// 1. A gather/distribute node must actually carry its children's real data onward
//    ("multiple local producers merge their arguments into a single gatherer task...
//    only the final, merged packet crosses the NoC"), not merely act as a zero-width
//    readiness placeholder. Running fan-tree
//    construction *before* allocation means a gather/distribute node's own aggregate
//    relay edge is just an ordinary, real-data-carrying edge by the time
//    allocateOneEdge() sees it, needing no special-casing there at all: it gets a
//    normal direct-vs-DTT split like any other edge, based on the sum of its
//    children's widths (computed below) and effectiveSegments()'s concatenation of
//    their (var, wordOffset) identities.
// 2. WAR synchronization edges count toward the 8-parent hardware Merge limit:
//    because WAR edges are synthesized *during* allocateArgsAndDtts(), running fan-tree
//    insertion only before allocation would miss WAR-induced overflow - hence the
//    post-allocation convergence loop below. A WAR-only gather (where every grouped
//    input is a zero-payload sync edge) naturally emits a zero-width relay: there is
//    no payload data to forward, only parent-count reduction for the Merge Unit CAM.

// Finds the (unique, by construction - Algorithm 4 already consolidated all traffic
// between one producer/consumer pair into a single edge) edge between the two vertices.
BtrSimTaskEdge* findEdge(BtrSimTaskVertex* fromp, BtrSimTaskVertex* top) {
    for (V3GraphEdge& edge : fromp->outEdges()) {
        if (edge.top() == top) return edge.as<BtrSimTaskEdge>();
    }
    return nullptr;
}

void buildFanInTree(BtrSimTaskGraph& graph, BtrSimTaskVertex* targetp,
                    std::vector<BtrSimTaskEdge*>& newRelaysOut) {
    std::vector<BtrSimTaskVertex*> parents;
    for (V3GraphEdge& edge : targetp->inEdges()) parents.push_back(edge.fromp()->as<BtrSimTaskVertex>());
    UINFO(5, "buildFanInTree target=" << targetp->name() << " parents=" << parents.size());

    // Real bug found and fixed (this session, via a confirmed-not-guessed trace of a
    // genuine non-convergence on a wide, high-fan-out real vertex): inEdges() iterates
    // in raw insertion order (V3Graph's intrusive edge lists - see id() below), which
    // drifts across allocate()'s WAR-overflow convergence rounds as new WAR-target
    // synthetic vertices get tail-appended and interleaved with this target's fixed set
    // of real parents. Chunking 'parents' by *position* in that drifting order meant a
    // vertex's own real ancestors could land in a *different* chunk-of-8 on different
    // rounds - and since maybeAddWarEdge()'s collectRealAncestors()/
    // collectRealDescendants() walk a chunk's gather/distribute node in that same order
    // and take .front() as the WAR-redirect representative, the representative itself
    // changed round to round, defeating canReach()'s dedup (which only recognizes
    // "already protected" for the *exact* real-vertex pair used before) and causing
    // unbounded growth instead of convergence. Fixed by sorting 'parents' by their
    // stable creation-order id() first: every real (and EXTERN/SINK) vertex is created
    // in Phase 1, strictly before any DTT/gather/distribute vertex is created in Phase
    // 4, so this always places a vertex's fixed real ancestors first, in a fixed
    // relative order - chunks stabilize (permanently, once full) instead of drifting.
    // Modeled on V3OrderMTaskGraph.h's LogicMTask::id()/operator< ("unique... ID number
    // for stable comparison") and V3BtrSimDCoarsen.cpp's own tryFindCandidate(), which
    // already sorts vertices by a stable field (depth()) before order-sensitive work.
    std::sort(parents.begin(), parents.end(),
              [targetp](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                  const bool aSynth = ap->isSynthetic() && !ap->isExtern() && !ap->isSink();
                  const bool bSynth = bp->isSynthetic() && !bp->isExtern() && !bp->isSink();
                  if (aSynth != bSynth) return !aSynth;
                  const bool aLocal = !ap->isExtern() && (ap->tileId() == targetp->tileId());
                  const bool bLocal = !bp->isExtern() && (bp->tileId() == targetp->tileId());
                  if (aLocal != bLocal) return aLocal;
                  if (ap->tileId() != bp->tileId()) return ap->tileId() < bp->tileId();
                  return ap->id() < bp->id();
              });

    // Real bug found and fixed (surfaced by a design with >64 fan-in parents, needing a
    // genuine multi-level tree for the first time - no prior test tier's fan-in/fan-out
    // ever exceeded one level): each iteration of this while loop's relay edges get
    // superseded (unlinked+deleted, via the *next* iteration's own findEdge()+
    // unlinkDelete(), since the next level's "parents" are this level's own gather
    // nodes, still wired via a real edge from *this* level's relayp) by the following
    // iteration - only the *final* iteration's relay edges survive to be real, valid
    // edges once this function returns. Pushing every level's relayp into newRelaysOut
    // as it's created (the original implementation) left newRelaysOut holding stale,
    // already-deleted pointers for every level but the last - caught via a real crash
    // (dangling-pointer dereference, first manifesting as nonsensical unrelated heap
    // corruption before being isolated) on this session's stress test, which is the
    // first target design whose fan-in/fan-out ever needed a second level at all.
    // Fixed by accumulating each level's relays in a level-local list and only
    // committing the *last* level's (the one where the while loop's condition finally
    // goes false) into newRelaysOut once the loop exits.
    // Bits this target's current parent set would need in a descriptor mask: one per
    // payload-free parent, one per argument word. Recomputed each round because a round
    // replaces the parent set with its own gather nodes.
    const auto parentMaskBits = [&]() {
        int bits = 0;
        for (BtrSimTaskVertex* const parentp : parents) {
            const BtrSimTaskEdge* const ep = findEdge(parentp, targetp);
            bits += ep ? std::max(1, ep->argSlotCount()) : 1;
        }
        return bits;
    };

    std::vector<BtrSimTaskEdge*> levelRelays;
    // Two independent caps, not one: kMaxParents bounds inbound EDGES (the hardware fan-in
    // limit) and kMaxParentBits bounds the BITS those edges consume in the descriptor mask.
    // A vertex can satisfy the first and violate the second, because one edge delivering five
    // argument words costs five bits - picorv32 has exactly such a vertex (7 parents, 11 bits:
    // one 5-word data edge plus 6 payload-free WAR parents), and with only the edge-count test
    // here nothing ever reduced it and checkDegreeInvariant() killed the compile.
    //
    // Collapsing a mixed chunk of WAR and data parents into one gather is sound, not just
    // convenient: a WAR edge means "the writer must not fire until this reader has read", and
    // reader -> gather -> writer preserves exactly that, since the gather cannot fire until
    // every one of its parents has. It orders the data relay behind those readers too, which
    // costs latency and no correctness.
    //
    // No design in tests/ exceeds 8 bits today, so adding this condition changes nothing
    // for any of them - it only reduces a vertex that would otherwise have been rejected.
    // Bits of one parent's edge into the target - the unit the chunker below budgets in.
    const auto bitsOf = [&](BtrSimTaskVertex* parentp) {
        const BtrSimTaskEdge* const ep = findEdge(parentp, targetp);
        return ep ? std::max(1, ep->argSlotCount()) : 1;
    };

    while (static_cast<int>(parents.size()) > kMaxParents || parentMaskBits() > kMaxParentBits) {
        std::vector<BtrSimTaskVertex*> nextLevel;
        levelRelays.clear();
        size_t i = 0;
        int nextLevelMaxBits = 0;
        while (i < parents.size()) {
            if (!nextLevel.empty() && (parents.size() - i) == 1) {
                const int remBits = bitsOf(parents[i]);
                if (static_cast<int>(nextLevel.size() + 1) <= kFanChunkParents
                    && nextLevelMaxBits + remBits <= kFanChunkParentBits) {
                    nextLevel.push_back(parents[i]);
                    break;
                }
            }
            // Chunks are bounded by BOTH caps: at most kMaxParents parents, and at most
            // kMaxParentBits bits of payload. Fixed kMaxParents-sized chunks are not enough
            // once the bit cap can trigger this loop - picorv32's 7-parent/11-bit vertex forms
            // a single chunk under that rule, so its gather inherits all 7 parents and all 11
            // bits, the next round finds the gather over budget, and the tree grows a level per
            // round forever. Confirmed exactly that way: "did not converge after 10 rounds".
            //
            // At least one parent per chunk always, even if that single parent's own edge
            // exceeds the bit cap by itself (a 5-word edge cannot be split here - only
            // allocateOneEdge()'s direct-versus-memory decision can shrink it), so this always
            // makes progress instead of looping on an empty chunk.
            size_t chunkEnd = i + 1;
            int chunkBits = bitsOf(parents[i]);
            const BtrSimTaskEdge* const firstEp = findEdge(parents[i], targetp);
            bool chunkAllWar = firstEp && firstEp->isWar();
            while (chunkEnd < parents.size()) {
                const BtrSimTaskEdge* const nextEp = findEdge(parents[chunkEnd], targetp);
                const bool nextAllWar = chunkAllWar && nextEp && nextEp->isWar();
                const int maxParentsCap = nextAllWar ? kMaxParents : kFanChunkParents;
                const int maxBitsCap = nextAllWar ? kMaxParentBits : kFanChunkParentBits;
                if (static_cast<int>(chunkEnd - i) >= maxParentsCap) break;
                if (chunkBits + bitsOf(parents[chunkEnd]) > maxBitsCap) break;
                chunkBits += bitsOf(parents[chunkEnd]);
                chunkAllWar = nextAllWar;
                ++chunkEnd;
            }
            BtrSimTaskVertex* const firstParentp = parents[i];

            // Producer-side placement (Sec 6: "multiple local producers merge their
            // arguments into a single gatherer task... only the final, merged packet
            // crosses the NoC") - but only when there IS a single producer tile. Sec 6's
            // sentence is about LOCAL producers; when a chunk spans tiles, "the producer's
            // tile" is not a well-defined thing, and taking the first parent's tile is
            // actively harmful. The gather then sits on a tile the target is not on, so its
            // own merged relay is cross-tile and gets split into DTT chunks - and each of
            // those chunks is a NEW parent of the target, which puts the target back over
            // the limit, which rebuilds this tree, which re-splits the relay into fresh DTT
            // chunks, once per round forever. That is a real non-termination, not a slow
            // convergence: tests/stress/stress.v produced exactly 4 new relay edges every round
            // and died on allocate()'s 16-round cap, with one ASSIGNW at 9 parents and 9
            // children in every single round.
            //
            // Falling back to the target's tile (the same choice buildDttChunks() makes for
            // a DTT: "DTT_Task.TileId = Consumer.TileId") makes the merged relay same-tile,
            // so it spills to local L2 and earns ONE release edge instead of spawning a new
            // DTT chunk per five words. The chunk's own inbound edges are unaffected either
            // way: buildFanInTree copies each redirected child's existing allocation
            // forward, so those are never re-split by tile.
            bool oneProducerTile = !firstParentp->isExtern() && firstParentp->tileId() != 0;
            for (size_t j = i + 1; j < chunkEnd; ++j) {
                if (parents[j]->isExtern() || parents[j]->tileId() != firstParentp->tileId()) {
                    oneProducerTile = false;
                }
            }
            std::ostringstream label;
            label << "FANIN gather(" << (chunkEnd - i) << ") -> tile" << targetp->tileId();
            BtrSimTaskVertex* const gatherp = new BtrSimTaskVertex{&graph, label.str()};
            gatherp->tileId(oneProducerTile ? firstParentp->tileId() : targetp->tileId());
            gatherp->instrCost(kFanNodeInstrCost);
            gatherp->isFanGather(true);  // See maybeAddWarEdge()'s comment for why this matters

            // Aggregate this chunk's children into the gather's own outgoing relay edge -
            // see the "Real data relay" comment block above. The relay's own isCrossCycle
            // is *not* an OR across children. A gather MERGES several independent producers into one
            // *freshly computed* aggregate value, current as of the gather's own firing -
            // unlike a plain vertex, a gather has no fixed "reads a register" identity of
            // its own, so its outgoing relay is always an ordinary same-cycle hop
            // regardless of whether any individual child happened to arrive via a
            // cross-cycle (register-read) edge: that child's own lateness is already fully
            // paid for by *its own* parent->gather edge (still correctly per-child cross-
            // cycle below, which is what computeHopDepths() needs to place the gather
            // itself at the right depth) and does not propagate any further once the
            // value is sitting inside the gather. Concretely, this bug fired whenever one
            // gather chunk mixed a comb-derived same-cycle term with a register-read
            // term (tests/stress/stress.v's fanin_result: main_s2/main_s3/main_s4 alongside
            // delay_1/delay_2) - the two term-groups' contributions to the sum ended up
            // silently sourced from two different cycles' inputs.
            // buildFanOutTree() below does *not* need the same fix: every child of one
            // fan-out *source* shares that one source's single, fixed cross-cycle
            // identity (a source is a real vertex with one well-defined isRegCommit()-or-
            // not status - unlike a fan-in gather, it is never itself an ad hoc merge of
            // independent producers), so there is no mixing to lose there.
            uint32_t aggregateBits = 0;
            bool allWar = true;
            std::vector<BtrSimVarSegment> aggregateSegs;
            // Dedups by (var, wordOffset) across this chunk's parents - real bug found
            // and fixed (confirmed via a precise producer/consumer trace on a scalar
            // value fanning out to many consumers, not guessed): the same underlying
            // word can legitimately be needed by more than one parent in one chunk
            // (e.g. several independent writer tasks all reading the same scalar
            // EXTERN input, each via its own edge) - summing oldWords per-parent
            // (the previous behavior) counted such a word once per parent instead of
            // once overall, so the aggregate grew without bound as more parents shared
            // that value, defeating allocate()'s own convergence loop (a genuine,
            // confirmed-non-terminating oscillation, not just slow - tests/regfile/regfile.v,
            // 128 writers all reading one 'base' input). Harmless when every parent's
            // words are already disjoint (the common case, and every case this
            // mechanism was exercised against before) - this is a superset fix, not a
            // behavior change for that case.
            std::set<std::pair<const AstVar*, int>> seenWords;
            for (size_t j = i; j < chunkEnd; ++j) {
                BtrSimTaskVertex* const parentp = parents[j];
                BtrSimTaskEdge* const oldp = findEdge(parentp, targetp);
                UASSERT(oldp, "ButterSim backend: fan-in parent has no edge to its target");

                if (!oldp->isWar()) allWar = false;
                // effectiveSegments() (not oldp->bitWidth() directly) is the real word
                // count here, deliberately - on the second-or-later buildFanTrees()
                // round (catching WAR-driven overflow), 'oldp' may itself already be
                // an *allocated* edge whose bitWidth() only ever reflects its direct
                // portion (0 if it turned out fully memory-resident) - a real bug this
                // exact mismatch caused (see effectiveSegments()'s own comment):
                // aggregating by bitWidth() alone silently dropped or undercounted any
                // already-allocated child's memory-resident words, desyncing this
                // gather's own inbound word total from what it later tries to relay
                // onward, caught via a real crash on a synthetic wide/cross-tile test.
                const std::vector<BtrSimVarSegment> segs = effectiveSegments(oldp);
                int oldWords = 0;
                for (const BtrSimVarSegment& seg : segs) oldWords += seg.wordCount;
                UINFO(7, "  fan-in parent=" << parentp->name() << " oldWords=" << oldWords
                          << " isWar=" << oldp->isWar() << " oldp->bitWidth()=" << oldp->bitWidth());
                for (const BtrSimVarSegment& seg : segs) {
                    for (int w = 0; w < seg.wordCount; ++w) {
                        if (!seenWords.insert({seg.varp, seg.wordOffset + w}).second) continue;
                        aggregateSegs.push_back(BtrSimVarSegment{seg.varp, seg.wordOffset + w, 1});
                        aggregateBits += 64;
                    }
                }

                BtrSimTaskEdge* const newp = new BtrSimTaskEdge{
                    &graph, parentp, gatherp, oldp->bitWidth(), oldp->isCrossCycle()};
                newp->setVar(oldp->var(), oldp->wordOffset());
                newp->setSegments(oldp->segments());
                newp->setArgSlots(oldp->argSlot(), oldp->argSlotCount());
                newp->setMemWords(oldp->memOffset(), oldp->memWordCount(), oldp->memTileId());
                // A WAR edge redirected onto a gather node is still the same WAR edge -
                // V3BtrSimPrioritize (Phase 5) needs isWar() to find it and finalize its
                // same-cycle/cross-cycle classification against final depths. Without
                // this, a WAR edge caught up in fan-in redirection (as happens whenever
                // its target has, counting WAR "parents" too per Sec 6, over 8 of them)
                // would silently keep Phase 4's provisional isCrossCycle()==true forever.
                newp->isWar(oldp->isWar());
                // The packed layout travels with the payload it describes - a redirected edge
                // delivers the same words to a new target, still packed the same way.
                newp->setPackedFields(oldp->packedFields());
                // ...and an interior link of an already-split WAR chain stays interior
                // through any further split (see m_isWarRelay in V3BtrSimGraph.h). This
                // copy is what keeps "exactly one boundary per chain" true no matter how
                // many times a chain gets rerouted: the boundary always rides on the
                // copied link, every relay is interior, and neither property is
                // rediscovered from scratch on a later round.
                newp->isWarRelay(oldp->isWarRelay());
                // When buildFanInTree runs post-allocation (to split WAR-driven fan-in
                // overflow) and builds a multi-level tree (level >= 1), 'oldp' is the
                // previous iteration's unallocated gather->target relay. Replacing 'oldp'
                // with 'newp' (gather_L -> gather_{L+1}) makes 'newp' a permanent interior
                // relay edge that subsequent while-loop iterations never revisit (neither
                // endpoint is 'targetp'), so it must be queued for allocateNewRelayEdges().
                if (!oldp->isWar() && oldp->bitWidth() > 0 && oldp->argSlot() == -1
                    && oldp->memOffset() == -1) {
                    newRelaysOut.push_back(newp);
                }
                oldp->unlinkDelete();
            }

            // ALWAYS same-cycle, whether this gather aggregates real data or pure WAR
            // releases - the fix for Bug B (2026-08-19). This used to pass 'allWar' as the
            // relay's own isCrossCycle, which made a pure-WAR gather's relay a SECOND clock
            // boundary on a chain that already had one: the redirected child links above
            // keep their own (provisionally cross-cycle) WAR classification, so
            // reader -cross-> gather -cross-> writer held the writer back two cycles after
            // the read instead of the next one - i.e. it ordered the wrong pair of firings
            // and protected nothing (auditWarCoverage() in V3BtrSimPrioritize now reports
            // exactly this, with the real hop count; tests/warchain/warchain.v is the
            // isolated repro; on picorv32 it silently corrupted an instr_* decode flag in
            // roughly one long run in four).
            //
            // Same-cycle is the rule buildFanOutTree() below already spells out for data
            // edges - "splitting ONE edge into a chain must leave the clock boundary on
            // exactly ONE link of that chain" - and it was simply never applied to the
            // all-WAR case. Keeping the boundary on the child link and never on the relay
            // is what makes the composition correct for free: reader -cross-> gather
            // -same-> writer orders writer(k+1) after reader(k), which is exactly the
            // release the paper's Sec 4.3.4 / Fig. 9 protocol asks for (cross-tile: WAR =
            // consumer -> next cycle's DTT; same-tile: the same ordering against the
            // shared L2 slot), and it stays correct through any number of tree levels
            // because each added level adds a same-cycle hop, not a boundary.
            //
            // isWarRelay(true) marks the relay as an INTERIOR hop so Phase 5's
            // finalizeWarCycleClassification() leaves it alone - without it, that pass
            // would see isWar() and immediately re-derive a cross-cycle flag from depths,
            // undoing this.
            BtrSimTaskEdge* const relayp
                = new BtrSimTaskEdge{&graph, gatherp, targetp, aggregateBits, /*isCrossCycle:*/ false};
            if (aggregateSegs.size() > static_cast<size_t>(kMaxArgSlots)) {
                gatherp->tileId(targetp->tileId());
            }
            relayp->setSegments(aggregateSegs);
            if (allWar) {
                relayp->isWar(true);
                relayp->isWarRelay(true);
            }
            UINFO(5, "  fan-in relay gatherp=" << gatherp->name() << " -> target=" << targetp->name()
                      << " aggregateBits=" << aggregateBits << " aggregateSegs=" << aggregateSegs.size());
            levelRelays.push_back(relayp);  // Only committed to newRelaysOut if this level survives
            nextLevel.push_back(gatherp);
            nextLevelMaxBits += std::max(1, std::min(kMaxArgSlots, static_cast<int>(aggregateSegs.size())));
            i = chunkEnd;
        }
        parents = nextLevel;
    }
    // 'levelRelays' now holds exactly the last (surviving) level's relays - see this
    // function's opening comment for why every earlier level's must be discarded here.
    newRelaysOut.insert(newRelaysOut.end(), levelRelays.begin(), levelRelays.end());
}

void buildFanOutTree(BtrSimTaskGraph& graph, BtrSimTaskVertex* sourcep,
                     std::vector<BtrSimTaskEdge*>& newRelaysOut) {
    std::vector<BtrSimTaskVertex*> children;
    for (V3GraphEdge& edge : sourcep->outEdges()) children.push_back(edge.top()->as<BtrSimTaskVertex>());
    UINFO(5, "buildFanOutTree source=" << sourcep->name() << " children=" << children.size());

    // See the matching fix (and its comment) in buildFanInTree() above - identical
    // chunk-drift/dedup hazard, mirrored for the fan-out side.
    std::sort(children.begin(), children.end(),
              [sourcep](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                  const bool aSynth = ap->isSynthetic() && !ap->isExtern() && !ap->isSink();
                  const bool bSynth = bp->isSynthetic() && !bp->isExtern() && !bp->isSink();
                  if (aSynth != bSynth) return !aSynth;
                  const bool aLocal = (ap->tileId() == sourcep->tileId());
                  const bool bLocal = (bp->tileId() == sourcep->tileId());
                  if (aLocal != bLocal) return aLocal;
                  if (ap->tileId() != bp->tileId()) return ap->tileId() < bp->tileId();
                  return ap->id() < bp->id();
              });

    // See the matching fix (and its comment) in buildFanInTree() above - identical
    // dangling-pointer hazard, mirrored for the fan-out side.
    std::vector<BtrSimTaskEdge*> levelRelays;
    while (static_cast<int>(children.size()) > kMaxChildren) {
        std::vector<BtrSimTaskVertex*> nextLevel;
        levelRelays.clear();
        size_t i = 0;
        while (i < children.size()) {
            if (!nextLevel.empty() && (children.size() - i) == 1
                && static_cast<int>(nextLevel.size() + 1) <= kFanChunkChildren) {
                nextLevel.push_back(children[i]);
                break;
            }
            size_t chunkEnd = i + 1;
            const BtrSimTaskEdge* const firstEp = findEdge(sourcep, children[i]);
            bool chunkAllWar = firstEp && firstEp->isWar();
            while (chunkEnd < children.size()) {
                const BtrSimTaskEdge* const nextEp = findEdge(sourcep, children[chunkEnd]);
                const bool nextAllWar = chunkAllWar && nextEp && nextEp->isWar();
                const int maxChildrenCap = nextAllWar ? kMaxChildren : kFanChunkChildren;
                if (static_cast<int>(chunkEnd - i) >= maxChildrenCap) break;
                chunkAllWar = nextAllWar;
                ++chunkEnd;
            }
            BtrSimTaskVertex* const firstChildp = children[i];

            // Whether ANY child in this chunk is delivered through MEMORY. Such an edge exists
            // only via the same-tile allocation (allocateOneEdge stores to a scratchpad only
            // when producer and consumer share a tile), so every mem-edge child here lives on
            // the SOURCE's tile - asserted below, because the placement rule rests on it.
            bool chunkHasMemChild = false;
            bool oneChildTile = true;
            for (size_t j = i; j < chunkEnd; ++j) {
                if (children[j]->tileId() != firstChildp->tileId()) oneChildTile = false;
                BtrSimTaskEdge* const ep = findEdge(sourcep, children[j]);
                if (ep && ep->memWordCount() > 0) {
                    chunkHasMemChild = true;
                    UASSERT_OBJ(ep->memTileId() == sourcep->tileId(), sourcep,
                                "ButterSim backend: fan-out child's memory words live on tile "
                                    << ep->memTileId() << " but the source is on tile "
                                    << sourcep->tileId()
                                    << " - the same-tile-allocation premise broke");
                }
            }

            std::ostringstream label;
            label << "FANOUT distribute(" << (chunkEnd - i) << ") <- tile" << sourcep->tileId();
            BtrSimTaskVertex* const distp = new BtrSimTaskVertex{&graph, label.str()};
            const bool useSourceTile
                = chunkHasMemChild
                  || (!oneChildTile && !sourcep->isExtern() && sourcep->tileId() != 0);
            distp->tileId(useSourceTile ? sourcep->tileId() : firstChildp->tileId());
            distp->instrCost(kFanNodeInstrCost);
            distp->isFanDistribute(true);  // See maybeAddWarEdge()'s comment for why this matters

            // See the matching comment in buildFanInTree() above - identical treatment,
            // just gathering this source's fan-out children instead of a target's
            // fan-in parents.
            uint32_t aggregateBits = 0;
            bool allWar = true;
            std::vector<BtrSimVarSegment> aggregateSegs;
            // Dedups by (var, wordOffset) across this chunk's children - see the
            // matching comment (and the real, confirmed bug it fixes) in
            // buildFanInTree() above; identical reasoning, mirrored for the fan-out
            // side (many consumers of one fan-out source all needing the exact same
            // word - e.g. many writer tasks all reading the same scalar EXTERN input -
            // otherwise inflates the aggregate without bound).
            std::set<std::pair<const AstVar*, int>> seenWords;
            for (size_t j = i; j < chunkEnd; ++j) {
                BtrSimTaskVertex* const childp = children[j];
                BtrSimTaskEdge* const oldp = findEdge(sourcep, childp);
                UASSERT(oldp, "ButterSim backend: fan-out child has no edge from its source");

                if (!oldp->isWar()) allWar = false;
                // effectiveSegments(), not oldp->bitWidth() directly - see the matching
                // fix (and its comment) in buildFanInTree() above; identical reasoning.
                const std::vector<BtrSimVarSegment> segs = effectiveSegments(oldp);
                int oldWords = 0;
                for (const BtrSimVarSegment& seg : segs) oldWords += seg.wordCount;
                UINFO(7, "  fan-out child=" << childp->name() << " oldWords=" << oldWords
                          << " isWar=" << oldp->isWar() << " oldp->bitWidth()=" << oldp->bitWidth());
                for (const BtrSimVarSegment& seg : segs) {
                    for (int w = 0; w < seg.wordCount; ++w) {
                        if (!seenWords.insert({seg.varp, seg.wordOffset + w}).second) continue;
                        aggregateSegs.push_back(BtrSimVarSegment{seg.varp, seg.wordOffset + w, 1});
                        aggregateBits += 64;
                    }
                }

                BtrSimTaskEdge* const newp = new BtrSimTaskEdge{
                    &graph, distp, childp, oldp->bitWidth(), oldp->isCrossCycle()};
                newp->setVar(oldp->var(), oldp->wordOffset());
                newp->setSegments(oldp->segments());
                newp->setArgSlots(oldp->argSlot(), oldp->argSlotCount());
                newp->setMemWords(oldp->memOffset(), oldp->memWordCount(), oldp->memTileId());
                newp->isWar(oldp->isWar());
                // See the matching copies (and their comments) in buildFanInTree() above.
                newp->setPackedFields(oldp->packedFields());
                newp->isWarRelay(oldp->isWarRelay());
                // When buildFanInTree runs post-allocation (to split WAR-driven fan-in
                // overflow) and builds a multi-level tree (level >= 1), 'oldp' is the
                // previous iteration's unallocated gather->target relay. Replacing 'oldp'
                // with 'newp' (gather_L -> gather_{L+1}) makes 'newp' a permanent interior
                // relay edge that subsequent while-loop iterations never revisit (neither
                // endpoint is 'targetp'), so it must be queued for allocateNewRelayEdges().
                if (!oldp->isWar() && oldp->bitWidth() > 0 && oldp->argSlot() == -1
                    && oldp->memOffset() == -1) {
                    newRelaysOut.push_back(newp);
                }
                oldp->unlinkDelete();
            }

            // ALWAYS same-cycle, exactly as buildFanInTree()'s own internal relay is, and
            // for the same reason: splitting ONE edge into a chain must leave the clock
            // boundary on exactly ONE link of that chain. This used to pass anyCrossCycle
            // here while the distp->childp edges above independently kept oldp's own flag, so
            // a relayed cross-cycle edge carried TWO boundaries and its consumer read the
            // value a whole cycle late (a two-level tree, three). Putting the boundary on the
            // child edges and never on the relay also handles a chunk that MIXES cross-cycle
            // and same-cycle children, which anyCrossCycle could not: each child keeps its
            // own answer instead of inheriting the most pessimistic one in its chunk.
            //
            // It then kept passing 'allWar' - the same mistake, surviving for the one case
            // where every child is a WAR release rather than real data (Bug B, fixed
            // 2026-08-19; see buildFanInTree()'s matching comment for the full account and
            // tests/warchain/warchain.v for the repro). A release chain is a chain like any
            // other: reader -same-> distribute -cross-> writer orders writer(k+1) after
            // reader(k), which is the release Sec 4.3.4 / Fig. 9 asks for, while the old
            // cross-cross pair ordered writer(k+2) after reader(k) and protected nothing.
            // This is also what makes the relay PLACEMENT-AWARE, which is the point: a
            // same-cycle relay is pulled into the reader's own cycle by computeHopDepths()
            // (depth reader+1) instead of floating a cycle behind it, so only the final hop
            // into the writer crosses.
            //
            // The relay task therefore runs in the PRODUCER's cycle (depth source+1) and its
            // consumers in the next, which is also what makes the depth sweep count relay
            // hops - they really do occupy pipeline slots, so P grows to admit them.
            //
            // Isolated repro: tests/fanoutdelay/fanoutdelay.v. On picorv32 this was why
            // mem_do_rinst reached different consumers in different cycles (some +2, some +3),
            // so mem_valid never asserted and the core never fetched.
            BtrSimTaskEdge* const relayp
                = new BtrSimTaskEdge{&graph, sourcep, distp, aggregateBits, /*isCrossCycle:*/ false};
            if (aggregateSegs.size() > static_cast<size_t>(kMaxArgSlots)
                && !sourcep->isExtern() && sourcep->tileId() != 0) {
                distp->tileId(sourcep->tileId());
            }
            relayp->setSegments(aggregateSegs);
            if (allWar) {
                relayp->isWar(true);
                relayp->isWarRelay(true);
            }
            UINFO(5, "  fan-out relay source=" << sourcep->name() << " -> distp=" << distp->name()
                      << " aggregateBits=" << aggregateBits << " aggregateSegs=" << aggregateSegs.size());
            levelRelays.push_back(relayp);  // Only committed to newRelaysOut if this level survives
            nextLevel.push_back(distp);
            i = chunkEnd;
        }
        children = nextLevel;
    }
    // 'levelRelays' now holds exactly the last (surviving) level's relays - see
    // buildFanInTree()'s opening comment for why every earlier level's must be
    // discarded here.
    newRelaysOut.insert(newRelaysOut.end(), levelRelays.begin(), levelRelays.end());
}

// Returns every newly-created gather/distribute relay edge (see buildFanInTree()/
// buildFanOutTree() above) still needing Algorithm-4-style allocation - empty on the
// first call (nothing to reduce until real edges exist), non-empty on the second
// (catching WAR-edge-driven overflow - see allocate() below for why this matters).
std::vector<BtrSimTaskEdge*> buildFanTrees(BtrSimTaskGraph& graph) {
    std::vector<BtrSimTaskEdge*> newRelays;
    std::vector<BtrSimTaskVertex*> tasks;
    for (V3GraphVertex& vtx : graph.vertices()) tasks.push_back(vtx.as<BtrSimTaskVertex>());
    for (BtrSimTaskVertex* const taskp : tasks) {
        size_t parentCount = 0;
        for (V3GraphEdge& edge : taskp->inEdges()) {
            (void)edge;
            ++parentCount;
        }
        // Bits as well as edges - see buildFanInTree()'s own comment on why the two caps are
        // independent, and on the picorv32 vertex that satisfies one and violates the other.
        int parentBits = 0;
        for (V3GraphEdge& edge : taskp->inEdges()) {
            parentBits += std::max(1, edge.as<BtrSimTaskEdge>()->argSlotCount());
        }
        if (static_cast<int>(parentCount) > kMaxParents || parentBits > kMaxParentBits) {
            // Attributed before building, because building destroys the evidence - see
            // BtrSimFanTreeCause in the header for why the two causes call for different fixes.
            if (static_cast<int>(parentCount) > kMaxParents) {
                ++s_fanTreeCause.faninByParentCount;
            } else {
                ++s_fanTreeCause.faninByBitsOnly;
            }
            buildFanInTree(graph, taskp, newRelays);
        }

        size_t childCount = 0;
        for (V3GraphEdge& edge : taskp->outEdges()) {
            (void)edge;
            ++childCount;
        }
        if (static_cast<int>(childCount) > kMaxChildren) {
            ++s_fanTreeCause.fanoutByChildCount;
            buildFanOutTree(graph, taskp, newRelays);
        }
    }
    return newRelays;
}

// --- Dynamic-array barrier: tile-memory reservation + WAR protection -------
//
// A dynamic-array variable's own data never flows through an ordinary BtrSimTaskEdge
// payload at all (every edge to/from its BARRIER vertex carries zero bits - see
// V3BtrSimGraph.cpp's own comment on why) - it moves directly between an accessing
// task's body and tile-local memory, a side-channel entirely outside the
// argSlot()/memOffset() machinery allocateOneEdge() above manages for ordinary edges.
// That side-channel still needs its own once-per-array tile-memory reservation
// (arrayTileMemBase()) and its own WAR protection (the identical race an ordinary
// same-tile memory spill already guards against - see maybeAddWarEdge()'s own
// comment - applies just as much to a dynamically-addressed array's storage, just
// without a specific word to point at, only the array's tile as a whole).
//
// Runs once, at the very start of allocate() (before the first buildFanTrees() call),
// deliberately: the reservation itself doesn't depend on anything else in this file
// having run yet (a barrier's tileId() and barrierVarp() are already fixed by
// V3BtrSimPartition, Phase 2), and running the WAR-protection step first means its own
// new edges are already present by the time the first buildFanTrees() call assesses
// vertex degree, converging in as few rounds as possible.
void allocateArrayBarriers(BtrSimTaskGraph& graph, TileMemAllocator& tileMem) {
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const barrierp = vtx.as<BtrSimTaskVertex>();
        if (!barrierp->isArrayBarrier()) continue;

        const int words = static_cast<int>(arrayWordCount(barrierp->barrierVarp()));
        const int base = tileMem.allocate(barrierp->tileId(), words);
        barrierp->arrayTileMemBase(base);
        UINFO(5, "  array barrier " << barrierp->name() << ": var="
                     << barrierp->barrierVarp()->prettyNameQ() << " tile=" << barrierp->tileId()
                     << " base=" << base << " words=" << words);

        // Every real writer's *next* firing must wait until the array's real readers
        // (reached by redirecting through this barrier - see maybeAddWarEdge()'s own
        // comment on isArrayBarrier()) have finished this firing's reads, exactly like
        // an ordinary same-tile memory spill's producer/consumer pair already gets via
        // allocateOneEdge()'s own maybeAddWarEdge() call - this is that same protection,
        // for a producer/consumer pair that (unlike an ordinary edge) never goes
        // through allocateOneEdge() at all, since its payload is zero bits by
        // construction (see this function's own opening comment).
        std::vector<BtrSimTaskVertex*> writers;
        for (V3GraphEdge& edge : barrierp->inEdges()) writers.push_back(edge.fromp()->as<BtrSimTaskVertex>());
        if (writers.size() <= static_cast<size_t>(kMaxParents)) {
            for (BtrSimTaskVertex* const writerp : writers) maybeAddWarEdge(graph, barrierp, writerp);
            continue;
        }
        // Only head writers (minimal under same-cycle reachability) need direct WAR
        // edges when an array barrier has a high writer fan-in (> kMaxParents): if
        // w0 ->+_same w, holding back w0 in cycle k+1 (or after r in cycle k)
        // transitively holds back w along that permanent same-cycle chain.
        std::vector<BtrSimTaskVertex*> headWriters;
        for (BtrSimTaskVertex* const wp : writers) {
            bool hasAncestorWriter = false;
            for (BtrSimTaskVertex* const otherp : writers) {
                if (otherp != wp && canReach(otherp, wp)) {
                    hasAncestorWriter = true;
                    break;
                }
            }
            if (!hasAncestorWriter) headWriters.push_back(wp);
        }
        for (BtrSimTaskVertex* const writerp : headWriters) maybeAddWarEdge(graph, barrierp, writerp);
    }
}

// Defensive regression guard, cheap to run once: by construction, a round with zero new
// relays (allocate()'s own loop-exit condition) implies every vertex already satisfies
// both caps - buildFanTrees() unconditionally rebuilds any vertex it finds over either
// cap, and buildFanInTree()/buildFanOutTree()'s own while loop can't produce zero relays
// while there's still an over-cap vertex to fix. Kept as an explicit post-pass contract check
// so any future change to fan-tree or bit-budget logic cannot silently emit a graph exceeding
// kMaxParents (8), kMaxParentBits (8), or kMaxChildren (64).
void checkDegreeInvariant(BtrSimTaskGraph& graph) {
    // Every violation is collected and reported before dying, rather than dying on the first.
    // One overflowing vertex and forty of them call for completely different fixes (a budget
    // tweak versus a structural one), and that is exactly what you cannot tell from the first
    // one. Counts are rendered with cvtToStr() rather than streamed - streaming the int into
    // v3fatal's own stream printed it as a character ('b' for 98), which made the number
    // useless precisely when it mattered most.
    std::vector<string> violations;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
        size_t parentCount = 0;
        for (V3GraphEdge& edge : vp->inEdges()) {
            (void)edge;
            ++parentCount;
        }
        size_t childCount = 0;
        for (V3GraphEdge& edge : vp->outEdges()) {
            (void)edge;
            ++childCount;
        }
        // The bit budget is a separate check from the parent count - see kMaxParentBits.
        int parentBits = 0;
        int warParents = 0;
        for (V3GraphEdge& edge : vp->inEdges()) {
            const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            parentBits += std::max(1, ep->argSlotCount());
            if (ep->argSlotCount() == 0) ++warParents;
        }
        if (parentBits > kMaxParentBits) {
            violations.push_back("needs " + cvtToStr(parentBits) + " parent-mask bits ("
                                 + cvtToStr(parentCount) + " parents, of which "
                                 + cvtToStr(warParents) + " payload-free) : " + vp->name());
        }
        if (static_cast<int>(parentCount) > kMaxParents
            || static_cast<int>(childCount) > kMaxChildren) {
            violations.push_back("has " + cvtToStr(parentCount) + " parents / "
                                 + cvtToStr(childCount) + " children : " + vp->name());
        }
    }
    if (violations.empty()) return;
    for (const string& v : violations) std::cout << "- ButterSim AllocateArgs OVERFLOW: " << v << "\n";
    v3fatal("ButterSim backend: "
            << violations.size()
            << " vertex/vertices exceed the descriptor's 8-bit parent mask or the 8-parent/"
               "64-child degree limit after fan-tree convergence (each listed above) - "
               "investigate allocateDirectWords()'s bit budget and buildFanTrees()'s trigger "
               "rather than raising either limit");
}

// Give every payload-free inbound edge of every vertex its own parent bit - see
// BtrSimTaskEdge::m_parentBit and btrsim_runtime.h's own parent-bit comment for why one is needed
// at all. Runs last, once no further edges can appear, because a bit's meaning is "one of this
// consumer's parents" and a late edge would invalidate an earlier assignment.
//
// A payload-carrying edge needs nothing: its bits ARE its ARG slots. So the only work is to
// mark those slots used and hand out the remaining bits, preferring the three that no ARG
// register can occupy and spilling downward when a consumer has more payload-free parents than
// that. checkDegreeInvariant() already caps a vertex at 8 parents, which is exactly the number
// of bits available, so the fatal below should be unreachable - it is here because the failure
// it would otherwise cause is a silent hang, not a wrong answer.
void assignParentBits(BtrSimTaskGraph& graph) {
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const vtxp = vtx.as<BtrSimTaskVertex>();
        uint8_t used = 0;
        std::vector<BtrSimTaskEdge*> payloadFree;
        for (V3GraphEdge& edge : vtxp->inEdges()) {
            BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
            edgep->parentBit(-1);
            if (edgep->argSlotCount() > 0) {
                for (int i = 0; i < edgep->argSlotCount(); ++i) {
                    used |= static_cast<uint8_t>(1U << (edgep->argSlot() + i));
                }
            } else {
                payloadFree.push_back(edgep);
            }
        }
        // Sorted so which edge gets which bit is reproducible across runs rather than a
        // function of graph-construction order. Correctness does not depend on it - producer
        // and consumer both read the bit back off the same edge - but this project has been
        // bitten before by letting construction order reach generated output.
        std::stable_sort(payloadFree.begin(), payloadFree.end(),
                         [](const BtrSimTaskEdge* a, const BtrSimTaskEdge* b) {
                             if (a->isWar() != b->isWar()) return !a->isWar();
                             if (a->memOffset() != b->memOffset()) {
                                 return a->memOffset() < b->memOffset();
                             }
                             return a->fromp()->as<BtrSimTaskVertex>()->name()
                                    < b->fromp()->as<BtrSimTaskVertex>()->name();
                         });
        for (BtrSimTaskEdge* const edgep : payloadFree) {
            int bit = -1;
            for (int ordinal = 0; ordinal < 8; ++ordinal) {
                const int candidate = btrsimSyncBitOrder(ordinal);
                if (!(used & (1U << candidate))) {
                    bit = candidate;
                    break;
                }
            }
            if (bit < 0) {
                // Deliberately v3fatal, not UASSERT_OBJ: a synthetic vertex (DTT, fan node,
                // barrier, SINK) has no origp() to attach a source location to, and calling it
                // is itself a hard internal error - so the report has to stand on the vertex's
                // own name and counts.
                int argBits = 0;
                for (int i = 0; i < 8; ++i) {
                    if (used & (1U << i)) ++argBits;
                }
                std::ostringstream detail;
                for (V3GraphEdge& edge : vtxp->inEdges()) {
                    const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
                    detail << "\n        from '" << ep->fromp()->as<BtrSimTaskVertex>()->name()
                           << "' argSlot=" << ep->argSlot() << " argSlotCount="
                           << ep->argSlotCount() << " memOffset=" << ep->memOffset()
                           << " memWordCount=" << ep->memWordCount()
                           << (ep->isWar() ? " WAR" : "");
                }
                v3fatal("ButterSim backend: task '"
                        << vtxp->name() << "' needs more than 8 parent bits ("
                        << argBits << " bits already claimed by argument slots, plus "
                        << payloadFree.size()
                        << " payload-free parents) - the descriptor's parent mask is 8 bits "
                           "wide, so its fan-in must be reduced further. Inbound edges:"
                        << detail.str());
            }
            used |= static_cast<uint8_t>(1U << bit);
            edgep->parentBit(bit);
        }
    }
}

void foldRedundantFanNodes(BtrSimTaskGraph& graph) {
    bool changed = true;
    while (changed) {
        changed = false;
        std::vector<BtrSimTaskVertex*> vtxs;
        for (V3GraphVertex& vtx : graph.vertices()) vtxs.push_back(vtx.as<BtrSimTaskVertex>());
        for (BtrSimTaskVertex* const vp : vtxs) {
            if (vp->isFanGather()) {
                std::vector<BtrSimTaskEdge*> outE, inE;
                for (V3GraphEdge& e : vp->outEdges()) outE.push_back(e.as<BtrSimTaskEdge>());
                for (V3GraphEdge& e : vp->inEdges()) inE.push_back(e.as<BtrSimTaskEdge>());
                if (outE.size() != 1 || inE.empty()) continue;
                BtrSimTaskEdge* const relayp = outE.front();
                if (relayp->argSlotCount() != 0 || relayp->memWordCount() != 0
                    || relayp->isCrossCycle()) {
                    continue;
                }
                BtrSimTaskVertex* const targetp = relayp->top()->as<BtrSimTaskVertex>();
                bool ok = true;
                for (BtrSimTaskEdge* const ep : inE) {
                    BtrSimTaskVertex* const pp = ep->fromp()->as<BtrSimTaskVertex>();
                    if (ep->argSlotCount() != 0 || ep->memWordCount() != 0 || pp == targetp
                        || findEdge(pp, targetp)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                int tgtParents = 0, tgtBits = 0;
                for (V3GraphEdge& te : targetp->inEdges()) {
                    ++tgtParents;
                    tgtBits += std::max(1, te.as<BtrSimTaskEdge>()->argSlotCount());
                }
                const int add = static_cast<int>(inE.size()) - 1;
                if (tgtParents + add > kMaxParents || tgtBits + add > kMaxParentBits) continue;
                for (BtrSimTaskEdge* const ep : inE) {
                    BtrSimTaskVertex* const pp = ep->fromp()->as<BtrSimTaskVertex>();
                    BtrSimTaskEdge* const newp
                        = new BtrSimTaskEdge{&graph, pp, targetp, 0, ep->isCrossCycle()};
                    newp->isWar(ep->isWar());
                    newp->isWarRelay(ep->isWarRelay());
                    ep->unlinkDelete();
                }
                relayp->unlinkDelete();
                vp->unlinkDelete(&graph);
                changed = true;
                break;
            }
        }
    }
}

}  // namespace

const BtrSimFanTreeCause& V3BtrSimDAllocateArgs::fanTreeCause() { return s_fanTreeCause; }

void V3BtrSimDAllocateArgs::allocate(BtrSimTaskGraph& graph) {
    s_fanTreeCause = BtrSimFanTreeCause{};
    TileMemAllocator tileMem;
    // Dynamic-array barriers first (see allocateArrayBarriers()'s own comment for why
    // this must run before the very first buildFanTrees() call below) - a no-op for
    // every design with no dynamic-array variable at all.
    allocateArrayBarriers(graph, tileMem);
    buildFanTrees(graph);  // First pass: reduce RAW-edge-driven overflow before allocating
    std::unordered_map<BtrSimTaskVertex*, int> slotsUsedOf;
    allocateArgsAndDtts(graph, tileMem, slotsUsedOf);

    // Repeat: catch overflow driven by the WAR edges just added. Allocating a new relay
    // edge can itself call maybeAddWarEdge() (a memory-spilled or cross-tile relay needs
    // the exact same selective-WAR treatment as any other edge), which can push some
    // *other* vertex over the 8-parent/64-child limit for the first time - confirmed
    // empirically, not assumed: a single extra round was not enough on complex designs,
    // leaving a vertex with 9 parents. Loop until a round adds no new relay edges; each
    // edges, rather than assuming one extra round always suffices; each round's new
    // relays share tileMem/slotsUsedOf with every previous round so a relay landing on
    // an already-visited consumer continues from its real remaining budget instead of
    // reopening it. Capped defensively - this converges quickly in every design tried
    // (each round only concerns freshly-added WAR edges layered on an already-mostly-
    // reduced graph), but the loop is not bounded by construction, so don't assume.
    constexpr int kMaxRounds = 64;
    for (int round = 0; round < kMaxRounds; ++round) {
        UINFO(4, "allocate() convergence round " << round);
        const std::vector<BtrSimTaskEdge*> newRelays = buildFanTrees(graph);
        if (newRelays.empty()) {
            foldRedundantFanNodes(graph);
            checkDegreeInvariant(graph);
            assignParentBits(graph);
            return;
        }
        UINFO(4, "  round " << round << ": " << newRelays.size() << " new relay edges to allocate");
        allocateNewRelayEdges(graph, tileMem, slotsUsedOf, newRelays);
    }
    v3fatal("ButterSim backend: fan-in/fan-out tree construction did not converge after "
            << kMaxRounds
            << " rounds - likely a design with pathologically many WAR edges "
               "concentrated on one task");
}
