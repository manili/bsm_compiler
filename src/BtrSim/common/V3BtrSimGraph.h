// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Whole-design ButterSim task graph (Extract + Unroll)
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
//
// Builds a whole-design task graph spanning both combinational logic and
// register/clock-cycle boundaries (unlike V3Dfg, which is intentionally
// combinational-only; see V3DfgAstToDfg.cpp). Modeled on LogicMTask /
// OrderMTaskGraph (see V3OrderMTaskGraph.h) rather than DfgVertex/DfgGraph,
// since it needs to be a persistent structure built and consumed entirely
// by the ButterSim backend, independent of Verilator's own scheduling graphs.
//
// Implements the "Extract" + "Unroll" passes of the ButterSim compiler pipeline.
// Non-blocking register commits ('<=') become explicit cross-cycle BtrSimTaskEdges
// (IsCrossCycle=true, CycleOffset=1) rather than separate register vertices -
// folding the ASH cycle-unrolling transform (MICRO '23 ASH Paper Fig. 8)
// directly into graph construction.
//
// Runs inside V3EmitBtrSim::emit() strictly after Verilator's stock AST width,
// unroll, and constant-folding passes, replacing the stock V3EmitC backend.
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMGRAPH_H_
#define VERILATOR_V3BTRSIMGRAPH_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Graph.h"

#include <algorithm>
#include <memory>
#include <string>
#include <vector>

class AstNetlist;
class AstNode;
class AstVar;

//=============================================================================
// BtrSimTaskEdge - one dataflow edge in the whole-design ButterSim task graph.
// Corresponds to a single 'push_args' call in the generated C++ (before
// argument allocation/DTT-splitting in a later pass).

// One contiguous run of an original RTL variable's words within some edge's payload.
// A plain (non-aggregate) edge's payload is fully described by its own var()/
// wordOffset()/bitWidth() alone - no VarSegment list needed. A fan-in/fan-out relay
// edge's payload is the *concatenation* of several original producers'/consumers'
// payloads (Sec 6: "multiple local producers merge their arguments into a single
// gatherer task... only the final, merged packet crosses the NoC" - the merged packet
// still needs to be un-mergeable at whichever real task ultimately reconstructs each
// original variable), so it needs an explicit, ordered list instead - see
// BtrSimTaskEdge::segments() and V3BtrSimDAllocateArgs.cpp's effectiveSegments()/
// sliceSegments().
struct BtrSimVarSegment {
    const AstVar* varp;
    int wordOffset;  // Word offset within varp's own flattened layout
    int wordCount;
};

// Where one field of an edge's payload sits, once several NARROW fields have been packed
// into shared 64-bit payload words (V3BtrSimDAllocateArgs' packPayload()).
//
// Without packing, a payload word carries exactly one (variable, word) pair however few of
// its 64 bits mean anything - a 1-bit flag costs a whole word, and therefore a whole argument
// register out of five and a whole parent-mask bit out of eight. That representation is what
// the cost census measures: picorv32 moves 1638 payload words per cycle carrying 9914
// significant bits (~6 per word), and 51 of its spills to tile memory exist only because
// enough 1-bit signals converged on one consumer to overflow its five registers - each of
// those spills also costing a memory relay and a WAR release edge.
//
// An edge either has an empty packedFields() (every payload word holds one whole word of one
// variable - the original model, still used for anything wide, array-backed, or facing a
// hand-written harness) or a complete list of these, one per field, and then the field list -
// not the segment list - describes the payload's real layout.
struct BtrSimPackedField final {
    const AstVar* varp;
    int varWord;  // Word offset within varp's own flattened layout
    int payloadWord;  // Which of this edge's payload words holds this field
    int bitOffset;  // Bit position of this field within that word
    int bitWidth;  // Significant bits of this field (1..64)
};

class BtrSimTaskEdge final : public V3GraphEdge {
    VL_RTTI_IMPL(BtrSimTaskEdge, V3GraphEdge)

    uint32_t m_bitWidth;  // Width of the value carried by this edge, in bits
    bool m_isCrossCycle;  // True if this edge crosses a clock-cycle boundary (a register)
    uint32_t m_cycleOffset;  // Cycles this edge spans (0 = same cycle, 1 = next cycle)

    // V3BtrSimDAllocateArgs (Phase 4) fields - default/unset until that pass runs.
    int m_argSlot = -1;  // First push_args ARG slot (0-4) this edge fills on its target's
                         // function signature, or -1 if this edge carries no direct-
                         // register payload (a pure sync edge, a WAR edge, or a same-tile
                         // memory-spill's sync edge - see V3BtrSimDAllocateArgs.cpp).
    int m_argSlotCount = 0;  // Number of consecutive slots from argSlot (0 if argSlot==-1)
    int m_memOffset = -1;  // Tile-local memory word-offset this edge's data is written/read
                           // at (the tile is always derivable from this edge's endpoints -
                           // a memory-carrying edge is always same-tile by construction), or
                           // -1 if this edge carries no memory traffic.
    int m_memWordCount = 0;  // Number of words at memOffset (0 if memOffset==-1)
    int m_memTileId = -1;  // Tile whose allocator issued memOffset (-1 if unallocated)
    // Which of the consumer's 8 parent bits this edge delivers, when it carries no direct-
    // register payload (argSlotCount()==0). A payload-carrying edge does not use this: its
    // bits are ARG<argSlot()> .. ARG<argSlot()+argSlotCount()-1>.
    //
    // Why a payload-free edge needs its own bit: the merge unit completes a task by comparing
    // the set of parent bits it EXPECTS against the set it has RECEIVED (see btrsim_runtime.h's
    // own parent-bit comment), and a descriptor delivering no bits at all is invisible to that
    // comparison - so a sync/WAR/memory-relay parent with no bit could never be waited for.
    //
    // Allocated by V3BtrSimDAllocateArgs (assignParentBits()), i.e. by the same pass that decides
    // arg slots, deliberately: the producer's emitted bit and the consumer's expected mask must
    // agree exactly, and deriving each independently in the two emitters would let them drift
    // into a task that either never fires or fires on a partial argument set - with nothing
    // locally wrong in either file.
    int m_parentBit = -1;  // 0-7, or -1 if this edge carries a direct-register payload instead
    bool m_isWar = false;  // True for a WAR edge synthesized by V3BtrSimDAllocateArgs's
                           // maybeAddWarEdge() (Phase 4). Unlike every other edge kind, a
                           // WAR edge's isCrossCycle() is only provisionally true until
                           // V3BtrSimPrioritize (Phase 5) finalizes it against real depths -
                           // see V3BtrSimPrioritize.cpp.
    bool m_isWarRelay = false;  // True for an INTERIOR link of a WAR release chain: the
                                // fan-tree relay edge Algorithm 5 inserts when a release
                                // edge has to be rerouted through a synthetic gather/
                                // distribute node (V3BtrSimDAllocateArgs.cpp's
                                // buildFanInTree()/buildFanOutTree()). Such a link is
                                // same-cycle FINALLY, not provisionally: it is one hop of a
                                // chain whose single clock boundary rides on a different
                                // link, so V3BtrSimPrioritize must not re-classify it against
                                // depths the way it does an ordinary (boundary) WAR edge.
                                //
                                // Why the distinction has to exist at all ("Bug B", fixed
                                // 2026-08-19): splitting one edge into a chain must leave
                                // the clock boundary on exactly ONE link of that chain -
                                // the rule buildFanOutTree() already documents for DATA
                                // edges. A WAR chain used to get that wrong, because every
                                // link was marked isWar() and Phase 5 then classified each
                                // one independently by depth: two links, two boundaries,
                                // and a release that holds the writer back two cycles after
                                // the read instead of the next one - which orders nothing
                                // about the firing that actually clobbers the word. Marking
                                // the relay hops keeps the count at exactly one.

    // V3BtrSimPrioritize (Phase 5) fields - default/unset until that pass runs.
    int m_tsOffset = 0;  // This edge's push_args timestamp offset (Algorithm 6): the
                         // target fires at the source's own timestamp plus this value.
    bool m_needsBootstrap = false;  // True if this edge's source would need a negative
                                    // (cycle -1) timestamp to satisfy the target's very
                                    // first (cycle 0) firing - i.e. no real task can send
                                    // it, so main() must inject a dummy descriptor instead
                                    // (Algorithm 6 Sec 3; V3BtrSimPrioritize.cpp).

    // V3BtrSimGraph (Phase 1) field, needed by V3BtrSimDEmitTask (Phase 6) - which original
    // RTL variable this edge's value came from, and where within that variable's
    // flattened word layout. Set at edge-creation time in V3BtrSimGraph.cpp and threaded
    // through unchanged (or offset-adjusted, for a DTT chunk) by every later pass that
    // rewires/splits edges (V3BtrSimDCoarsen's mergeInto, V3BtrSimDAllocateArgs's DTT/fan-tree
    // creation) - exactly like bitWidth()/isCrossCycle() already are. Without this,
    // Phase 6 has no way to know which local variable/slice a given push_args argument
    // or tile-memory word should be read from or written into.
    const AstVar* m_var = nullptr;
    int m_wordOffset = 0;  // 64-bit-word offset within var()'s flattened layout that
                           // this edge's data starts at (0 for a scalar var or the first
                           // word of a wider one; a DTT chunk's own sub-range is added on
                           // top of whatever base offset the split edge already had).

    // Only ever non-empty on a fan-in/fan-out relay edge (V3BtrSimDAllocateArgs.cpp) -
    // see BtrSimVarSegment's comment above. Empty means "this edge's payload is fully
    // described by var()/wordOffset()/bitWidth() alone" - the common case for every
    // ordinary edge.
    std::vector<BtrSimVarSegment> m_segments;

    // See BtrSimPackedField above. Set only by V3BtrSimDAllocateArgs' packPayload(), and only for
    // an edge whose narrow fields genuinely fit in fewer words than one-per-field.
    std::vector<BtrSimPackedField> m_packedFields;

public:
    BtrSimTaskEdge(V3Graph* graphp, V3GraphVertex* fromp, V3GraphVertex* top, uint32_t bitWidth,
                bool isCrossCycle = false)
        : V3GraphEdge{graphp, fromp, top, 1}
        , m_bitWidth{bitWidth}
        , m_isCrossCycle{isCrossCycle}
        , m_cycleOffset{isCrossCycle ? 1U : 0U} {}

    uint32_t bitWidth() const { return m_bitWidth; }
    void bitWidth(uint32_t w) { m_bitWidth = w; }
    bool isCrossCycle() const { return m_isCrossCycle; }
    // Setter needed only by V3BtrSimPrioritize, to finalize a WAR edge's provisional
    // cross-cycle flag once real depths are known (see isWar() above and
    // V3BtrSimPrioritize.cpp). Keeps cycleOffset() in sync rather than letting the two
    // fields drift apart.
    void isCrossCycle(bool flag) {
        m_isCrossCycle = flag;
        m_cycleOffset = flag ? 1U : 0U;
    }
    uint32_t cycleOffset() const { return m_cycleOffset; }

    int argSlot() const { return m_argSlot; }
    int argSlotCount() const { return m_argSlotCount; }
    void setArgSlots(int slot, int count) {
        m_argSlot = slot;
        m_argSlotCount = count;
    }
    int memOffset() const { return m_memOffset; }
    int memWordCount() const { return m_memWordCount; }
    // The tile whose allocator issued memOffset(). Offsets are PER-TILE bump-counter
    // values, so an offset is only meaningful against the tile it was allocated on -
    // and Phase 4's fan-tree redirects copy an already-allocated edge's offsets onto a
    // new edge whose own endpoints may sit on DIFFERENT tiles. Phase 6 addressing the
    // memory through an endpoint's tile instead of this field silently aliased two
    // unrelated allocations onto one word (picorv32, P=19 graph: a redirected
    // distribute's copied [23..25] against a DTT chunk's fresh [24..28], both applied
    // to tile 3 - seven corrupted words, memif wedged).
    int memTileId() const { return m_memTileId; }
    void setMemWords(int offset, int count, int tileId) {
        m_memOffset = offset;
        m_memWordCount = count;
        m_memTileId = tileId;
    }
    bool isWar() const { return m_isWar; }
    void isWar(bool flag) { m_isWar = flag; }
    bool isWarRelay() const { return m_isWarRelay; }
    void isWarRelay(bool flag) { m_isWarRelay = flag; }
    int parentBit() const { return m_parentBit; }
    void parentBit(int bit) { m_parentBit = bit; }

    int tsOffset() const { return m_tsOffset; }
    void tsOffset(int offset) { m_tsOffset = offset; }
    bool needsBootstrap() const { return m_needsBootstrap; }
    void needsBootstrap(bool flag) { m_needsBootstrap = flag; }

    const AstVar* var() const { return m_var; }
    int wordOffset() const { return m_wordOffset; }
    void setVar(const AstVar* varp, int wordOffset) {
        m_var = varp;
        m_wordOffset = wordOffset;
    }

    const std::vector<BtrSimVarSegment>& segments() const { return m_segments; }
    void setSegments(std::vector<BtrSimVarSegment> segs) { m_segments = std::move(segs); }

    // Empty unless this edge's payload was packed - see BtrSimPackedField above. When non-empty
    // it is the authoritative layout: every logical (var, word) this edge carries appears
    // exactly once, with the payload word and bit position holding it.
    const std::vector<BtrSimPackedField>& packedFields() const { return m_packedFields; }
    void setPackedFields(std::vector<BtrSimPackedField> fields) {
        m_packedFields = std::move(fields);
    }
    // Number of payload words this edge's packed layout needs (0 when not packed).
    int packedWordCount() const {
        int words = 0;
        for (const BtrSimPackedField& f : m_packedFields) words = std::max(words, f.payloadWord + 1);
        return words;
    }

    string dotColor() const override { return m_isCrossCycle ? "blue" : "black"; }
    string dotStyle() const override { return m_isCrossCycle ? "dashed" : ""; }
    string dotLabel() const override;
};

//=============================================================================
// BtrSimTaskVertex - one node of the whole-design ButterSim task graph.
//
// In the graph built by BtrSimTaskGraph::build(), each vertex represents
// exactly one leaf AST statement (one AstNodeAssign, AstDisplay, DPI call,
// etc; a whole AstIf is kept as a single opaque vertex rather than being
// decomposed into per-branch dataflow - see V3BtrSimGraph.cpp), so origs()
// holds exactly one statement. V3BtrSimDCoarsen (Phase 3) merges vertices into
// fewer, larger tasks via absorb(), at which point origs() holds every
// original statement the merged task now represents, in a valid dependency
// order (absorb()'s caller is responsible for ordering - see V3BtrSimDCoarsen.cpp).

class BtrSimTaskVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(BtrSimTaskVertex, V3GraphVertex)

    std::vector<AstNode*> m_origs;  // The original statement(s) this vertex represents,
                                     // in dependency (execution) order. Empty for a
                                     // synthetic vertex (DTT/fan-gather/fan-distribute -
                                     // see V3BtrSimDAllocateArgs.cpp, Phase 4), which has no
                                     // corresponding original AST statement at all.
    string m_syntheticLabel;  // Debug name for a synthetic vertex; empty otherwise.
    const AstVar* m_barrierVarp = nullptr;  // Set only for an isArrayBarrier() vertex: the
                                            // dynamic-array variable it represents - lets
                                            // V3BtrSimPartition.cpp size a barrier's cluster
                                            // (arrayWordCount()) and V3BtrSimDAllocateArgs.cpp/
                                            // V3BtrSimDEmitTask.cpp resolve its tile-memory
                                            // reservation, without name-string-parsing.
    int m_arrayTileMemBase = -1;  // Set only for an isArrayBarrier() vertex, by
                                  // V3BtrSimDAllocateArgs.cpp's allocate() (Phase 4): the
                                  // first word offset, within barrierVarp()'s home tile's
                                  // own tile-memory array, that this array's full extent
                                  // occupies (arrayWordCount(barrierVarp()) contiguous
                                  // words starting here). -1 until Phase 4 runs. A real
                                  // task accessing this array (V3BtrSimDEmitTask.cpp, Phase
                                  // 6) finds the *vertex* holding this via dynArrayVarp()
                                  // below plus a small lookup map built once from the
                                  // final graph - not by walking its own edges to/from
                                  // this barrier (a real, confirmed bug: once a barrier
                                  // has >8 real writers/readers, Phase 4's fan-in/fan-out
                                  // tree redirects a real task's edge onto a synthetic
                                  // gather/distribute node instead, so the barrier is no
                                  // longer a direct neighbor by the time Phase 6 runs).
    const AstVar* m_dynArrayVarp = nullptr;  // Set on a *real* (non-barrier) vertex that
                                             // reads or writes some dynamic-array
                                             // variable, to that variable - by
                                             // V3BtrSimGraph.cpp's resolveStmtDependencies(),
                                             // at the same point it wires this vertex's
                                             // edge to/from that variable's barrier
                                             // (before Phase 4 can possibly redirect that
                                             // edge elsewhere - see arrayTileMemBase()'s
                                             // own comment above for why topology alone
                                             // can't answer "which barrier does this
                                             // vertex belong to" reliably at Phase 6.
                                             // nullptr for every vertex that never
                                             // touches a dynamic array (the overwhelming
                                             // majority of every design).
    AstNode* m_writeGuardp = nullptr;
    std::vector<AstNode*> m_origGuards;  // Per-statement write guards parallel to m_origs
    uint32_t m_instrCost = 0;  // Estimated instruction count (via V3InstrCount)
    int m_tileId = -1;  // Tile assignment; -1 until V3BtrSimPartition runs (Phase 2)
    uint32_t m_depth = 0;  // Hop-count depth (Algorithm 3/6's "Depth"); see
                           // BtrSimTaskGraph::computeHopDepths(). Distinct from the
                           // cost-weighted rank()/rankAdder() below.
    bool m_isRegCommit = false;  // True if this task commits a register (AssignDly or the
                                  // later plain Assign that follows one - see V3BtrSimGraph.cpp)
    bool m_isIoTask = false;  // Touches $display/$finish/DPI/etc; pinned to TILE_MAIN (Phase 2)
    bool m_needsMainTile = false;  // Touches a non-synthesizable dtype/operation (real/
                                    // string/event/dynamic-container/class, $random,
                                    // $time, timing control, etc.); pinned to TILE_MAIN
                                    // (Phase 2) alongside isIoTask(), but tracked
                                    // separately since it means something different -
                                    // see V3BtrSimGraph.cpp's needsMainTileNode() and
                                    // V3BtrSimPartition.cpp's pinning loop.
    bool m_isFanGather = false;  // True for a fan-IN gather node specifically (a subset of
                                 // isSynthetic() - never true for a DTT, fan-OUT distribute,
                                 // EXTERN, or SINK vertex). Set by V3BtrSimDAllocateArgs.cpp's
                                 // buildFanInTree(). Needed because a fan-in gather node has
                                 // no stable identity across allocate()'s WAR-overflow
                                 // convergence rounds - see maybeAddWarEdge()'s comment in
                                 // V3BtrSimDAllocateArgs.cpp for why that makes it unsafe to
                                 // ever be a WAR edge's direct target.
    bool m_isFanDistribute = false;  // True for a fan-OUT distribute node specifically -
                                     // the symmetric counterpart to m_isFanGather above (a
                                     // distribute node's own child-count, not parent-count,
                                     // is what's unstable across convergence rounds - see
                                     // maybeAddWarEdge()'s comment).
    // True for an EXTERN - the synthetic source standing in for a primary input the harness
    // drives. Paired with m_isSink for V3BtrSimDCoarsen.cpp's harness-acyclicity constraint, which
    // needs to name both ends of the outside world's own dependency loop.
    bool m_isExtern = false;
    const AstVar* m_externVarp = nullptr;  // Primary input variable this EXTERN vertex represents
    // True for a SINK - the synthetic observation point on a primary output port. Tracked as
    // its own flag rather than inferred from "synthetic with no out-edges" (which happens to be
    // equivalent today) because V3BtrSimDCoarsen.cpp's Constraint 5 turns on it, and a constraint
    // that protects the harness boundary should not rest on a coincidence of edge counts that
    // Phase 4's own synthetic vertices could later break.
    bool m_isSink = false;
    const AstVar* m_sinkVarp = nullptr;  // Primary output variable this SINK vertex observes
    int m_epoch = -1;  // see epoch() below; -1 = no trigger information (single-edge design)
    const AstVar* m_triggerVecp = nullptr;  // which trigger vector m_epoch indexes into
    bool m_isArrayBarrier = false;  // True for a dynamic-array "BARRIER " synthetic vertex
                                    // (V3BtrSimGraph.cpp's barrierVertexFor() - one per
                                    // dynamically-indexed array variable, created in Phase
                                    // 1, unlike every other synthetic kind which is Phase
                                    // 4-only). Every writer of any element feeds it; every
                                    // reader depends on it - see V3BtrSimGraph.cpp's dynamic-
                                    // array handling in resolveStmtDependencies(). Tracked
                                    // as its own flag, distinct from isSynthetic() alone,
                                    // for two reasons: (1) V3BtrSimPartition.cpp's pinning
                                    // loop must NOT sweep a barrier into TILE_MAIN the way
                                    // it correctly does for EXTERN/SINK - a barrier is a
                                    // real, generated relay task that must co-locate with
                                    // its array's own accessors, wherever METIS/memory-tile
                                    // preference puts them; (2) V3BtrSimDCoarsen.cpp must never
                                    // absorb a barrier (in either direction) into an
                                    // ordinary merge - unlike EXTERN/SINK (which have no
                                    // incoming, resp. no outgoing, edges to be absorbed
                                    // along), a barrier has both, and merging one of its
                                    // real neighbors into/out of it would corrupt its
                                    // permanently-empty origs() or collapse its fan-in/fan-
                                    // out structure onto one arbitrary neighbor's identity.
    static uint32_t s_nextId;  // Next stable creation-order id to hand out (see id() below)
    const uint32_t m_id = s_nextId++;  // Stable creation-order serial, distinct from any
                                       // V3Graph algorithm-scratch field (rank()/color()/
                                       // etc, which get reset per-pass). Every real (and
                                       // EXTERN/SINK) vertex is created in Phase 1
                                       // (V3BtrSimGraph.cpp) before any DTT/fan-gather/fan-
                                       // distribute vertex is created in Phase 4
                                       // (V3BtrSimDAllocateArgs.cpp), so a real vertex's id is
                                       // always lower than a Phase-4-synthetic one's -
                                       // exactly what buildFanInTree()/buildFanOutTree()
                                       // need to sort parents/children into a stable,
                                       // round-independent order before chunking them into
                                       // fan-trees (see V3BtrSimDAllocateArgs.cpp's own comment
                                       // on why raw inEdges()/outEdges() iteration order -
                                       // insertion order, per V3Graph's intrusive edge
                                       // lists - drifts across allocate()'s WAR-overflow
                                       // convergence rounds as new synthetic vertices get
                                       // tail-appended). Modeled directly on
                                       // V3OrderMTaskGraph.h's LogicMTask::m_id ("unique...
                                       // ID number for stable comparison") and mirrors
                                       // V3BtrSimDCoarsen.cpp's own tryFindCandidate(), which
                                       // already sorts vertices by a stable field (depth())
                                       // before doing order-sensitive work.

public:
    BtrSimTaskVertex(V3Graph* graphp, AstNode* origp)
        : V3GraphVertex{graphp}
        , m_origs{origp} {}
    // Coalesced-run constructor (Phase 1): a real, AST-backed vertex representing
    // several original statements found together at graph-build time - not via
    // V3BtrSimDCoarsen's later absorbAsProducer(), which only ever merges *already-built*
    // vertices. Used for a V3Expand-generated word-copy-split run (see
    // V3BtrSimGraph.cpp's findWordCopyRun()/makeCoalescedVertex()): V3Expand always
    // deletes the one original wide statement and replaces it with N narrow ones, so
    // by the time this pass walks the AST, "the statement" only exists as this list.
    // 'origs' must be non-empty, in a valid dependency (execution) order.
    BtrSimTaskVertex(V3Graph* graphp, std::vector<AstNode*> origs)
        : V3GraphVertex{graphp}
        , m_origs{std::move(origs)} {}
    // Synthetic vertex constructor (Phase 4): a DTT or fan-in/fan-out auxiliary task with
    // no corresponding original AST statement. 'label' is used only for name()/debugging.
    BtrSimTaskVertex(V3Graph* graphp, string label)
        : V3GraphVertex{graphp}
        , m_syntheticLabel{label} {}

    bool isSynthetic() const { return m_origs.empty(); }
    const std::vector<AstNode*>& origs() const { return m_origs; }
    AstNode* origp() const {
        UASSERT(!isSynthetic(), "origp() called on a synthetic BtrSimTaskVertex");
        return m_origs.front();
    }
    uint32_t instrCost() const { return m_instrCost; }
    void instrCost(uint32_t cost) { m_instrCost = cost; }
    int tileId() const { return m_tileId; }
    void tileId(int id) { m_tileId = id; }
    uint32_t depth() const { return m_depth; }
    void depth(uint32_t d) { m_depth = d; }
    bool isRegCommit() const { return m_isRegCommit; }
    void isRegCommit(bool flag) { m_isRegCommit = flag; }
    bool isIoTask() const { return m_isIoTask; }
    void isIoTask(bool flag) { m_isIoTask = flag; }
    bool needsMainTile() const { return m_needsMainTile; }
    void needsMainTile(bool flag) { m_needsMainTile = flag; }
    bool isFanGather() const { return m_isFanGather; }
    void isFanGather(bool flag) { m_isFanGather = flag; }
    bool isFanDistribute() const { return m_isFanDistribute; }
    void isFanDistribute(bool flag) { m_isFanDistribute = flag; }
    bool isArrayBarrier() const { return m_isArrayBarrier; }
    void isArrayBarrier(bool flag) { m_isArrayBarrier = flag; }
    bool isSink() const { return m_isSink; }
    void isSink(bool flag) { m_isSink = flag; }
    const AstVar* sinkVarp() const { return m_sinkVarp; }
    void sinkVarp(const AstVar* varp) { m_sinkVarp = varp; }
    bool isExtern() const { return m_isExtern; }
    void isExtern(bool flag) { m_isExtern = flag; }
    const AstVar* externVarp() const { return m_externVarp; }
    void externVarp(const AstVar* varp) { m_externVarp = varp; }
    // Which EPOCH of the clock period this vertex's statements belong to, and which trigger
    // vector that index is relative to. A design with one clock edge has a single epoch and
    // these never matter; one with both edges has two, and Verilator states which is which
    // right in the generated code - 'if ((1ULL & __VnbaTriggered[0U])) {...}' is epoch 0
    // (posedge), '2ULL' is epoch 1 (negedge), '3ULL' is a region that runs in BOTH. See
    // V3BtrSimGraph.cpp's curTriggerMask handling for the extraction, and the m_pendingRegReads
    // resolution for the one thing the index decides: a register commit that reads a register
    // committed in a LATER epoch of the same period sees it a HALF cycle later, not a full one,
    // so that read must bind same-cycle. tests/negedge/negedge.v is the isolated regression -
    // measured before the fix, its 'pos_of_neg' (a posedge flop reading a negedge flop) was
    // exactly one cycle late while all five other outputs were correct.
    //
    // -1 means "no epoch information" (no trigger check enclosed this statement), which is the
    // single-edge case and so every design in this suite bar picosoc. triggerVecp() is compared
    // before two epochs ever are, so an __VactTriggered bit 0 is never weighed against an
    // __VnbaTriggered bit 0 - different vectors, unrelated bit numbering.
    int epoch() const { return m_epoch; }
    void epoch(int e) { m_epoch = e; }
    const AstVar* triggerVecp() const { return m_triggerVecp; }
    void triggerVecp(const AstVar* varp) { m_triggerVecp = varp; }
    const AstVar* barrierVarp() const { return m_barrierVarp; }
    void barrierVarp(const AstVar* varp) { m_barrierVarp = varp; }
    int arrayTileMemBase() const { return m_arrayTileMemBase; }
    void arrayTileMemBase(int base) { m_arrayTileMemBase = base; }
    const AstVar* dynArrayVarp() const { return m_dynArrayVarp; }
    void dynArrayVarp(const AstVar* varp) { m_dynArrayVarp = varp; }
    AstNode* writeGuardp() const { return m_writeGuardp; }
    void writeGuardp(AstNode* nodep) {
        m_writeGuardp = nodep;
        m_origGuards.assign(m_origs.size(), nodep);
    }
    AstNode* origGuardAt(size_t idx) const {
        if (idx < m_origGuards.size()) return m_origGuards[idx];
        return m_writeGuardp;
    }
    uint32_t id() const { return m_id; }

    // Merge 'producerp' into this (consumer) vertex (V3BtrSimDCoarsen, Phase 3):
    // absorbs its origs - inserted *before* this vertex's own, since producerp
    // must execute first - cost, and flags. Does not touch graph edges; that is
    // V3BtrSimDCoarsen's job, since only it knows which edge is being contracted.
    void absorbAsProducer(const BtrSimTaskVertex* producerp) {
        if (m_origGuards.size() < m_origs.size()) {
            m_origGuards.resize(m_origs.size(), m_writeGuardp);
        }
        std::vector<AstNode*> prodGuards;
        prodGuards.reserve(producerp->m_origs.size());
        for (size_t i = 0; i < producerp->m_origs.size(); ++i) {
            prodGuards.push_back(producerp->origGuardAt(i));
        }
        m_origs.insert(m_origs.begin(), producerp->m_origs.begin(), producerp->m_origs.end());
        m_origGuards.insert(m_origGuards.begin(), prodGuards.begin(), prodGuards.end());
        if (!m_dynArrayVarp && producerp->m_dynArrayVarp) {
            m_dynArrayVarp = producerp->m_dynArrayVarp;
        }
        if (!m_writeGuardp && producerp->m_writeGuardp) {
            m_writeGuardp = producerp->m_writeGuardp;
        }
        m_instrCost += producerp->m_instrCost;
        m_isRegCommit = m_isRegCommit || producerp->m_isRegCommit;
        m_isIoTask = m_isIoTask || producerp->m_isIoTask;
        m_needsMainTile = m_needsMainTile || producerp->m_needsMainTile;
    }

    // Cost-weighted critical path: V3Graph::rank() adds rankAdder() (rather than a
    // constant 1) per hop, so after calling rank() with this override active,
    // vertex::rank() is the critical-path *cost* (Sec 2.2 of the ASH paper), not a
    // hop count.
    uint32_t rankAdder() const override { return m_instrCost > 0 ? m_instrCost : 1; }

    string name() const override VL_MT_STABLE;
    string dotColor() const override {
        if (m_isArrayBarrier) return "cyan";
        return isSynthetic()
                   ? "purple"
                   : (m_isIoTask ? "orange"
                                 : (m_needsMainTile ? "gold" : (m_isRegCommit ? "red" : "black")));
    }
};

//=============================================================================
// BtrSimTaskGraph - owns the whole-design ButterSim task graph.

class BtrSimTaskGraph final : public V3Graph {
public:
    BtrSimTaskGraph() = default;
    VL_UNCOPYABLE(BtrSimTaskGraph);
    VL_UNMOVABLE(BtrSimTaskGraph);

    // Total instruction cost of all vertices (Sec 2.2 "Total Work")
    uint64_t totalCost() const;
    // Critical path cost, in the same units as totalCost() (Sec 2.2 "Critical Path
    // Cost"). Only meaningful after computeCriticalPath() has been called.
    uint64_t criticalPathCost() const;
    // Runs V3Graph::rank() (using BtrSimTaskVertex::rankAdder(), i.e. cost-weighted)
    // and returns the resulting critical path cost.
    uint64_t computeCriticalPath();

    // Sets every vertex's BtrSimTaskVertex::depth() to its longest-path distance from
    // any source, with each same-cycle edge contributing a constant 1 hop regardless
    // of cost - a topological sweep, deliberately separate from rank()/rankAdder()
    // above since those are instruction-cost-weighted. Returns the graph's overall
    // cycle depth P (the max over all vertices), bounding V3BtrSimDCoarsen's critical-path
    // tracker and seeding V3BtrSimPrioritize's timestamp schedule. Re-run after any
    // structural graph mutation (V3BtrSimDCoarsen merges, V3BtrSimDAllocateArgs DTT/relays).
    //
    // Deliberately excludes every edge with isCrossCycle()==true from relaxation
    // (and from the topological in-degree count that drives it): Depth measures
    // strictly intra-cycle dataflow hops, whereas cross-cycle edges (register commits
    // and, after V3BtrSimDAllocateArgs, cross-cycle WAR edges) advance to the next
    // cycle's task instance (+P). Concretely, including them would corrupt the
    // result in two ways: (1) a downstream reader of only cross-cycle inputs (e.g. the
    // sole consumer of a register with no same-cycle dependencies) would incorrectly
    // inherit a nonzero depth from its commit, when it can really run at the very
    // start of its own cycle; (2) after Phase 4, a WAR edge runs backwards relative to
    // its own RAW chain (reader -> writer, where writer -> ... -> reader already
    // exists) purely to encode a next-firing hazard - relaxing through it would either
    // corrupt the writer's true dataflow-derived depth or, combined with the existing
    // RAW chain, look like a genuine graph cycle to this function's own cycle check.
    uint32_t computeHopDepths() VL_MT_DISABLED;

    // Build the whole-design task graph for the given netlist (v3Global.rootp() if
    // null). Walks the call graph rooted at AstNetlist::evalp() (the '_eval'
    // function), i.e. exactly the logic that runs once per simulated clock cycle;
    // 'initial'/'final'/static-init/settle logic is out of scope for this pass, as
    // it is not part of the repeating per-cycle task graph ButterSim targets.
    static std::unique_ptr<BtrSimTaskGraph> build(AstNetlist* netlistp = nullptr) VL_MT_DISABLED;
};

//######################################################################
// Parent-bit naming, shared by V3BtrSimDAllocateArgs (which allocates the bits) and by BOTH
// emitters (which print them).
//
// Deliberately shared rather than duplicated per file, unlike this project's smaller
// graph-query helpers: a producer emits the single bit its own edge delivers while every
// producer of the same consumer also emits that consumer's COMPLETE expected mask, and the
// merge unit dispatches only when the two match exactly (see btrsim_runtime.h's own parent-bit
// comment). Two copies of this logic drifting apart would produce a task that never fires, or
// one that fires on a partial argument set, with nothing locally wrong in either file.

// Order in which payload-free parents claim bits: the three bits no ARG register can ever use
// first, then downward into the low bits. Only tasks with more payload-free parents than
// spare high bits reach the tail - rare, but real: tests/regfile and tests/cache each have a
// task with eight payload-free parents, and picorv32 has one with seven.
constexpr int btrsimSyncBitOrder(int ordinal) {
    constexpr int order[8] = {5, 6, 7, 4, 3, 2, 1, 0};
    return order[ordinal];
}
// Inverse: the SYNC_*<n> suffix for a given bit. The suffix is the allocation ordinal, not the
// bit index, so the ordinary case reads SYNC_WAR0/1/2 exactly as the ButterSim descriptor format
// intends.
inline int btrsimSyncOrdinalOfBit(int bit) {
    for (int i = 0; i < 8; ++i) {
        if (btrsimSyncBitOrder(i) == bit) return i;
    }
    return 0;  // unreachable for a bit in 0..7
}

// What ONE edge delivers to its consumer: its ARG bits if it carries a direct-register
// payload, else the single sync bit Phase 4 gave it.
//
// WAR vs RAW follows the direction the edge runs, which is what makes the generated code
// readable: a DTT (or any memory relay) telling its consumer "the data is in memory now" is
// SYNC_WAR, while maybeAddWarEdge()'s own reader->writer edge, telling a DTT "I have finished
// reading, you may overwrite", is SYNC_RAW. isWar() marks exactly the latter.
inline std::string btrsimParentBitsText(const BtrSimTaskEdge* edgep) {
    if (edgep->argSlotCount() > 0) {
        std::string out;
        for (int i = 0; i < edgep->argSlotCount(); ++i) {
            if (i) out += "|";
            out += "ARG" + std::to_string(edgep->argSlot() + i);
        }
        return out;
    }
    if (edgep->parentBit() < 0) return "NONE";
    return (edgep->isWar() ? "SYNC_RAW" : "SYNC_WAR")
           + std::to_string(btrsimSyncOrdinalOfBit(edgep->parentBit()));
}

// The COMPLETE set of parent bits a consumer waits for - identical in every descriptor sent to
// it, since any of them may arrive first and establish the merge entry. "NONE" for a task with
// no inbound edges at all, which then dispatches on its first (bootstrap) descriptor with no
// special case anywhere.
inline std::string btrsimParentsMaskText(const BtrSimTaskVertex* vtxp) {
    std::string out;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        const std::string bits = btrsimParentBitsText(edge.as<BtrSimTaskEdge>());
        if (bits == "NONE") continue;
        if (!out.empty()) out += "|";
        out += bits;
    }
    return out.empty() ? "NONE" : out;
}

// Numeric 8-bit counterparts of btrsimParentBitsText()/btrsimParentsMaskText() above, emitted
// into btrsim_tasks.h (btrsim_task_id::Of<&f>::parents_mask) and packed directly on wire into
// FLIT 0: HDR_ROUTE (parents_mask[35:28], parent_bits[27:20]).
//
// Deliberately derived independently from the edge structure rather than parsed from the
// symbolic text above: the symbolic form is passed as a push_args template argument at every
// call site, the numeric form populates btrsim_task_id::Of<&f>, and btrsim_tasks.h / btrsim_hw.h
// static_assert exact equality between the two across every push_args call site at compile
// time so any mask disagreement fails compilation immediately.
inline uint8_t btrsimParentBitsValue(const BtrSimTaskEdge* edgep) {
    if (edgep->argSlotCount() > 0) {
        uint8_t mask = 0;
        for (int i = 0; i < edgep->argSlotCount(); ++i) {
            mask |= static_cast<uint8_t>(1u << (edgep->argSlot() + i));
        }
        return mask;
    }
    if (edgep->parentBit() < 0) return 0;  // NONE
    return static_cast<uint8_t>(1u << edgep->parentBit());
}

inline uint8_t btrsimParentsMaskValue(const BtrSimTaskVertex* vtxp) {
    uint8_t mask = 0;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        mask |= btrsimParentBitsValue(edge.as<BtrSimTaskEdge>());
    }
    return mask;
}

#endif  // Guard
