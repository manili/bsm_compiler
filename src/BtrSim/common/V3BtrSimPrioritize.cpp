// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: ButterSim timestamp/push_args-offset assignment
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

#include "V3BtrSimPrioritize.h"

#include "V3BtrSimGraph.h"

#include <algorithm>
#include <deque>
#include <iostream>
#include <queue>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS)
// - toggle with '--debugi-V3BtrSimPrioritize N' (space-separated value). Permanent, not
// throwaway - see the matching comment in V3BtrSimDAllocateArgs.cpp for why.
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================

namespace {

// A WAR edge (readerp -> writerp) comes out of V3BtrSimDAllocateArgs with isCrossCycle()
// provisionally true, because its exact cycle span depends on finalized post-allocation
// task depths computed in this pass. Unlike RAW edges (whose cycle span is fixed by RTL
// combinational vs NBA semantics), a WAR edge's span depends on relative intra-cycle
// schedule order between reader and writer (verified across non-uniform DTT pipelines):
//
//
//   - If the writer's task naturally fires *later* in the reader's own cycle
//     (writer.Depth > reader.Depth), the reader can push this WAR edge forward to
//     protect *that same cycle's* writer instance directly - same-cycle, no P.
//     For example, a depth-0 consumer protects a depth-5 DTT writer within the same cycle.
//   - Otherwise (writer.Depth <= reader.Depth - the writer already ran earlier
//     this same cycle, before the reader got a chance to read its output), the
//     *next* cycle's occurrence of the writer is the one being protected -
//     cross-cycle, +P. This is the common case (e.g. consumer -> DTT),
//     since a DTT always executes *before* the task that reads what it wrote.
//
// Ties (equal depth) are treated as cross-cycle (the conservative branch): running
// "at the same relative position" gives no well-defined same-cycle ordering to
// exploit safely.
void finalizeWarCycleClassification(BtrSimTaskGraph& graph) {
    for (V3GraphVertex& vtx : graph.vertices()) {
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
            if (!edgep->isWar()) continue;
            // An INTERIOR hop of a split release chain is already final (same-cycle) - the
            // chain's single clock boundary rides on a different link, and re-deriving this
            // one from depths is precisely how a chain used to end up with two boundaries
            // (Bug B - see m_isWarRelay in V3BtrSimGraph.h and buildFanInTree()'s relay in
            // V3BtrSimDAllocateArgs.cpp). The depth comparison below is only meaningful for a
            // WAR edge that really does deliver the release to the writer.
            if (edgep->isWarRelay()) continue;
            const BtrSimTaskVertex* const readerp = edgep->fromp()->as<BtrSimTaskVertex>();
            const BtrSimTaskVertex* const writerp = edgep->top()->as<BtrSimTaskVertex>();
            const bool sameCycle = writerp->depth() > readerp->depth();
            UINFO(6, "WAR edge reader=" << readerp->name() << " writer=" << writerp->name()
                      << " sameCycle=" << sameCycle);
            edgep->isCrossCycle(!sameCycle);
        }
    }
}

// Algorithm 6 step 2 ("Emit Task Functions" / offset computation): for every edge,
// offset = child.Depth - parent.Depth, or P + child.Depth - parent.Depth if the
// edge is cross-cycle. By the time this runs, every edge's isCrossCycle() is final
// (register-commit edges always were; WAR edges were just finalized above), so
// this one formula applies uniformly - no per-edge-kind branching needed here.
void assignOffsets(BtrSimTaskGraph& graph, uint32_t depthP) {
    for (V3GraphVertex& vtx : graph.vertices()) {
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
            const BtrSimTaskVertex* const parentp = edgep->fromp()->as<BtrSimTaskVertex>();
            const BtrSimTaskVertex* const childp = edgep->top()->as<BtrSimTaskVertex>();
            int offset = static_cast<int>(childp->depth()) - static_cast<int>(parentp->depth());
            if (edgep->isCrossCycle()) offset += static_cast<int>(depthP);
            edgep->tsOffset(offset);
        }
    }
}

// Algorithm 6 step 3 ("Bootstrap main() for Cycle 0"): a cross-cycle edge's source
// would need to have fired at timestamp (child's own cycle-0 timestamp - offset) to
// satisfy the child's very first firing. For any cross-cycle edge that's always
// negative enough to fall before cycle 0 - which, arithmetically, is every
// cross-cycle edge except when the source is itself already a fellow cycle-0-only
// bootstrap (not applicable here: sources are always real tasks) - there is no
// real task at that timestamp, so main() must inject a dummy descriptor instead
// (ASH Paper Sec 4.3.4 "WAR Analysis & Bootstrapping"; same-cycle WAR edges require no
// bootstrap dummy). Applies uniformly to every
// cross-cycle edge, not just WAR ones: a register commit's reader has exactly the
// same "cycle -1 doesn't exist" problem on its own very first firing.
void markBootstrapEdges(BtrSimTaskGraph& graph) {
    for (V3GraphVertex& vtx : graph.vertices()) {
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
            if (!edgep->isCrossCycle()) continue;
            const BtrSimTaskVertex* const childp = edgep->top()->as<BtrSimTaskVertex>();
            const int childFirstTs = static_cast<int>(childp->depth());
            const int requiredSenderTs = childFirstTs - edgep->tsOffset();
            if (requiredSenderTs < 0) edgep->needsBootstrap(true);
        }
    }
}

// The fewest cross-cycle hops on any parent-delivery path from startp to targetp, or -1
// if targetp is unreachable within 'maxHops'. Same-cycle edges are free (weight 0),
// cross-cycle edges cost 1 - so this is a 0-1 BFS (deque: relax same-cycle to the front,
// cross-cycle to the back), which pops vertices in nondecreasing distance order and can
// therefore answer on first popping the target.
//
// Every graph edge - data, sync, WAR - delivers a parent bit at run time, so a path here
// IS an ordering guarantee: the target's firing, that many cycles later, cannot begin
// before the start's firing completed. Timestamps alone guarantee NOTHING (they are tags;
// a tile runs any READY task, later-ts included, while an earlier-ts task still waits on a
// parent), which is why this walk is the only admissible evidence.
//
// Returning the COUNT rather than a bool (the original formulation asked "is there a path
// with exactly N hops") is what makes the audit's report actionable: "no release path at
// all" and "a release path that arrives one cycle too late" are the same violation to the
// invariant but completely different bugs to fix - the first is a missing or discarded WAR
// edge, the second is a WAR edge that a fan-tree rebuild split into a chain carrying more
// than one clock boundary (Bug B). Telling them apart by hand meant reading the final .dot
// and hand-walking the chain.
static int minCrossHopsTo(BtrSimTaskVertex* startp, BtrSimTaskVertex* targetp, int maxHops) {
    std::unordered_map<BtrSimTaskVertex*, int> best{{startp, 0}};
    std::deque<BtrSimTaskVertex*> queue{startp};
    while (!queue.empty()) {
        BtrSimTaskVertex* const vp = queue.front();
        queue.pop_front();
        const int dist = best[vp];
        if (vp == targetp) return dist;
        if (dist >= maxHops) continue;  // Cannot improve on anything already found
        for (V3GraphEdge& edge : vp->outEdges()) {
            BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            BtrSimTaskVertex* const np = ep->top()->as<BtrSimTaskVertex>();
            const int nextDist = dist + (ep->isCrossCycle() ? 1 : 0);
            const auto it = best.find(np);
            if (it != best.end() && it->second <= nextDist) continue;
            best[np] = nextDist;
            if (ep->isCrossCycle()) {
                queue.push_back(np);
            } else {
                queue.push_front(np);
            }
        }
    }
    return -1;
}

// WAR-coverage audit - a permanent postcondition check on Phase 4's maybeAddWarEdge()
// (added for Bug B, 2026-08-18: ~1-in-4 long plain-core runs corrupted a value mid-run
// with zero runtime %Error lines - single-delivery corruption, which only a missing
// WAR can produce silently. A missing RAW cannot: the consumer's parents mask carries
// every inbound edge's bit, so an unsent RAW push deadlocks loudly).
//
// Contract invariant (cross-tile DTT -> consumer RAW paired with consumer -> next-cycle
// DTT WAR, and same-tile shared-L2 scratchpad edges with the identical overwrite hazard):
// for every memory-carrying edge writer W -> reader R, the firing of W that rewrites the
// word R reads must be ordered strictly after R's read. That clobbering firing is exactly
// clobbering firing is exactly ONE cycle after R's read in both allocation shapes
// (same-cycle read: value k read at k, slot rewritten at k+1; parity-double-buffered
// cross-cycle read: value k read at k+1, that parity slot rewritten at k+2) - so the
// required evidence is a parent-edge path R -> W with exactly one cross-cycle hop.
// The one exception is finalizeWarCycleClassification()'s same-cycle case (W's slot
// in R's own cycle lies after R's): there the clobber is the same cycle's W firing,
// and a zero-hop path is the right evidence.
//
// Reported loudly but not fatally, like reportLastWriteWins(): an unprotected edge is
// a race, not a certainty, and the report names exactly what to look at.
//
// What this does NOT cover, so a clean report is not read as more than it is: a
// dynamic array's storage. That traffic never rides an edge payload at all (every edge
// to and from an array BARRIER carries zero bits - the accessing task's body reads and
// writes the array's tile memory directly, see V3BtrSimDAllocateArgs' allocateArrayBarriers()),
// so memWordCount() is 0 on those edges and nothing here looks at them. Their own
// protection comes from the same maybeAddWarEdge() path, anchored to the array's real
// writers and every one of its real readers; the race that machinery exists to stop was
// found by running tests/gatedreg/gatedreg.v repeatedly, not by an audit, and closing that gap
// would need this walk to reason about a whole array's extent instead of one word.
static int auditWarCoverage(BtrSimTaskGraph& graph) {
    int unprotectedCount = 0;
    for (V3GraphVertex& vtx : graph.vertices()) {
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            if (ep->memWordCount() <= 0) continue;  // no tile-memory payload, no clobber
            BtrSimTaskVertex* const writerp = ep->fromp()->as<BtrSimTaskVertex>();
            BtrSimTaskVertex* const readerp = ep->top()->as<BtrSimTaskVertex>();
            if (writerp == readerp) continue;  // self-relay: one task, serial by construction
            // Bodiless endpoints cannot write tile memory (EXTERN) or send a WAR
            // release (SINK); Phase 4 already refuses those allocations, so seeing one
            // here would be its own bug - skip rather than double-report.
            if (writerp->name().rfind("EXTERN", 0) == 0 || readerp->name().rfind("SINK", 0) == 0)
                continue;
            const bool writerLaterSameCycle = writerp->depth() > readerp->depth();
            // Searched a little past the accepted range so an over-long chain can be
            // reported as one (the actionable diagnosis) instead of as "no path".
            const int hops = minCrossHopsTo(readerp, writerp, 4);
            const bool ok = hops == 1 || (hops == 0 && writerLaterSameCycle);
            if (!ok) {
                ++unprotectedCount;
                std::cout << "- ButterSim Prioritize: WAR audit: '" << writerp->name() << "' -> '"
                          << readerp->name() << "' (" << ep->memWordCount()
                          << " words at tile " << ep->memTileId() << " offset "
                          << ep->memOffset() << ", " << (ep->isCrossCycle() ? "cross" : "same")
                          << "-cycle) is unprotected: ";
                if (hops < 0) {
                    std::cout << "no reader->writer release path at all";
                } else if (hops == 0) {
                    std::cout << "the release path is entirely same-cycle, but this writer does "
                                 "not fire later in the reader's own cycle (writer depth "
                              << writerp->depth() << " <= reader depth " << readerp->depth()
                              << ") - it orders nothing";
                } else {
                    std::cout << "the shortest release path crosses " << hops
                              << " cycle boundaries, not 1 - it holds back the writer's firing "
                                 << hops << " cycles after this read instead of the next one";
                }
                std::cout << " - the writer's next firing can rewrite the word(s) before this "
                             "reader has read them\n";
            }
        }
    }
    if (unprotectedCount) {
        std::cout << "- ButterSim Prioritize: WAR audit: " << unprotectedCount
                  << " memory edge(s) lack clobber protection (see lines above)\n";
    }
    return unprotectedCount;
}

bool needsMergeSlot(const BtrSimTaskVertex* vtxp) {
    if (vtxp->isExtern()) return false;
    std::set<std::pair<const BtrSimTaskVertex*, bool>> distinctDescs;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
        distinctDescs.emplace(ep->fromp()->as<BtrSimTaskVertex>(), ep->isCrossCycle());
    }
    return distinctDescs.size() >= 2;
}

uint32_t declusterMergeSlots(BtrSimTaskGraph& graph, uint32_t minDepthP, uint32_t maxMergePerSlot) {
    std::unordered_map<int, std::unordered_map<uint32_t, uint32_t>> baseOcc;
    uint32_t beforePeak = 0;
    for (V3GraphVertex& vtx : graph.vertices()) {
        const BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (!needsMergeSlot(dvtxp)) continue;
        beforePeak = std::max(beforePeak, ++baseOcc[dvtxp->tileId()][dvtxp->depth()]);
    }
    if (beforePeak <= maxMergePerSlot) return minDepthP;

    // 1. Kahn topological order over finalized same-cycle edges (!isCrossCycle()).
    std::vector<BtrSimTaskVertex*> topo;
    std::unordered_map<BtrSimTaskVertex*, uint32_t> sameInDeg;
    std::unordered_map<BtrSimTaskVertex*, uint32_t> sameOutDeg;
    size_t totalVertices = 0;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        ++totalVertices;
        uint32_t inC = 0, outC = 0;
        for (V3GraphEdge& edge : vtx.inEdges()) {
            if (!edge.as<BtrSimTaskEdge>()->isCrossCycle()) ++inC;
        }
        for (V3GraphEdge& edge : vtx.outEdges()) {
            if (!edge.as<BtrSimTaskEdge>()->isCrossCycle()) ++outC;
        }
        sameInDeg[dvtxp] = inC;
        sameOutDeg[dvtxp] = outC;
        dvtxp->user(inC);
        if (inC == 0) topo.push_back(dvtxp);
    }
    for (size_t qi = 0; qi < topo.size(); ++qi) {
        for (V3GraphEdge& edge : topo[qi]->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            BtrSimTaskVertex* const top = edge.top()->as<BtrSimTaskVertex>();
            const uint32_t rem = top->user() - 1;
            top->user(rem);
            if (rem == 0) topo.push_back(top);
        }
    }
    UASSERT(topo.size() == totalVertices,
            "ButterSim Prioritize: finalized same-cycle graph has a cycle");

    // 2. Reverse topological ALAP bounds and canonical slack within bounded budgetP.
    //    When --btrsim-pow2-depth-p is enabled, target the tightest power-of-2 horizon so
    //    water-filling spreads evenly across all 2^k slots (e.g., exact P=32) instead of
    //    spilling to 33..42 and rounding up to 64.
    uint32_t budgetP = std::max<uint32_t>(minDepthP, 20U) + 16U;
    if (v3Global.opt.btrsimPow2DepthP()) {
        uint32_t maxTileMerge = 0;
        for (const auto& kv : baseOcc) {
            uint32_t sumM = 0;
            for (const auto& s : kv.second) sumM += s.second;
            maxTileMerge = std::max(maxTileMerge, sumM);
        }
        // W4-4a: Ensure water-filling gets real slack inside the target power-of-2 horizon
        // (never cramping minDepthP=31 into budgetP=32 with slack=1 only to round 33->64 later
        // and leave 31 slots empty). Size against maxMergePerSlot + minimum 8 slots of slack.
        const uint32_t capRef = std::max<uint32_t>(maxMergePerSlot, 1U);
        const uint32_t minSlotsForCap = (maxTileMerge + capRef - 1U) / capRef;
        const uint32_t target = std::min<uint32_t>(
            std::max<uint32_t>(minDepthP + 8U, minSlotsForCap + 2U),
            minDepthP + 33U);
        uint32_t p2 = 1U;
        while (p2 < target) p2 <<= 1U;
        budgetP = std::max<uint32_t>(p2, 8U);
    }
    std::unordered_map<BtrSimTaskVertex*, uint32_t> alap;
    for (BtrSimTaskVertex* const vp : topo) alap[vp] = budgetP - 1;
    for (auto it = topo.rbegin(); it != topo.rend(); ++it) {
        BtrSimTaskVertex* const vp = *it;
        uint32_t lim = budgetP - 1;
        for (V3GraphEdge& edge : vp->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            const uint32_t childAlap = alap[edge.top()->as<BtrSimTaskVertex>()];
            lim = std::min(lim, childAlap > 0 ? (childAlap - 1) : 0);
        }
        alap[vp] = lim;
    }
    std::unordered_map<BtrSimTaskVertex*, uint32_t> slack;
    for (BtrSimTaskVertex* const vp : topo) {
        slack[vp] = (alap[vp] >= vp->depth()) ? (alap[vp] - vp->depth()) : 0;
    }

    // 3. Deterministic two-tier non-leaf-before-leaf water-filling list scheduler (W5-1a):
    //    Compute per-tile flat target tileCap = max(1, ceil(tileMerge / budgetP)). Schedule
    //    non-leaves before zero-child leaves: non-leaves order by (slack asc, earliest asc,
    //    alap asc, outDeg desc) to claim early slots, while leaves order by earliest desc.
    //    Two-tier water-filling (occ < min(tileCap, maxMerge) -> occ < max(tileCap, maxMerge)
    //    -> min-fill fallback) spreads Merge CAM occupancy evenly without piling subtrees onto
    //    tail slots d = budgetP-4..budgetP-1.
    std::unordered_map<int, uint32_t> tileCap;
    for (const auto& kv : baseOcc) {
        uint32_t sumM = 0;
        for (const auto& s : kv.second) sumM += s.second;
        const uint32_t flat = (sumM + budgetP - 1U) / budgetP;
        tileCap[kv.first] = std::max<uint32_t>(1U, flat);
    }
    struct ReadyItem {
        bool isLeaf;
        uint32_t slackVal;
        uint32_t earliest;
        uint32_t alapVal;
        uint32_t outDeg;
        uint32_t id;
        BtrSimTaskVertex* vtxp;
        bool operator>(const ReadyItem& o) const {
            // W5-1a Theorem: Zero-child leaves (sameOutDeg == 0) have no same-cycle dependents;
            // scheduling ALL non-leaves before leaves is 100% topologically valid and guarantees
            // leaves never steal early slots from multi-child hubs/chains. Among leaves, schedule
            // tightest-window (highest earliest) first so constrained leaves claim [lo, hi] before
            // unconstrained [0, hi] leaves fill early slots (lo -> hi) for minimal AQ lifetime.
            if (isLeaf != o.isLeaf) return isLeaf && !o.isLeaf;
            if (isLeaf) {
                if (earliest != o.earliest) return earliest < o.earliest;
                return id > o.id;
            }
            if (slackVal != o.slackVal) return slackVal > o.slackVal;
            if (earliest != o.earliest) return earliest > o.earliest;
            if (alapVal != o.alapVal) return alapVal > o.alapVal;
            if (outDeg != o.outDeg) return outDeg < o.outDeg;
            return id > o.id;
        }
    };
    std::priority_queue<ReadyItem, std::vector<ReadyItem>, std::greater<ReadyItem>> pq;
    std::unordered_map<BtrSimTaskVertex*, uint32_t> earliest;
    for (BtrSimTaskVertex* const vp : topo) {
        earliest[vp] = 0;
        vp->user(sameInDeg[vp]);
        if (sameInDeg[vp] == 0) {
            pq.push(ReadyItem{sameOutDeg[vp] == 0U, slack[vp], 0, alap[vp], sameOutDeg[vp],
                              vp->id(), vp});
        }
    }

    std::unordered_map<int, std::vector<uint32_t>> mergeOcc;
    uint32_t maxSlot = 0, afterPeak = 0;
    while (!pq.empty()) {
        const ReadyItem cur = pq.top();
        pq.pop();
        BtrSimTaskVertex* const vp = cur.vtxp;
        const uint32_t lo = earliest[vp];
        const uint32_t hi = std::max(lo, alap[vp]);
        uint32_t slot = lo;
        if (needsMergeSlot(vp)) {
            std::vector<uint32_t>& occ = mergeOcc[vp->tileId()];
            if (occ.size() <= hi) occ.resize(hi + 1, 0);
            const auto capIt = tileCap.find(vp->tileId());
            const uint32_t tCap = (capIt != tileCap.end()) ? capIt->second : maxMergePerSlot;
            // W5-1a: Two-tier earliest-slot-under-cap water-filling (lo -> hi):
            //   1. Earliest slot in [lo, hi] with occ[c] < tCap (= ceil(tileMerge / budgetP),
            //      capped at maxMergePerSlot): keeps occupancy flat AND keeps ancestors/reg-commits
            //      as early as possible (minimal AQ lifetime, maximal inter-cycle overlap, zero tail pile-up).
            //   2. Else earliest slot in [lo, hi] with occ[c] < maxMergePerSlot.
            //   3. Fallback: least-loaded slot in [lo, hi] (earliest tie-break).
            bool found = false;
            for (uint32_t c = lo; c <= hi; ++c) {
                if (occ[c] < tCap) {
                    slot = c;
                    found = true;
                    break;
                }
            }
            if (!found && tCap < maxMergePerSlot) {
                for (uint32_t c = lo; c <= hi; ++c) {
                    if (occ[c] < maxMergePerSlot) {
                        slot = c;
                        found = true;
                        break;
                    }
                }
            }
            if (!found) {
                uint32_t bestOcc = occ[lo];
                slot = lo;
                for (uint32_t c = lo + 1; c <= hi; ++c) {
                    if (occ[c] < bestOcc) {
                        bestOcc = occ[c];
                        slot = c;
                    }
                }
            }
            afterPeak = std::max(afterPeak, ++occ[slot]);
        }
        vp->depth(slot);
        maxSlot = std::max(maxSlot, slot);
        for (V3GraphEdge& edge : vp->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            BtrSimTaskVertex* const wp = edge.top()->as<BtrSimTaskVertex>();
            earliest[wp] = std::max(earliest[wp], slot + 1);
            const uint32_t rem = wp->user() - 1;
            wp->user(rem);
            if (rem == 0) {
                const uint32_t dynSlack
                    = (alap[wp] >= earliest[wp]) ? (alap[wp] - earliest[wp]) : 0U;
                pq.push(ReadyItem{sameOutDeg[wp] == 0U, dynSlack, earliest[wp], alap[wp],
                                  sameOutDeg[wp], wp->id(), wp});
            }
        }
    }
    const uint32_t newDepthP = maxSlot + 1;
    UASSERT(newDepthP < (1U << 20), "ButterSim Prioritize: de-clustered cycle depth P overflow");
    std::cout << "- ButterSim Prioritize: merge-aware de-clustering (cap=" << maxMergePerSlot
              << "): P " << minDepthP << " -> " << newDepthP
              << ", peak merge-tasks/(tile,slot) " << beforePeak << " -> " << afterPeak
              << std::endl;
    return newDepthP;
}

}  // namespace

uint32_t V3BtrSimPrioritize::prioritize(BtrSimTaskGraph& graph) {
    const uint32_t minDepthP = graph.computeHopDepths() + 1;
    UINFO(4, "V3BtrSimPrioritize::prioritize() minDepthP=" << minDepthP);
    finalizeWarCycleClassification(graph);
    const uint32_t maxMergePerSlot = static_cast<uint32_t>(v3Global.opt.btrsimMaxMergePerSlot());
    const uint32_t rawDepthP
        = (maxMergePerSlot > 0) ? declusterMergeSlots(graph, minDepthP, maxMergePerSlot) : minDepthP;
    uint32_t depthP = rawDepthP;
    if (v3Global.opt.btrsimPow2DepthP() && depthP > 1U) {
        uint32_t p2 = 1U;
        while (p2 < depthP) p2 <<= 1U;
        depthP = p2;
    }
    assignOffsets(graph, depthP);
    markBootstrapEdges(graph);
    auditWarCoverage(graph);
    return depthP;
}
