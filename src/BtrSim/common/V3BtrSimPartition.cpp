// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: METIS-based ButterSim tile partitioning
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

#include "V3BtrSimPartition.h"

#include "V3BtrSimGraph.h"
#include "V3BtrSimTiles.h"

#include <algorithm>
#include <iostream>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef HAVE_METIS
#include <metis.h>
#endif

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS)
// - toggle with '--debugi-V3BtrSimPartition N' (space-separated value). Permanent, not
// throwaway - see the matching comment in V3BtrSimDAllocateArgs.cpp for why.
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================

namespace {

// Tile-numbering convention: see V3BtrSimTiles.h for the virtual tile layout
// (TILE_MAIN=0; virtual TILE_MEMORYs 1..btrsimMemoryTiles(), empty when 0;
// virtual TILE_WORKERs immediately after). Nothing before this pass sets
// tileId(), so -1 unambiguously means "undecided" throughout.

// Union-find over vertices that must end up on the same tile (dynamic-array
// MustColocate clusters centered on each array's barrier vertex). Path-compressing
// only; union-by-rank isn't needed at uncoarsened statement granularity.
class MustColocate final {
    std::unordered_map<BtrSimTaskVertex*, BtrSimTaskVertex*> m_parentOf;

public:
    BtrSimTaskVertex* find(BtrSimTaskVertex* vp) {
        const auto it = m_parentOf.find(vp);
        if (it == m_parentOf.end()) return vp;  // Own root; never unioned with anything
        return it->second = find(it->second);
    }
    void unite(BtrSimTaskVertex* ap, BtrSimTaskVertex* bp) {
        BtrSimTaskVertex* const rootAp = find(ap);
        BtrSimTaskVertex* const rootBp = find(bp);
        if (rootAp != rootBp) m_parentOf[rootBp] = rootAp;
    }
};

// 128-bit 2-flit descriptor header + 64 bits per 64-bit payload word. Because
// V3BtrSimDAllocateArgs runs after partitioning and coarsening, rounding the edge's
// bit width up to 64-bit words models its direct register payload footprint.
uint32_t edgeMetisCostFromBits(uint32_t totalBits) {
    const uint32_t words = (totalBits + 63U) / 64U;
    const uint32_t baseCost = 128U + 64U * words;
    // Cutting a >5-word (>320b) edge across tiles crosses the 5-register hardware payload
    // cliff and spawns a btrsim_dtt task + WAR back-edge + extra NoC packets, whereas keeping
    // it same-tile uses local L2 spill with zero DTTs.
    return (words > 5U) ? (baseCost * 4U) : baseCost;
}

// Total 64-bit-btrsim-word footprint of one variable's *full* extent (every element of
// an unpacked array, not just the words a single access happens to touch) - the
// relevant size both for judging whether a dynamically-indexed array is "big enough" to
// justify memory-tile placement (--btrsim-mem-tile-threshold-words) and - critically, once
// this same function is also used for the real tile-memory reservation
// (V3BtrSimDAllocateArgs.cpp's allocateArrayBarriers()) - for how many words must actually
// be reserved so every element has a real, in-bounds home. Real bug found and fixed
// (confirmed via an actual out-of-bounds tile-memory write on a 4-element, 32-bit-wide
// test array, not guessed): a first version of this function computed
// widthTotalBytes()/8 (elementsConst() * per-element *bytes*, tightly packed - 4
// elements * 4 bytes = 16 bytes = 2 words) - but V3BtrSimDEmitTask.cpp's own unpacked-array
// addressing scheme (wordsPerElement(), readLocalWord()/writeLocalWord()) gives *every*
// unpacked array element at least one full 64-bit btrsim-word regardless of sub-64-bit width
// (whereas only scalar dataflow edges sub-64-bit pack via BtrSimPackedField) - i.e. that same
// 4-element array actually needs 4 words, not 2. The two conventions disagreeing meant elements past the (too-small)
// reserved region silently landed outside this array's own tile-memory allocation
// entirely - not merely imprecise, actively corrupting whatever an *unrelated* edge or
// array happened to have reserved right after it. Fixed to use arrayUnpackedElements()
// (the array's total element count) times the per-element word count (wordsForBits() of
// the per-element width - AstNodeArrayDType's own width() is inherited from its element
// sub-type, so this is already the per-element bit width, not the whole array's),
// matching V3BtrSimDEmitTask.cpp's own wordsPerElement() exactly rather than an
// independently-derived formula that happened to disagree with it.
uint32_t arrayWordCount(const AstVar* varp) {
    AstNodeDType* const dtypep = varp->dtypep();
    if (!dtypep) return 1;
    const uint32_t elements = dtypep->arrayUnpackedElements();
    const uint32_t perElemWords = (dtypep->width() + 63) / 64;
    return elements * perElemWords;
}

}  // namespace

void V3BtrSimPartition::partition(BtrSimTaskGraph& graph) {
#ifndef HAVE_METIS
    v3fatal("--btrsim requires Verilator to be built with METIS support "
            "(configure --enable-metis, or -DVL_ENABLE_METIS=ON with CMake)");
#else
    UINFO(4, "V3BtrSimPartition::partition() starting, btrsimWorkerTiles="
                  << v3Global.opt.btrsimWorkerTiles()
                  << " btrsimMemoryTiles=" << v3Global.opt.btrsimMemoryTiles());
    // 1. I/O Task Identification & Pinning (Algorithm 2 step 1). isIoTask()
    // was already computed by V3BtrSimGraph (Phase 1) from the same node-type
    // check Algorithm 2 itself specifies (AstDisplay/AstFOpen/.../DPI).
    //
    // needsMainTile() (also Phase 1) is pinned here too, for the same reason but a
    // different underlying cause: a non-synthesizable dtype/operation (real/string/
    // event/dynamic-container/class, $random, $time, timing control) has no
    // fixed-size integer hardware representation a TILE_WORKER/TILE_MEMORY's plain
    // RV64IM datapath could execute at all - TILE_MAIN's own more sophisticated
    // core is where this necessarily has to run. Kept as a separate flag/pinning
    // clause from isIoTask() rather than folded together, since the two mean
    // different things to a reader of a --dumpi-graph dump or this pass's own
    // stat line (see V3EmitBtrSim.cpp's numNeedsMainTasks) - see V3BtrSimGraph.h's
    // own comment on needsMainTile() for the full reasoning.
    //
    // EXTERN/SINK placeholder vertices (V3BtrSimGraph.cpp, Phase 1 - bare primary
    // inputs/dangling outputs with no real AST-backed body) are pinned here too, for
    // two reasons: they have no origp() for anything downstream to generate a real
    // body from (so they must be excluded from ordinary tile-cost accounting the same
    // way pinned vertices already are), and - more importantly - pinning them to
    // TILE_MAIN guarantees any edge touching one is always treated as cross-tile by
    // V3BtrSimDAllocateArgs (Phase 4), never as a same-tile memory spill: a same-tile
    // spill expects the *producer's own task body* to write the overflow into tile
    // memory, which is exactly what an EXTERN/SINK placeholder can never do
    // (V3BtrSimDEmitTask, Phase 6, generates no body for one at all - see V3EmitBtrSim.cpp's
    // synthetic-vertex categorization). Real compute vertices are never assigned
    // TILE_MAIN themselves (see btrsimTileFirstWorker() in V3BtrSimTiles.h), so this cannot
    // accidentally place an EXTERN/SINK on the same tile as a real producer/consumer,
    // with one narrow exception: a design where a bare primary input feeds directly
    // into an I/O task (also pinned to TILE_MAIN) - not exercised by any current
    // target design, so not specifically handled.
    //
    // A dynamic-array BARRIER vertex (also Phase 1, isArrayBarrier()) is deliberately
    // EXCLUDED from this isSynthetic()-triggered MAIN sweep, unlike every other
    // synthetic kind: it is a real, generated relay task (Phase 6 gives it a small but
    // real body) that must co-locate with its array's own accessors, wherever step 2
    // below and METIS/memory-tile-preference decide to put them - forcing it onto
    // TILE_MAIN would defeat that co-location guarantee entirely.
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (dvtxp->isIoTask() || dvtxp->needsMainTile()
            || (dvtxp->isSynthetic() && !dvtxp->isArrayBarrier())) {
            dvtxp->tileId(btrsimTileMain());
        }
    }

    // 2. Memory Co-localization (Algorithm 2 step 2): union each dynamic-array
    // variable's BARRIER vertex (V3BtrSimGraph.cpp's barrierVertexFor(), Phase 1) with
    // *every* one of its immediate neighbors into one MustColocate mega-node, so the
    // whole array - its barrier, and every task that reads or writes any element of
    // it, static or dynamic index alike - ends up on one tile, never split across
    // tiles. Phase 1 already routes every access to a dynamic-array variable through
    // that one barrier uniformly (see V3BtrSimGraph.h's isArrayBarrier() comment), so
    // "every neighbor of the barrier" is already exactly the accessor set that needs
    // co-locating - no AST re-scanning needed here at all (an earlier version of this
    // step re-scanned each vertex's own origs() for a dynamically-indexed AstArraySel,
    // which only ever found the *dynamic* accessors - never the ordinary, statically-
    // indexed ones, e.g. the 128 constant-indexed tests/regfile/regfile.v
    // writes - an incompleteness the barrier mechanism fixes structurally rather than
    // by re-deriving the same AST pattern more thoroughly).
    MustColocate colocate;
    // Every barrier's own array variable, grouped by its eventual colocate.find() root
    // - step 2b below needs this to size a cluster (arrayWordCount() per variable); a
    // root with no entry here has no dynamic array in it at all and is left entirely
    // to ordinary METIS placement.
    std::unordered_map<BtrSimTaskVertex*, std::unordered_set<const AstVar*>> varsOfCluster;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const barrierp = vtx.as<BtrSimTaskVertex>();
        if (!barrierp->isArrayBarrier()) continue;
        for (V3GraphEdge& edge : barrierp->inEdges()) {
            colocate.unite(barrierp, edge.fromp()->as<BtrSimTaskVertex>());
        }
        for (V3GraphEdge& edge : barrierp->outEdges()) {
            colocate.unite(barrierp, edge.top()->as<BtrSimTaskVertex>());
        }
    }
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const barrierp = vtx.as<BtrSimTaskVertex>();
        if (!barrierp->isArrayBarrier()) continue;
        varsOfCluster[colocate.find(barrierp)].insert(barrierp->barrierVarp());
    }

    // 2b. Memory-tile preference: for each cluster from step 2, sum the *full*
    // footprint (arrayWordCount(), every element - not just the words a single access
    // touches) of every distinct dynamically-indexed array its members touch. If that
    // sum meets '--btrsim-mem-tile-threshold-words', pin the whole cluster directly to
    // whichever configured memory tile currently holds the least accumulated
    // instrCost() (simple greedy load-balancing across memory tiles so multiple large
    // arrays do not pile onto a single memory tile). Runs strictly before the METIS-index-assignment loop below, so a
    // pinned cluster is automatically excluded from the METIS graph via the same
    // 'tileId() >= 0' skip every other pinning clause already relies on.
    //
    // Active only when --btrsim-memory-tiles > 0. Under OPT-D0 (--btrsim-memory-tiles == 0),
    // no dedicated virtual TILE_MEMORYs exist and all dynamic-array MustColocate clusters
    // proceed into METIS + post-METIS array-word balancing across TILE_WORKERs below.
    if (!varsOfCluster.empty() && v3Global.opt.btrsimMemoryTiles() > 0) {
        // Every not-yet-pinned vertex whose cluster root has a dynamic array in it -
        // the barrier itself plus *every* accessor, static or dynamic alike (unlike
        // the pre-barrier version of this step, which only ever found dynVarsOfVertex's
        // own narrower, dynamic-only membership - see step 2's own comment).
        std::unordered_map<BtrSimTaskVertex*, std::vector<BtrSimTaskVertex*>> membersOfCluster;
        for (V3GraphVertex& vtx : graph.vertices()) {
            BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
            if (dvtxp->tileId() >= 0) continue;  // Pinned above; exempt
            BtrSimTaskVertex* const rootp = colocate.find(dvtxp);
            if (varsOfCluster.count(rootp)) membersOfCluster[rootp].push_back(dvtxp);
        }

        // Stable order for reproducible greedy assignment - id() (creation order,
        // V3BtrSimGraph.h), not unordered_map/pointer iteration order.
        std::vector<BtrSimTaskVertex*> clusterRoots;
        for (const auto& pair : varsOfCluster) clusterRoots.push_back(pair.first);
        std::sort(clusterRoots.begin(), clusterRoots.end(),
                  [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                      return ap->id() < bp->id();
                  });

        std::vector<uint64_t> memTileCost(v3Global.opt.btrsimMemoryTiles(), 0);
        for (BtrSimTaskVertex* const rootp : clusterRoots) {
            uint32_t totalWords = 0;
            for (const AstVar* const varp : varsOfCluster[rootp]) totalWords += arrayWordCount(varp);
            if (totalWords < static_cast<uint32_t>(v3Global.opt.btrsimMemTileThresholdWords())) {
                continue;  // Below threshold - leave for ordinary METIS placement, below
            }

            int bestTile = 0;
            for (int i = 1; i < static_cast<int>(memTileCost.size()); ++i) {
                if (memTileCost[i] < memTileCost[bestTile]) bestTile = i;
            }
            const int tileId = btrsimTileFirstMemory() + bestTile;
            UINFO(5, "  memory-tile preference: cluster rooted at vertex "
                         << rootp->id() << " (" << totalWords << " words) -> tile " << tileId);
            for (BtrSimTaskVertex* const memberp : membersOfCluster[rootp]) {
                memberp->tileId(tileId);
                memTileCost[bestTile] += memberp->instrCost();
            }
        }
    }

    // Assign a dense METIS vertex index to every distinct, non-pinned
    // colocation-group representative, in stable graph-iteration order (for
    // reproducibility, matching METIS_OPTION_SEED=42 below).
    std::unordered_map<BtrSimTaskVertex*, int> metisIdxOf;  // Keyed by colocate.find() root
    std::vector<BtrSimTaskVertex*> repOf;  // METIS index -> representative vertex
    std::vector<std::vector<BtrSimTaskVertex*>> membersOf;  // METIS index -> all members
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (dvtxp->tileId() >= 0) continue;  // Pinned; not part of the METIS graph at all
        BtrSimTaskVertex* const rootp = colocate.find(dvtxp);
        auto it = metisIdxOf.find(rootp);
        if (it == metisIdxOf.end()) {
            it = metisIdxOf.emplace(rootp, static_cast<int>(repOf.size())).first;
            repOf.push_back(rootp);
            membersOf.emplace_back();
        }
        membersOf[it->second].push_back(dvtxp);
    }

    const int nvtxs = static_cast<int>(repOf.size());
    if (nvtxs == 0) return;  // Nothing left to partition (e.g. an all-I/O design)

    // 3. Calculate Edge Costs & build METIS's CSR adjacency in one pass.
    // Parallel edges between the same pair of METIS nodes - from a single
    // leaf statement reading one variable more than once, or from more than
    // one member of a mega-node touching the same external neighbor - are
    // merged by summing their cost, since CSR has no notion of a multigraph.
    // Edges where either endpoint is pinned (I/O) are simply omitted, per
    // Algorithm 2 step 1 ("Remove v from G_metis.Nodes"); a pinned node's
    // tile is fixed regardless of what METIS decides, so it cannot
    // influence the cut.
    std::vector<std::unordered_map<int, int64_t>> adjOf(nvtxs);
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const fromBtrSimp = vtx.as<BtrSimTaskVertex>();
        const auto fromIt = metisIdxOf.find(colocate.find(fromBtrSimp));
        if (fromIt == metisIdxOf.end()) continue;  // fromBtrSimp is pinned
        std::unordered_map<BtrSimTaskVertex*, uint32_t> sameCycleBitsTo, crossCycleBitsTo;
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskVertex* const toBtrSimp = edge.top()->as<BtrSimTaskVertex>();
            const auto toIt = metisIdxOf.find(colocate.find(toBtrSimp));
            if (toIt == metisIdxOf.end()) continue;  // toBtrSimp is pinned
            if (fromIt->second == toIt->second) continue;  // Both in the same mega-node
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->isCrossCycle()) {
                crossCycleBitsTo[toBtrSimp] += std::max<uint32_t>(1U, dedgep->bitWidth());
            } else {
                sameCycleBitsTo[toBtrSimp] += std::max<uint32_t>(1U, dedgep->bitWidth());
            }
        }
        for (const auto& kv : sameCycleBitsTo) {
            const int toIdx = metisIdxOf.at(colocate.find(kv.first));
            const int64_t cost = edgeMetisCostFromBits(kv.second);
            adjOf[fromIt->second][toIdx] += cost;
            adjOf[toIdx][fromIt->second] += cost;
        }
        for (const auto& kv : crossCycleBitsTo) {
            const int toIdx = metisIdxOf.at(colocate.find(kv.first));
            const int64_t cost = edgeMetisCostFromBits(kv.second);
            adjOf[fromIt->second][toIdx] += cost;
            adjOf[toIdx][fromIt->second] += cost;
        }
    }

    // 4. Invoke METIS: OBJTYPE_CUT, deterministic SEED=42, UFACTOR=30, NCUTS=4,
    // attempting CONTIG=1 first with automatic fallback to CONTIG=0 if disconnected.
    // When --btrsim-worker-tiles == 0, fallback to memory tiles if M > 0, else TILE_MAIN.
    const int numWorkerTiles = v3Global.opt.btrsimWorkerTiles();
    const int numMemTiles = v3Global.opt.btrsimMemoryTiles();
    const int numTiles = (numWorkerTiles > 0) ? numWorkerTiles : ((numMemTiles > 0) ? numMemTiles : 1);
    const int baseTileId = (numWorkerTiles > 0) ? btrsimTileFirstWorker()
                                                : ((numMemTiles > 0) ? btrsimTileFirstMemory() : btrsimTileMain());
    std::vector<int> partOf(nvtxs, 0);  // All-zero is already correct for numTiles<=1
    if (numTiles > 1 && nvtxs > 1) {
        std::vector<idx_t> xadj(nvtxs + 1, 0);
        std::vector<idx_t> adjncy;
        std::vector<idx_t> adjwgt;
        for (int i = 0; i < nvtxs; ++i) {
            for (const auto& nbr : adjOf[i]) {
                adjncy.push_back(nbr.first);
                adjwgt.push_back(static_cast<idx_t>(nbr.second));
            }
            xadj[i + 1] = static_cast<idx_t>(adjncy.size());
        }
        // Sum each mega-node's instrCost() plus per-task dispatch overhead (24) and
        // per-outgoing-edge push cost (4 * outDeg) for ncon=1 METIS compute balancing.
        // When >=2 unpinned dynamic-array clusters enter METIS and --btrsim-balance-array-words
        // is enabled (OPT-D0), track each mega-node's unpacked array word count for the
        // post-METIS cut-first, compute-guarded array rebalance pass below.
        std::vector<uint64_t> arrayWords(nvtxs, 0);
        uint64_t totalArrayWords = 0;
        uint64_t maxArrayWords = 0;
        int nonZeroArrayClusters = 0;
        if (v3Global.opt.btrsimBalanceArrayWords()) {
            for (int i = 0; i < nvtxs; ++i) {
                const auto it = varsOfCluster.find(repOf[i]);
                if (it == varsOfCluster.end()) continue;
                uint64_t words = 0;
                for (const AstVar* const varp : it->second) words += arrayWordCount(varp);
                if (words > 0) {
                    arrayWords[i] = std::min<uint64_t>(words, 100000000ULL);
                    totalArrayWords += arrayWords[i];
                    maxArrayWords = std::max(maxArrayWords, arrayWords[i]);
                    ++nonZeroArrayClusters;
                }
            }
        }
        const bool useDualConstraint = (nonZeroArrayClusters >= 2 && totalArrayWords > 0);

        std::vector<idx_t> vwgt1(nvtxs, 0);
        for (int i = 0; i < nvtxs; ++i) {
            for (const BtrSimTaskVertex* const memberp : membersOf[i]) {
                uint32_t outDeg = 0;
                for (const V3GraphEdge& e : memberp->outEdges()) {
                    (void)e;
                    ++outDeg;
                }
                vwgt1[i] += memberp->instrCost() + 24U + 4U * outDeg;
            }
        }

        idx_t nvtxsArg = nvtxs;
        idx_t ncon = 1;
        idx_t nparts = numTiles;
        idx_t edgecut = 0;
        std::vector<idx_t> metisPart(nvtxs, 0);

        const auto runMetis = [&](idx_t contigFlag) -> int {
            idx_t options[METIS_NOPTIONS];
            METIS_SetDefaultOptions(options);
            options[METIS_OPTION_OBJTYPE] = METIS_OBJTYPE_CUT;
            options[METIS_OPTION_SEED] = 42;
            options[METIS_OPTION_UFACTOR] = 30;
            options[METIS_OPTION_CONTIG] = contigFlag;
            options[METIS_OPTION_NCUTS] = 4;
            return METIS_PartGraphKway(&nvtxsArg, &ncon, xadj.data(),
                                       adjncy.empty() ? nullptr : adjncy.data(), vwgt1.data(),
                                       nullptr, adjwgt.empty() ? nullptr : adjwgt.data(), &nparts,
                                       nullptr, nullptr, options, &edgecut, metisPart.data());
        };

        int rc = runMetis(1);
        if (rc != METIS_OK) {
            rc = runMetis(0);
            if (rc == METIS_OK) {
                std::cout << "- ButterSim Partition: contiguous partitioning was not achievable "
                              "for this design's task graph across "
                          << numTiles << " tile(s); used a non-contiguous partition instead"
                          << std::endl;
            }
        }
        if (rc != METIS_OK) {
            v3fatal("ButterSim backend: METIS_PartGraphKway failed to partition this design's "
                    "task graph across "
                    << numTiles
                    << " tile(s) (as configured by --btrsim-worker-tiles), with or without the "
                       "contiguity requirement");
        }
        for (int i = 0; i < nvtxs; ++i) partOf[i] = static_cast<int>(metisPart[i]);

        // Post-METIS cut-first, compute-guarded array-word rebalance (OPT-D0):
        // preserves METIS ncon=1 compute balance (UFACTOR=30) and community cuts
        // while enforcing a per-tile .bss array cap whenever tile arrays exceed L2-relevant
        // thresholds (64 KiB floor on >=8-tile configs so small register arrays stay co-located).
        if (useDualConstraint) {
            std::vector<uint64_t> partArrayWords(numTiles, 0);
            std::vector<uint64_t> partCompute(numTiles, 0);
            std::vector<int> partArrayCount(numTiles, 0);
            uint64_t totalCompute = 0;
            uint64_t maxInitCompute = 0;
            for (int i = 0; i < nvtxs; ++i) {
                partArrayWords[partOf[i]] += arrayWords[i];
                partCompute[partOf[i]] += static_cast<uint64_t>(vwgt1[i]);
                totalCompute += static_cast<uint64_t>(vwgt1[i]);
                if (arrayWords[i] > 0) ++partArrayCount[partOf[i]];
            }
            for (int p = 0; p < numTiles; ++p) {
                maxInitCompute = std::max(maxInitCompute, partCompute[p]);
            }
            const uint64_t avgWords
                = (totalArrayWords + static_cast<uint64_t>(numTiles) - 1U)
                  / static_cast<uint64_t>(numTiles);
            const uint64_t avgCompute
                = (totalCompute + static_cast<uint64_t>(numTiles) - 1U)
                  / static_cast<uint64_t>(numTiles);
            const uint64_t l2MinFloor = (numTiles >= 8) ? 8192ULL : 0ULL;  // 64 KiB
            const double wordSlack = (numTiles >= 8) ? 1.25 : 1.15;
            const uint64_t wordCap = std::max<uint64_t>(
                std::max<uint64_t>(maxArrayWords, l2MinFloor),
                static_cast<uint64_t>(static_cast<double>(avgWords) * wordSlack + 0.5));
            const uint64_t computeCap = std::max<uint64_t>(
                maxInitCompute,
                static_cast<uint64_t>(static_cast<double>(avgCompute) * 1.20 + 0.5));
            int movedClusters = 0;
            for (int iter = 0; iter < nonZeroArrayClusters * 2; ++iter) {
                int worstPart = -1;
                for (int p = 0; p < numTiles; ++p) {
                    if (partArrayWords[p] > wordCap && partArrayCount[p] >= 2) {
                        if (worstPart < 0 || partArrayWords[p] > partArrayWords[worstPart]) {
                            worstPart = p;
                        }
                    }
                }
                if (worstPart < 0) break;
                int bestU = -1, bestQ = -1;
                int64_t bestCutDelta = 0;
                uint64_t bestPairPeak = partArrayWords[worstPart];
                bool bestFitsCap = false;
                for (int i = 0; i < nvtxs; ++i) {
                    if (partOf[i] != worstPart || arrayWords[i] == 0) continue;
                    const uint64_t w = arrayWords[i];
                    const uint64_t cw = static_cast<uint64_t>(vwgt1[i]);
                    for (int q = 0; q < numTiles; ++q) {
                        if (q == worstPart) continue;
                        if (partCompute[q] + cw > computeCap) continue;
                        const uint64_t dstAfter = partArrayWords[q] + w;
                        const uint64_t srcAfter = partArrayWords[worstPart] - w;
                        const uint64_t pairPeak = std::max(dstAfter, srcAfter);
                        if (pairPeak >= partArrayWords[worstPart]) continue;
                        const bool fitsCap = (dstAfter <= wordCap);
                        int64_t cutDelta = 0;
                        for (const auto& nbr : adjOf[i]) {
                            const int np = partOf[nbr.first];
                            if (np == worstPart) cutDelta += nbr.second;
                            else if (np == q) cutDelta -= nbr.second;
                        }
                        // Prioritize cap feasibility, then minimal cut growth, then lower peak.
                        const bool better
                            = (bestU < 0) || (fitsCap && !bestFitsCap)
                              || (fitsCap == bestFitsCap
                                  && (cutDelta < bestCutDelta
                                      || (cutDelta == bestCutDelta
                                          && (pairPeak < bestPairPeak
                                              || (pairPeak == bestPairPeak
                                                  && partCompute[q] < partCompute[bestQ])))));
                        if (better) {
                            bestU = i;
                            bestQ = q;
                            bestCutDelta = cutDelta;
                            bestPairPeak = pairPeak;
                            bestFitsCap = fitsCap;
                        }
                    }
                }
                if (bestU < 0) break;
                partArrayWords[worstPart] -= arrayWords[bestU];
                partArrayCount[worstPart] -= 1;
                partCompute[worstPart] -= static_cast<uint64_t>(vwgt1[bestU]);
                partOf[bestU] = bestQ;
                partArrayWords[bestQ] += arrayWords[bestU];
                partArrayCount[bestQ] += 1;
                partCompute[bestQ] += static_cast<uint64_t>(vwgt1[bestU]);
                ++movedClusters;
            }
            const uint64_t maxPartWords
                = *std::max_element(partArrayWords.begin(), partArrayWords.end());
            std::cout << "- ButterSim Partition: balanced " << nonZeroArrayClusters
                      << " array cluster(s) (" << totalArrayWords << " words, moved "
                      << movedClusters << ", cap " << wordCap << ") across " << numTiles
                      << " tile(s), max " << maxPartWords << " words/tile" << std::endl;
        }

        // Post-METIS Straggler Compute KL Refinement (OPT-D2a):
        // Migrates non-pinned clusters off straggler tiles (> 1.12x average compute)
        // onto underloaded tiles while respecting per-tile array word caps and
        // minimizing communication edge-cut growth.
        if (numTiles >= 4) {
            std::vector<uint64_t> partCompute(numTiles, 0);
            std::vector<uint64_t> partWords(numTiles, 0);
            std::vector<int> partCnt(numTiles, 0);
            uint64_t totalCompute = 0;
            for (int i = 0; i < nvtxs; ++i) {
                const uint64_t cw = static_cast<uint64_t>(vwgt1[i]);
                partCompute[partOf[i]] += cw;
                partWords[partOf[i]] += arrayWords[i];
                partCnt[partOf[i]] += 1;
                totalCompute += cw;
            }
            const uint64_t avgCompute
                = (totalCompute + static_cast<uint64_t>(numTiles) - 1U)
                  / static_cast<uint64_t>(numTiles);
            const uint64_t computeCap = std::max<uint64_t>(
                1ULL, static_cast<uint64_t>(static_cast<double>(avgCompute) * 1.12 + 0.5));
            const uint64_t maxInitWords
                = *std::max_element(partWords.begin(), partWords.end());
            const uint64_t wordsLimit
                = std::max<uint64_t>(maxInitWords, (numTiles >= 16) ? 24576ULL : 8192ULL);
            int movedCompute = 0;
            const int maxIters = std::min(nvtxs, numTiles * 32);
            for (int iter = 0; iter < maxIters; ++iter) {
                int worstP = -1;
                for (int p = 0; p < numTiles; ++p) {
                    if (partCompute[p] > computeCap && partCnt[p] >= 2) {
                        if (worstP < 0 || partCompute[p] > partCompute[worstP]) worstP = p;
                    }
                }
                if (worstP < 0) break;
                int bestU = -1, bestQ = -1;
                int64_t bestCutDelta = 0;
                uint64_t bestDstLoad = UINT64_MAX;
                for (int i = 0; i < nvtxs; ++i) {
                    if (partOf[i] != worstP) continue;
                    const uint64_t cw = static_cast<uint64_t>(vwgt1[i]);
                    const uint64_t aw = arrayWords[i];
                    if (cw == 0 || cw >= partCompute[worstP]) continue;
                    for (int q = 0; q < numTiles; ++q) {
                        if (q == worstP) continue;
                        if (partCompute[q] + cw > computeCap) continue;
                        if (aw > 0 && partWords[q] + aw > wordsLimit) continue;
                        int64_t cutDelta = 0;
                        for (const auto& nbr : adjOf[i]) {
                            const int np = partOf[nbr.first];
                            if (np == worstP) cutDelta += nbr.second;
                            else if (np == q) cutDelta -= nbr.second;
                        }
                        if (bestU < 0 || cutDelta < bestCutDelta
                            || (cutDelta == bestCutDelta && partCompute[q] < bestDstLoad)) {
                            bestU = i;
                            bestQ = q;
                            bestCutDelta = cutDelta;
                            bestDstLoad = partCompute[q];
                        }
                    }
                }
                if (bestU < 0) break;
                partCompute[worstP] -= static_cast<uint64_t>(vwgt1[bestU]);
                partWords[worstP] -= arrayWords[bestU];
                partCnt[worstP] -= 1;
                partOf[bestU] = bestQ;
                partCompute[bestQ] += static_cast<uint64_t>(vwgt1[bestU]);
                partWords[bestQ] += arrayWords[bestU];
                partCnt[bestQ] += 1;
                ++movedCompute;
            }
            if (movedCompute > 0) {
                const uint64_t maxAfter
                    = *std::max_element(partCompute.begin(), partCompute.end());
                std::cout << "- ButterSim Partition: straggler KL balance moved " << movedCompute
                          << " cluster(s), max compute/tile=" << maxAfter << " (avg " << avgCompute
                          << ", cap " << computeCap << ")" << std::endl;
            }
        }
    }

    // 5./6. Map partitions back to virtual TileIds and propagate each mega-node's
    // decision to all of its members (Algorithm 2 steps 5-6).
    for (int i = 0; i < nvtxs; ++i) {
        const int tileId = baseTileId + partOf[i];
        UINFO(6, "  METIS mega-node " << i << " -> tile " << tileId << " (" << membersOf[i].size()
                  << " members)");
        for (BtrSimTaskVertex* const memberp : membersOf[i]) memberp->tileId(tileId);
    }
#endif
}

// Post-coarsen 3-pass cycle-cost + Merge-count + cross-tile communication KL rebalance
// (W3-4 / W5-2b..e): pre-coarsen METIS balances uncoarsened AST vertices, whereas coarsening
// contracts unguarded datapaths far more aggressively than guarded/array clusters. Runs after
// V3BtrSimDCoarsen and before V3BtrSimDAllocateArgs using a silicon-calibrated per-task cycle model
// (R^2=0.968, including outWideDtt/inWideDtt DTT overhead), Merge-slot balancing, and Pass-3
// xcyc cross-tile communication balancing while keeping pinned MAIN/MEMORY vertices and
// dynamic-array MustColocate clusters strictly atomic.
void V3BtrSimPartition::rebalancePostCoarsen(BtrSimTaskGraph& graph) {
    const int numTiles = v3Global.opt.btrsimWorkerTiles();
    if (numTiles < 2) return;
    const int baseTileId = btrsimTileFirstWorker();

    MustColocate colocate;
    std::unordered_map<const AstVar*, BtrSimTaskVertex*> barrierOfVar;
    std::unordered_map<BtrSimTaskVertex*, std::unordered_set<const AstVar*>> varsOfCluster;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const bp = vtx.as<BtrSimTaskVertex>();
        if (!bp->isArrayBarrier()) continue;
        barrierOfVar[bp->barrierVarp()] = bp;
        for (V3GraphEdge& edge : bp->inEdges()) colocate.unite(bp, edge.fromp()->as<BtrSimTaskVertex>());
        for (V3GraphEdge& edge : bp->outEdges()) colocate.unite(bp, edge.top()->as<BtrSimTaskVertex>());
    }
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
        if (vp->dynArrayVarp()) {
            const auto it = barrierOfVar.find(vp->dynArrayVarp());
            if (it != barrierOfVar.end()) colocate.unite(it->second, vp);
        }
    }
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const bp = vtx.as<BtrSimTaskVertex>();
        if (bp->isArrayBarrier()) varsOfCluster[colocate.find(bp)].insert(bp->barrierVarp());
    }

    std::unordered_map<BtrSimTaskVertex*, std::vector<BtrSimTaskVertex*>> rawClusters;
    std::vector<BtrSimTaskVertex*> rawOrder;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
        BtrSimTaskVertex* const rootp = colocate.find(vp);
        auto it = rawClusters.find(rootp);
        if (it == rawClusters.end()) {
            rawOrder.push_back(rootp);
            rawClusters[rootp].push_back(vp);
        } else {
            it->second.push_back(vp);
        }
    }

    std::unordered_map<BtrSimTaskVertex*, int> clIdxOf;
    std::vector<std::vector<BtrSimTaskVertex*>> membersOf;
    std::vector<int> partOf;
    std::vector<uint64_t> execW, mergeCnt, xcycCnt, arrayWords;
    for (BtrSimTaskVertex* const rootp : rawOrder) {
        const auto& mems = rawClusters[rootp];
        bool movable = true;
        int tileId = mems.front()->tileId();
        for (const BtrSimTaskVertex* const mp : mems) {
            if (mp->tileId() != tileId || mp->tileId() < baseTileId
                || mp->tileId() >= baseTileId + numTiles || mp->isIoTask() || mp->needsMainTile()
                || (mp->isSynthetic() && !mp->isArrayBarrier())) {
                movable = false;
                break;
            }
        }
        if (!movable) continue;
        const int idx = static_cast<int>(membersOf.size());
        clIdxOf[rootp] = idx;
        membersOf.push_back(mems);
        partOf.push_back(tileId - baseTileId);
        uint64_t ew = 0, mc = 0, xc = 0;
        for (const BtrSimTaskVertex* const mp : mems) {
            uint32_t outDeg = 0;
            uint64_t inWords = 0, outWords = 0;
            auto edgeWords = [](const BtrSimTaskEdge* ep) -> uint64_t {
                if (!ep->segments().empty()) {
                    uint64_t w = 0;
                    for (const BtrSimVarSegment& s : ep->segments()) {
                        w += static_cast<uint64_t>(s.wordCount);
                    }
                    return w;
                }
                return (std::max<uint32_t>(1U, ep->bitWidth()) + 63U) / 64U;
            };
            for (const V3GraphEdge& e : mp->outEdges()) {
                const BtrSimTaskEdge* const ep = e.as<BtrSimTaskEdge>();
                ++outDeg;
                const uint64_t ow = edgeWords(ep);
                outWords += ow;
                if (!ep->isCrossCycle() && ow > 5ULL) ++xc;  // spilled same-cycle edge returns WAR token
            }
            std::set<std::pair<const BtrSimTaskVertex*, bool>> distinctIn;
            std::set<const BtrSimTaskVertex*> distinctXcycIn;
            uint64_t directLeft = 5ULL;
            uint64_t projDtt = 0ULL;
            for (const V3GraphEdge& e : mp->inEdges()) {
                const BtrSimTaskEdge* const ep = e.as<BtrSimTaskEdge>();
                const BtrSimTaskVertex* const fp = ep->fromp()->as<BtrSimTaskVertex>();
                distinctIn.emplace(fp, ep->isCrossCycle());
                if (ep->isCrossCycle()) distinctXcycIn.insert(fp);
                const uint64_t w = edgeWords(ep);
                inWords += w;
                const uint64_t takeDirect = std::min(w, directLeft);
                directLeft -= takeDirect;
                const uint64_t rem = w - takeDirect;
                if (rem > 0ULL && fp->tileId() != mp->tileId()) projDtt += (rem + 4ULL) / 5ULL;
            }
            const uint64_t inDeg = static_cast<uint64_t>(distinctIn.size());
            const uint64_t spillInWords = (inWords > 5ULL) ? (inWords - 5ULL) : 0ULL;
            // When inDeg > 8, V3BtrSimDAllocateArgs inserts a fan-in gather that stores and reloads
            // spilled payload words (doubling mb_ld/L1D traffic, e.g. 640b crossbar muxes).
            const uint64_t effSpillIn = (inDeg > 8ULL) ? (2ULL * spillInWords) : spillInWords;
            const uint64_t projFan = (inDeg > 8ULL) ? ((inDeg - 8ULL + 5ULL) / 6ULL) : 0ULL;
            // W5-2c/e: Silicon-calibrated post-coarsen work, merge & cross-cycle spill model
            // (R^2 = 0.968 across 64 Vortex tiles): real-task base (88), push (6*outDeg),
            // spill/snoop loads (20*effSpillIn), projected cross-tile DTTs (48*projDtt),
            // and fan-in gathers (40*projFan).
            ew += static_cast<uint64_t>(mp->instrCost()) + 88ULL + 6ULL * outDeg
                + 2ULL * (inWords + outWords) + 20ULL * effSpillIn
                + 48ULL * projDtt + 40ULL * projFan;
            if (inDeg >= 2ULL) mc += 1ULL + projFan;
            mc += projDtt;
            xc += static_cast<uint64_t>(distinctXcycIn.size()) + projDtt;
        }
        execW.push_back(ew);
        mergeCnt.push_back(mc);
        xcycCnt.push_back(xc);
        uint64_t aw = 0;
        const auto vit = varsOfCluster.find(rootp);
        if (vit != varsOfCluster.end()) {
            for (const AstVar* const varp : vit->second) aw += arrayWordCount(varp);
        }
        arrayWords.push_back(aw);
    }
    const int nCl = static_cast<int>(membersOf.size());
    if (nCl < 2) return;
    std::vector<std::unordered_map<int, int64_t>> adjOf(nCl);
    // Track directed >5-word cluster edges so applyMove updates newly-created/eliminated DTTs!
    std::vector<std::unordered_map<int, int64_t>> outWideDtt(nCl), inWideDtt(nCl);
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const fromp = vtx.as<BtrSimTaskVertex>();
        const auto fIt = clIdxOf.find(colocate.find(fromp));
        if (fIt == clIdxOf.end()) continue;
        std::unordered_map<BtrSimTaskVertex*, uint32_t> sameBits, crossBits;
        for (V3GraphEdge& edge : vtx.outEdges()) {
            BtrSimTaskVertex* const top = edge.top()->as<BtrSimTaskVertex>();
            const auto tIt = clIdxOf.find(colocate.find(top));
            if (tIt == clIdxOf.end() || fIt->second == tIt->second) continue;
            const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            const uint32_t bw = std::max<uint32_t>(1U, ep->bitWidth());
            if (ep->isCrossCycle()) crossBits[top] += bw;
            else sameBits[top] += bw;
        }
        auto addDir = [&](BtrSimTaskVertex* top, uint32_t bits) {
            const int toIdx = clIdxOf.at(colocate.find(top));
            const int64_t cost = edgeMetisCostFromBits(bits);
            adjOf[fIt->second][toIdx] += cost;
            adjOf[toIdx][fIt->second] += cost;
            const uint32_t w = (bits + 63U) / 64U;
            if (w > 5U) {
                const int64_t dtts = static_cast<int64_t>((w - 5U + 4U) / 5U);
                outWideDtt[fIt->second][toIdx] += dtts;
                inWideDtt[toIdx][fIt->second] += dtts;
            }
        };
        for (const auto& kv : sameBits) addDir(kv.first, kv.second);
        for (const auto& kv : crossBits) addDir(kv.first, kv.second);
    }

    std::vector<uint64_t> tileExec(numTiles, 0), tileMerge(numTiles, 0), tileXcyc(numTiles, 0),
        tileWords(numTiles, 0);
    std::vector<std::vector<int>> tileMembers(numTiles);
    uint64_t totalExec = 0, totalMerge = 0, totalXcyc = 0;
    for (int i = 0; i < nCl; ++i) {
        const int p = partOf[i];
        tileExec[p] += execW[i];
        tileMerge[p] += mergeCnt[i];
        tileXcyc[p] += xcycCnt[i];
        tileWords[p] += arrayWords[i];
        tileMembers[p].push_back(i);
        totalExec += execW[i];
        totalMerge += mergeCnt[i];
        totalXcyc += xcycCnt[i];
    }
    const uint64_t maxExecBefore = *std::max_element(tileExec.begin(), tileExec.end());
    const uint64_t maxMergeBefore = *std::max_element(tileMerge.begin(), tileMerge.end());
    const uint64_t maxXcycBefore = *std::max_element(tileXcyc.begin(), tileXcyc.end());
    const uint64_t avgExec = (totalExec + numTiles - 1U) / numTiles;
    const uint64_t avgMerge = (totalMerge + numTiles - 1U) / numTiles;
    const uint64_t avgXcyc = (totalXcyc + numTiles - 1U) / numTiles;
    const uint64_t execCap = std::max<uint64_t>(1ULL, static_cast<uint64_t>(avgExec * 1.03 + 0.5));
    const uint64_t execCapB = std::max<uint64_t>(execCap, static_cast<uint64_t>(avgExec * 1.05 + 0.5));
    const uint64_t mergeCap = std::max<uint64_t>(256ULL, static_cast<uint64_t>(avgMerge * 1.08 + 0.5));
    const uint64_t xcycCap = std::max<uint64_t>(384ULL, static_cast<uint64_t>(avgXcyc * 1.12 + 0.5));
    const uint64_t maxInitW = *std::max_element(tileWords.begin(), tileWords.end());
    const uint64_t wordsLim = std::max<uint64_t>(maxInitW, (numTiles >= 16) ? 24576ULL : 8192ULL);

    const auto calcDttDelta = [&](int u, int src, int dst, int64_t& dSrcOut, int64_t& dDstOut) {
        dSrcOut = 0;
        dDstOut = 0;
        for (const auto& kv : inWideDtt[u]) {
            const int np = partOf[kv.first];
            if (np == src) dDstOut += kv.second;       // was local on src, now cross-tile into dst
            else if (np == dst) dDstOut -= kv.second;  // was cross-tile into src, now local on dst
        }
        for (const auto& kv : outWideDtt[u]) {
            const int np = partOf[kv.first];
            if (np == src) dSrcOut += kv.second;       // neighbor on src now gets cross-tile DTTs
            else if (np == dst) dDstOut -= kv.second;  // neighbor on dst loses cross-tile DTTs
        }
    };
    const auto applyMove = [&](int u, int src, int dst) {
        int64_t dSrc = 0, dDst = 0;
        calcDttDelta(u, src, dst, dSrc, dDst);
        tileExec[src] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileExec[src]) - static_cast<int64_t>(execW[u]) + 48 * dSrc));
        tileMerge[src] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileMerge[src]) - static_cast<int64_t>(mergeCnt[u]) + dSrc));
        tileXcyc[src] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileXcyc[src]) - static_cast<int64_t>(xcycCnt[u]) + dSrc));
        tileWords[src] -= arrayWords[u];
        tileExec[dst] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileExec[dst]) + static_cast<int64_t>(execW[u]) + 48 * dDst));
        tileMerge[dst] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileMerge[dst]) + static_cast<int64_t>(mergeCnt[u]) + dDst));
        tileXcyc[dst] = static_cast<uint64_t>(
            std::max<int64_t>(0, static_cast<int64_t>(tileXcyc[dst]) + static_cast<int64_t>(xcycCnt[u]) + dDst));
        tileWords[dst] += arrayWords[u];
        auto& sm = tileMembers[src];
        sm.erase(std::find(sm.begin(), sm.end(), u));
        tileMembers[dst].push_back(u);
        partOf[u] = dst;
    };
    const auto calcCutDelta = [&](int u, int src, int dst) -> int64_t {
        int64_t d = 0;
        for (const auto& nb : adjOf[u]) {
            const int np = partOf[nb.first];
            if (np == src) d += nb.second;
            else if (np == dst) d -= nb.second;
        }
        return d;
    };

    int movedWork = 0, movedMerge = 0, movedXcyc = 0;
    const int maxIters = std::min(nCl * 2, numTiles * 64);
    for (int iter = 0; iter < maxIters; ++iter) {
        int worstP = -1;
        for (int p = 0; p < numTiles; ++p) {
            if (tileExec[p] > execCap && tileMembers[p].size() >= 2U) {
                if (worstP < 0 || tileExec[p] > tileExec[worstP]) worstP = p;
            }
        }
        if (worstP < 0) break;
        const bool needMergeRelief = (tileMerge[worstP] > mergeCap);
        int bestU = -1, bestQ = -1;
        int64_t bestScore = INT64_MAX;
        uint64_t bestDstExec = UINT64_MAX;
        for (int u : tileMembers[worstP]) {
            const uint64_t ew = execW[u], aw = arrayWords[u], mc = mergeCnt[u];
            if (ew == 0 || ew >= tileExec[worstP]) continue;
            for (int q = 0; q < numTiles; ++q) {
                if (q == worstP) continue;
                if (aw > 0 && tileWords[q] + aw > wordsLim) continue;
                int64_t dSrc = 0, dDst = 0;
                calcDttDelta(u, worstP, q, dSrc, dDst);
                const int64_t nextDstExec = static_cast<int64_t>(tileExec[q]) + static_cast<int64_t>(ew) + 48 * dDst;
                if (nextDstExec > static_cast<int64_t>(execCap)) continue;
                if (static_cast<int64_t>(ew) <= 48 * dSrc) continue; // net work on worstP must strictly drop
                const int64_t cd = calcCutDelta(u, worstP, q);
                const int64_t mergeBonus
                    = (needMergeRelief && mc > 0 && static_cast<int64_t>(tileMerge[q]) + static_cast<int64_t>(mc) + dDst <= static_cast<int64_t>(mergeCap))
                          ? 4
                          : 0;
                const int64_t score = cd - mergeBonus;
                if (bestU < 0 || score < bestScore
                    || (score == bestScore && static_cast<uint64_t>(std::max<int64_t>(0, nextDstExec)) < bestDstExec)) {
                    bestU = u; bestQ = q; bestScore = score;
                    bestDstExec = static_cast<uint64_t>(std::max<int64_t>(0, nextDstExec));
                }
            }
        }
        if (bestU < 0) break;
        applyMove(bestU, worstP, bestQ);
        ++movedWork;
    }
    for (int iter = 0; iter < maxIters; ++iter) {
        int worstP = -1;
        for (int p = 0; p < numTiles; ++p) {
            if (tileMerge[p] > mergeCap && tileMembers[p].size() >= 2U) {
                if (worstP < 0 || tileMerge[p] > tileMerge[worstP]) worstP = p;
            }
        }
        if (worstP < 0) break;
        int bestU = -1, bestQ = -1;
        int64_t bestCut = 0;
        uint64_t bestDstM = UINT64_MAX;
        for (int u : tileMembers[worstP]) {
            const uint64_t mc = mergeCnt[u], ew = execW[u], aw = arrayWords[u];
            if (mc == 0 || mc >= tileMerge[worstP]) continue;
            for (int q = 0; q < numTiles; ++q) {
                if (q == worstP) continue;
                if (aw > 0 && tileWords[q] + aw > wordsLim) continue;
                int64_t dSrc = 0, dDst = 0;
                calcDttDelta(u, worstP, q, dSrc, dDst);
                const int64_t nextDstM = static_cast<int64_t>(tileMerge[q]) + static_cast<int64_t>(mc) + dDst;
                const int64_t nextDstE = static_cast<int64_t>(tileExec[q]) + static_cast<int64_t>(ew) + 48 * dDst;
                if (nextDstM > static_cast<int64_t>(mergeCap)) continue;
                if (nextDstE > static_cast<int64_t>(execCapB)) continue;
                if (static_cast<int64_t>(mc) <= dSrc) continue;
                const int64_t cd = calcCutDelta(u, worstP, q);
                if (bestU < 0 || cd < bestCut
                    || (cd == bestCut && static_cast<uint64_t>(std::max<int64_t>(0, nextDstM)) < bestDstM)) {
                    bestU = u; bestQ = q; bestCut = cd;
                    bestDstM = static_cast<uint64_t>(std::max<int64_t>(0, nextDstM));
                }
            }
        }
        if (bestU < 0) break;
        applyMove(bestU, worstP, bestQ);
        ++movedMerge;
    }
    // Pass 3 (W5-2e): Shave cross-cycle / WAR AQ-spill hotspots (> max(384, 1.12*avg))
    // while keeping work <= execCapB and merge <= mergeCap.
    for (int iter = 0; iter < maxIters; ++iter) {
        int worstP = -1;
        for (int p = 0; p < numTiles; ++p) {
            if (tileXcyc[p] > xcycCap && tileMembers[p].size() >= 2U) {
                if (worstP < 0 || tileXcyc[p] > tileXcyc[worstP]) worstP = p;
            }
        }
        if (worstP < 0) break;
        int bestU = -1, bestQ = -1;
        int64_t bestCut = 0;
        uint64_t bestDstX = UINT64_MAX;
        for (int u : tileMembers[worstP]) {
            const uint64_t xc = xcycCnt[u], mc = mergeCnt[u], ew = execW[u], aw = arrayWords[u];
            if (xc == 0 || xc >= tileXcyc[worstP]) continue;
            for (int q = 0; q < numTiles; ++q) {
                if (q == worstP) continue;
                if (aw > 0 && tileWords[q] + aw > wordsLim) continue;
                int64_t dSrc = 0, dDst = 0;
                calcDttDelta(u, worstP, q, dSrc, dDst);
                const int64_t nextDstX = static_cast<int64_t>(tileXcyc[q]) + static_cast<int64_t>(xc) + dDst;
                const int64_t nextDstM = static_cast<int64_t>(tileMerge[q]) + static_cast<int64_t>(mc) + dDst;
                const int64_t nextDstE = static_cast<int64_t>(tileExec[q]) + static_cast<int64_t>(ew) + 48 * dDst;
                if (nextDstX > static_cast<int64_t>(xcycCap)) continue;
                if (nextDstM > static_cast<int64_t>(mergeCap)) continue;
                if (nextDstE > static_cast<int64_t>(execCapB)) continue;
                if (static_cast<int64_t>(xc) <= dSrc) continue;
                const int64_t cd = calcCutDelta(u, worstP, q);
                if (bestU < 0 || cd < bestCut
                    || (cd == bestCut && static_cast<uint64_t>(std::max<int64_t>(0, nextDstX)) < bestDstX)) {
                    bestU = u; bestQ = q; bestCut = cd;
                    bestDstX = static_cast<uint64_t>(std::max<int64_t>(0, nextDstX));
                }
            }
        }
        if (bestU < 0) break;
        applyMove(bestU, worstP, bestQ);
        ++movedXcyc;
    }

    for (int i = 0; i < nCl; ++i) {
        const int tid = baseTileId + partOf[i];
        for (BtrSimTaskVertex* const mp : membersOf[i]) mp->tileId(tid);
    }
    const uint64_t maxExecAfter = *std::max_element(tileExec.begin(), tileExec.end());
    const uint64_t maxMergeAfter = *std::max_element(tileMerge.begin(), tileMerge.end());
    const uint64_t maxXcycAfter = *std::max_element(tileXcyc.begin(), tileXcyc.end());
    std::cout << "- ButterSim Partition (post-coarsen): moved " << movedWork << " work + "
              << movedMerge << " merge + " << movedXcyc << " xcyc cluster(s), max exec/tile "
              << maxExecBefore << " -> " << maxExecAfter << " (avg " << avgExec
              << "), max merge/tile " << maxMergeBefore << " -> " << maxMergeAfter << " (avg "
              << avgMerge << "), max xcyc/tile " << maxXcycBefore << " -> " << maxXcycAfter
              << " (avg " << avgXcyc << ")" << std::endl;
}
