// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Critical-path-bounded ButterSim task coarsening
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

#include "V3BtrSimDCoarsen.h"

#include "common/V3BtrSimGraph.h"
#include "common/V3BtrSimTiles.h"

#include <algorithm>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS)
// - toggle with '--debugi-V3BtrSimDCoarsen N' (space-separated value). Permanent, not
// throwaway - see the matching comment in V3BtrSimDAllocateArgs.cpp for why.
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================

namespace {

// Legacy AST-op cost floor used only when --btrsim-max-task-ops is explicitly set to 0
// (which selects std::max(kMaxInstructions, totalWork / minParallelism)). Live default
// caps are controlled via --btrsim-max-task-ops (384) and --btrsim-min-parallelism (256).
//
constexpr uint32_t kMaxInstructions = 128;

struct MergeCandidate {
    BtrSimTaskVertex* consumerp;
    BtrSimTaskVertex* producerp;
};

// True if contracting the producerp->consumerp edge would introduce a cycle. This is
// *not* automatic just because producerp and consumerp are directly connected: if
// producerp has some *other* outgoing edge to a vertex Y that can already reach
// consumerp by a different path (an ordinary diamond: producerp -> consumerp directly,
// and also producerp -> Y -> ... -> consumerp), rewiring that other edge to originate
// from consumerp (since producerp is being absorbed into it) would create consumerp ->
// Y -> ... -> consumerp. Diamonds like this are completely ordinary in dataflow graphs
// (a signal read directly by its consumer *and* by a side computation that itself
// feeds back into the same consumer), so this has to be checked, not assumed away.
// Rewiring producerp's *incoming* edges can never create a cycle this way: that would
// require consumerp to already reach one of producerp's other parents, which - combined
// with that parent's existing edge to producerp, and producerp's edge to consumerp -
// would already be a cycle in the pre-merge graph.
bool writesBarrier(const BtrSimTaskVertex* vtxp) {
    for (const V3GraphEdge& e : vtxp->outEdges()) {
        if (e.top()->as<BtrSimTaskVertex>()->isArrayBarrier()) return true;
    }
    return false;
}

bool hasLocalVarHazard(const BtrSimTaskVertex* consumerp, const BtrSimTaskVertex* producerp) {
    std::unordered_set<const AstVar*> prodWritten;
    for (AstNode* const origp : producerp->origs()) {
        origp->foreach([&](const AstVarRef* refp) {
            if (!refp->access().isWriteOrRW()) return;
            if (refp->varp() == producerp->dynArrayVarp() && writesBarrier(producerp)) return;
            prodWritten.insert(refp->varp());
        });
    }
    std::unordered_set<const AstVar*> consWritten;
    for (AstNode* const origp : consumerp->origs()) {
        origp->foreach([&](const AstVarRef* refp) {
            if (!refp->access().isWriteOrRW()) return;
            if (refp->varp() == consumerp->dynArrayVarp() && writesBarrier(consumerp)) return;
            consWritten.insert(refp->varp());
        });
    }
    for (const AstVar* const vp : prodWritten) {
        if (consWritten.count(vp)) return true;
    }
    for (const V3GraphEdge& ce : consumerp->inEdges()) {
        const BtrSimTaskEdge* const cde = ce.as<BtrSimTaskEdge>();
        if (ce.fromp() == producerp && !cde->isCrossCycle()) continue;
        if (cde->var() && prodWritten.count(cde->var())) return true;
        for (const BtrSimVarSegment& seg : cde->segments()) {
            if (seg.varp && prodWritten.count(seg.varp)) return true;
        }
    }
    for (const V3GraphEdge& pe : producerp->outEdges()) {
        const BtrSimTaskEdge* const pde = pe.as<BtrSimTaskEdge>();
        if (pe.top() == consumerp && !pde->isCrossCycle()) continue;
        if (pde->var() && consWritten.count(pde->var())) return true;
        for (const BtrSimVarSegment& seg : pde->segments()) {
            if (seg.varp && consWritten.count(seg.varp)) return true;
        }
    }
    return false;
}

bool mergeWouldCreateCycle(BtrSimTaskVertex* consumerp, BtrSimTaskVertex* producerp) {
    if (producerp->isRegCommit()) {
        if (!consumerp->isRegCommit()) return true;
        if (consumerp->depth() == producerp->depth()) {
            for (V3GraphEdge& edge : producerp->outEdges()) {
                if (edge.top() == consumerp) return true;
            }
            for (V3GraphEdge& edge : consumerp->outEdges()) {
                if (edge.top() == producerp) return true;
            }
            return false;
        }
        if (consumerp->depth() < producerp->depth()) return true;
        for (V3GraphEdge& edge : producerp->outEdges()) {
            if (edge.top() == consumerp && edge.as<BtrSimTaskEdge>()->isCrossCycle()) return true;
            if (edge.top() != consumerp && !edge.as<BtrSimTaskEdge>()->isCrossCycle()
                && !edge.top()->as<BtrSimTaskVertex>()->isArrayBarrier()) {
                return true;
            }
        }
        for (V3GraphEdge& edge : consumerp->outEdges()) {
            if (edge.top() == producerp) return true;
        }
    } else if (consumerp->isRegCommit()) {
        if (consumerp->depth() == producerp->depth()) return true;
        for (V3GraphEdge& edge : producerp->outEdges()) {
            if (edge.top() != consumerp || edge.as<BtrSimTaskEdge>()->isCrossCycle()) return true;
        }
        return false;
    } else {
        for (V3GraphEdge& edge : producerp->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) return true;
        }
    }
    static uint32_t s_visitGen = 0;
    ++s_visitGen;
    if (s_visitGen == 0) s_visitGen = 1;
    static std::vector<BtrSimTaskVertex*> stack;
    stack.clear();
    const uint32_t consDepth = consumerp->depth();
    for (V3GraphEdge& edge : producerp->outEdges()) {
        if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
        BtrSimTaskVertex* const yp = edge.top()->as<BtrSimTaskVertex>();
        if (yp == consumerp) continue;
        if (yp->depth() < consDepth && yp->user() != s_visitGen) {
            yp->user(s_visitGen);
            stack.push_back(yp);
        }
    }
    while (!stack.empty()) {
        BtrSimTaskVertex* const vp = stack.back();
        stack.pop_back();
        for (V3GraphEdge& edge : vp->outEdges()) {
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            BtrSimTaskVertex* const nextp = edge.top()->as<BtrSimTaskVertex>();
            if (nextp == consumerp) return true;
            if (nextp->depth() < consDepth && nextp->user() != s_visitGen) {
                nextp->user(s_visitGen);
                stack.push_back(nextp);
            }
        }
    }
    return false;
}

// Does this vertex directly drive a SINK, i.e. is it the producer of an observable output
// port?
//
// Constraint 5 below refuses to merge such a vertex, and the reason is a harness-boundary
// correctness property, not a cost one. A harness is a closed loop with the design: each cycle
// it observes SINKs and answers EXTERNs, and a peripheral's reply is a function of the pins it
// just saw. That works only while the RTL's own pin-level dependencies are acyclic - and they
// are, in every design worth simulating, because a real output port is assigned by one
// statement whose inputs are registers and other internal signals.
//
// Coarsening can destroy that. It merges independent statements into one task, and the moment a
// task both drives an observed output and consumes a driven input, the harness cannot compute
// either: it needs the output to produce the input, and the input to produce the output. Found
// on picosoc, where 'iomem_valid = mem_valid && (mem_addr[31:24] > 8'h01)' - which reads only
// registers - was merged with a consumer of 'iomem_ready', so the very first cycle deadlocked
// with iomem_valid and all eight flash_io*_do/_oe pins never arriving. The RTL has no such
// cycle; coarsening invented it.
//
// Keeping every SINK producer as its own task restores the RTL's own granularity exactly where
// the outside world can see it, and costs one task per observed port - 15 on picosoc, against
// the ~400 real tasks it has. That is the right trade: the alternative is a design that cannot
// be driven at all.
bool feedsSink(const BtrSimTaskVertex* vtxp) {
    for (const V3GraphEdge& edge : vtxp->outEdges()) {
        if (edge.top()->as<BtrSimTaskVertex>()->isSink()) return true;
    }
    return false;
}

// --- Harness acyclicity ---------------------------------------------------------------------
//
// A harness is a closed loop with the design: each cycle it observes SINKs and answers EXTERNs,
// and a peripheral's reply is a function of the pins it just saw. That is only possible while
// the design has no SAME-CYCLE path from an EXTERN the harness must drive to a SINK the harness
// must read in order to compute it. Whether such a path exists is a property of the RTL, and in
// every design worth simulating the answer is "not for the pins that matter" - a real output
// port is assigned by one statement whose inputs are registers and internal signals.
//
// COARSENING CAN CREATE ONE OUT OF NOTHING. It merges independent statements into one task, and
// two statements from the same always-block routinely differ in exactly this way. Found on
// picosoc: 'xfer_io0_do' (which feeds the observed flash_io0_do pin and reads only registers)
// was merged with 'next_ibuffer' (which reads the flash_io1_di pin the harness drives), so the
// merged task both produced an output the harness needed and consumed an input the harness could
// not yet compute. Every cycle deadlocked with all eight flash_io*_do/_oe pins missing. Blocking
// only DIRECT SINK producers (Constraint 5) was not enough - the merge was one hop upstream.
//
// So the rule is exact rather than structural: a merge is rejected if it would give some SINK a
// same-cycle dependency on an EXTERN THAT THE PRE-COARSEN GRAPH DID NOT ALREADY GIVE IT. Paths
// the RTL genuinely has are untouched - 'resetn' reaches nearly every SINK in picosoc, and must
// keep doing so - which is why a coarser "never mix EXTERN-fed with SINK-feeding" rule is not
// used: it would block almost every merge near an output.
//
// Masks are 64-bit with the last bit shared by any overflow, so a design with more than 64
// EXTERNs or SINKs over-approximates reachability. That only ever blocks additional merges, never
// admits a bad one.
class HarnessReach final {
    static const int kBits = 64;
    std::vector<uint64_t> m_externMask;  // EXTERNs reaching v, indexed by v->color()
    std::vector<uint64_t> m_sinkMask;  // SINKs reachable from v, indexed by v->color()
    std::vector<std::pair<const BtrSimTaskVertex*, uint64_t>> m_allowed;  // per SINK, frozen at entry
    bool m_frozen = false;

    static uint64_t bitOf(int index) {
        return 1ULL << (index < kBits ? index : kBits - 1);
    }

public:
    // Recomputes both directions over the SAME-CYCLE subgraph, which is acyclic by
    // construction (Constraint 0 never merges across a cross-cycle edge, and
    // V3BtrSimPrioritize's own Kahn sweep asserts it). Since computeHopDepths() has just
    // run, every non-cross-cycle edge u -> v has u->depth() < v->depth(), so sorting by
    // depth() lets one forward sweep compute m_externMask and one reverse sweep compute
    // m_sinkMask without hash-map overhead.
    void recompute(BtrSimTaskGraph& graph) {
        std::vector<BtrSimTaskVertex*> order;
        uint32_t n = 0;
        for (V3GraphVertex& vtx : graph.vertices()) {
            BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
            vp->color(n++);
            order.push_back(vp);
        }
        m_externMask.assign(n, 0);
        m_sinkMask.assign(n, 0);
        int externIdx = 0, sinkIdx = 0;
        for (BtrSimTaskVertex* const vp : order) {
            if (vp->isExtern()) m_externMask[vp->color()] = bitOf(externIdx++);
            if (vp->isSink()) m_sinkMask[vp->color()] = bitOf(sinkIdx++);
        }
        std::stable_sort(order.begin(), order.end(),
                         [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                             return ap->depth() < bp->depth();
                         });
        for (BtrSimTaskVertex* const vp : order) {
            uint64_t ext = m_externMask[vp->color()];
            for (V3GraphEdge& edge : vp->inEdges()) {
                if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                ext |= m_externMask[edge.fromp()->color()];
            }
            m_externMask[vp->color()] = ext;
        }
        for (size_t i = order.size(); i > 0; --i) {
            BtrSimTaskVertex* const vp = order[i - 1];
            uint64_t snk = m_sinkMask[vp->color()];
            for (V3GraphEdge& edge : vp->outEdges()) {
                if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                snk |= m_sinkMask[edge.top()->color()];
            }
            m_sinkMask[vp->color()] = snk;
        }
        // The first computation is the RTL's own answer, and it is what every later merge is
        // measured against.
        if (!m_frozen) {
            for (V3GraphVertex& vtx : graph.vertices()) {
                const BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
                if (vp->isSink()) m_allowed.push_back({vp, m_externMask[vp->color()]});
            }
            m_frozen = true;
        }
    }

    // Would merging 'producerp' into 'consumerp' give a SINK a same-cycle EXTERN dependency the
    // RTL never had? The merged vertex inherits both sides' predecessors and successors, so its
    // EXTERN set is the union and it reaches the union of their SINKs.
    bool wouldBreakHarness(const BtrSimTaskVertex* consumerp, const BtrSimTaskVertex* producerp) {
        const uint64_t ext = maskOf(m_externMask, consumerp) | maskOf(m_externMask, producerp);
        const uint64_t sinks = maskOf(m_sinkMask, consumerp) | maskOf(m_sinkMask, producerp);
        if (!ext || !sinks) return false;
        for (const auto& pair : m_allowed) {
            if (!(sinks & maskOf(m_sinkMask, pair.first))) continue;
            if (ext & ~pair.second) return true;
        }
        return false;
    }

    void onMerge(BtrSimTaskVertex* consumerp, uint32_t producerColor) {
        const uint64_t prodExt = producerColor < m_externMask.size() ? m_externMask[producerColor] : 0ULL;
        const uint64_t prodSnk = producerColor < m_sinkMask.size() ? m_sinkMask[producerColor] : 0ULL;
        const uint64_t newExt = maskOf(m_externMask, consumerp) | prodExt;
        const uint64_t newSnk = maskOf(m_sinkMask, consumerp) | prodSnk;
        if (newExt != maskOf(m_externMask, consumerp) || newExt != prodExt) {
            m_externMask[consumerp->color()] = newExt;
            std::vector<BtrSimTaskVertex*> work{consumerp};
            while (!work.empty()) {
                BtrSimTaskVertex* const u = work.back();
                work.pop_back();
                const uint64_t uExt = m_externMask[u->color()];
                for (V3GraphEdge& e : u->outEdges()) {
                    if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                    BtrSimTaskVertex* const v = e.top()->as<BtrSimTaskVertex>();
                    if ((m_externMask[v->color()] | uExt) != m_externMask[v->color()]) {
                        m_externMask[v->color()] |= uExt;
                        work.push_back(v);
                    }
                }
            }
        }
        if (newSnk != maskOf(m_sinkMask, consumerp) || newSnk != prodSnk) {
            m_sinkMask[consumerp->color()] = newSnk;
            std::vector<BtrSimTaskVertex*> work{consumerp};
            while (!work.empty()) {
                BtrSimTaskVertex* const v = work.back();
                work.pop_back();
                const uint64_t vSnk = m_sinkMask[v->color()];
                for (V3GraphEdge& e : v->inEdges()) {
                    if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                    BtrSimTaskVertex* const u = e.fromp()->as<BtrSimTaskVertex>();
                    if ((m_sinkMask[u->color()] | vSnk) != m_sinkMask[u->color()]) {
                        m_sinkMask[u->color()] |= vSnk;
                        work.push_back(u);
                    }
                }
            }
        }
    }

private:
    static uint64_t maskOf(const std::vector<uint64_t>& m, const BtrSimTaskVertex* vp) {
        return vp->color() < m.size() ? m[vp->color()] : 0;
    }
};

// Instruction-weighted critical-path tracker (OPT-D1a) over the same-cycle DAG.
// Indexed by vertex color() assigned by HarnessReach::recompute(graph).
class CritPathTracker final {
    std::vector<uint64_t> m_headRank;  // Longest cost path ending at v (inclusive of v)
    std::vector<uint64_t> m_tailCost;  // Longest cost path strictly after v (exclusive of v)
    uint64_t m_maxCritPath = 0;

    static uint64_t valOf(const std::vector<uint64_t>& vec, const BtrSimTaskVertex* vp) {
        return vp->color() < vec.size() ? vec[vp->color()] : 0ULL;
    }

    static uint64_t nodeCost(const BtrSimTaskVertex* vp) {
        return vp->instrCost() > 0 ? static_cast<uint64_t>(vp->instrCost()) : 1ULL;
    }

public:
    uint64_t maxCritPath() const { return m_maxCritPath; }

    uint64_t recompute(BtrSimTaskGraph& graph) {
        std::vector<BtrSimTaskVertex*> order;
        uint32_t maxColor = 0;
        for (V3GraphVertex& vtx : graph.vertices()) {
            BtrSimTaskVertex* const vp = vtx.as<BtrSimTaskVertex>();
            order.push_back(vp);
            if (vp->color() >= maxColor) maxColor = vp->color() + 1;
        }
        m_headRank.assign(maxColor, 0ULL);
        m_tailCost.assign(maxColor, 0ULL);
        std::stable_sort(order.begin(), order.end(),
                         [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                             return ap->depth() < bp->depth();
                         });
        m_maxCritPath = 0;
        for (BtrSimTaskVertex* const vp : order) {
            uint64_t bestPred = 0;
            for (const V3GraphEdge& e : vp->inEdges()) {
                if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                bestPred = std::max(bestPred, valOf(m_headRank, e.fromp()->as<BtrSimTaskVertex>()));
            }
            const uint64_t hr = bestPred + nodeCost(vp);
            m_headRank[vp->color()] = hr;
            if (hr > m_maxCritPath) m_maxCritPath = hr;
        }
        for (size_t i = order.size(); i > 0; --i) {
            BtrSimTaskVertex* const vp = order[i - 1];
            uint64_t bestSucc = 0;
            for (const V3GraphEdge& e : vp->outEdges()) {
                if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                const BtrSimTaskVertex* const wp = e.top()->as<BtrSimTaskVertex>();
                bestSucc = std::max(bestSucc, nodeCost(wp) + valOf(m_tailCost, wp));
            }
            m_tailCost[vp->color()] = bestSucc;
        }
        return m_maxCritPath;
    }

    bool wouldExceedBudget(const BtrSimTaskVertex* consumerp, const BtrSimTaskVertex* producerp,
                           bool isEdgeMerge, uint64_t critPathBudget) const {
        uint64_t predRank = 0;
        for (const V3GraphEdge& e : consumerp->inEdges()) {
            if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            if (isEdgeMerge && e.fromp() == producerp) continue;
            predRank = std::max(predRank, valOf(m_headRank, e.fromp()->as<BtrSimTaskVertex>()));
        }
        for (const V3GraphEdge& e : producerp->inEdges()) {
            if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            predRank = std::max(predRank, valOf(m_headRank, e.fromp()->as<BtrSimTaskVertex>()));
        }
        uint64_t succTail = valOf(m_tailCost, consumerp);
        for (const V3GraphEdge& e : producerp->outEdges()) {
            if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            if (isEdgeMerge && e.top() == consumerp) continue;
            const BtrSimTaskVertex* const wp = e.top()->as<BtrSimTaskVertex>();
            succTail = std::max(succTail, nodeCost(wp) + valOf(m_tailCost, wp));
        }
        const uint64_t mergedCost = std::max<uint64_t>(
            1ULL, static_cast<uint64_t>(consumerp->instrCost()) + producerp->instrCost());
        const uint64_t mergedPath = predRank + mergedCost + succTail;
        return mergedPath > critPathBudget;
    }

    void onMerge(BtrSimTaskVertex* consumerp) {
        if (consumerp->color() >= m_headRank.size()) return;
        uint64_t predRank = 0;
        for (const V3GraphEdge& e : consumerp->inEdges()) {
            if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            predRank = std::max(predRank, valOf(m_headRank, e.fromp()->as<BtrSimTaskVertex>()));
        }
        const uint64_t newHead = predRank + nodeCost(consumerp);
        if (newHead > m_headRank[consumerp->color()]) m_headRank[consumerp->color()] = newHead;
        // Always propagate forward from consumerp: absorbing producerp rewires producerp's
        // other outgoing edges onto consumerp, whose headRank may exceed producerp's old
        // headRank even when consumerp's own headRank did not increase.
        {
            std::vector<BtrSimTaskVertex*> q{consumerp};
            for (size_t qi = 0; qi < q.size(); ++qi) {
                BtrSimTaskVertex* const up = q[qi];
                const uint64_t uh = m_headRank[up->color()];
                if (uh + m_tailCost[up->color()] > m_maxCritPath) {
                    m_maxCritPath = uh + m_tailCost[up->color()];
                }
                for (V3GraphEdge& e : up->outEdges()) {
                    if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                    BtrSimTaskVertex* const wp = e.top()->as<BtrSimTaskVertex>();
                    const uint64_t cand = uh + nodeCost(wp);
                    if (wp->color() < m_headRank.size() && cand > m_headRank[wp->color()]) {
                        m_headRank[wp->color()] = cand;
                        q.push_back(wp);
                    }
                }
            }
        }
        uint64_t succTail = 0;
        for (const V3GraphEdge& e : consumerp->outEdges()) {
            if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
            const BtrSimTaskVertex* const wp = e.top()->as<BtrSimTaskVertex>();
            succTail = std::max(succTail, nodeCost(wp) + valOf(m_tailCost, wp));
        }
        if (succTail > m_tailCost[consumerp->color()]) m_tailCost[consumerp->color()] = succTail;
        if (m_headRank[consumerp->color()] + m_tailCost[consumerp->color()] > m_maxCritPath) {
            m_maxCritPath = m_headRank[consumerp->color()] + m_tailCost[consumerp->color()];
        }
        // Always propagate consumerp's updated (nodeCost + tailCost) upstream:
        // absorbing producerp increases consumerp->instrCost() even if succTail is unchanged.
        std::vector<BtrSimTaskVertex*> q{consumerp};
        for (size_t qi = 0; qi < q.size(); ++qi) {
            BtrSimTaskVertex* const vp = q[qi];
            const uint64_t vTotal = nodeCost(vp) + m_tailCost[vp->color()];
            for (V3GraphEdge& e : vp->inEdges()) {
                if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                BtrSimTaskVertex* const up = e.fromp()->as<BtrSimTaskVertex>();
                if (up->color() < m_tailCost.size() && vTotal > m_tailCost[up->color()]) {
                    m_tailCost[up->color()] = vTotal;
                    if (m_headRank[up->color()] + vTotal > m_maxCritPath) {
                        m_maxCritPath = m_headRank[up->color()] + vTotal;
                    }
                    q.push_back(up);
                }
            }
        }
    }
};

// Algorithm 3's inner search: 'for u in RTO: for v in Children(u): ...; candidate = (u,
// v); break'. "RTO" (reverse topological order) is read here per Sec 4's own prose
// ("evaluated in reverse topological order (from leaf nodes towards inputs)... allows
// the compiler to aggressively merge small side-branches first") as leaves/high-depth
// vertices first; "Children(u)" is read as u's direct dataflow *predecessors* (the
// values u depends on), matching the merge formula 'merged_depth = max(u.Depth,
// v.Depth+1)' - only sensible if v (the depth+1 side) is upstream of u. Every direct
// edge in the graph still gets a chance to be merged, just always evaluated from the
// consumer side, once the consumer is visited.
bool tryFindCandidate(const std::vector<BtrSimTaskVertex*>& order, uint32_t globalDepthP,
                      uint32_t maxInstructions, uint64_t critPathBudget, HarnessReach& reach,
                      const CritPathTracker& crit, int& phaseInOut, size_t& cursorInOut,
                      MergeCandidate& outr) {
    auto edgeWordCount = [](const BtrSimTaskEdge* ep) -> uint32_t {
        if (!ep->segments().empty()) {
            uint32_t w = 0;
            for (const BtrSimVarSegment& s : ep->segments()) w += static_cast<uint32_t>(s.wordCount);
            return w;
        }
        return (std::max<uint32_t>(1U, ep->bitWidth()) + 63U) / 64U;
    };
    // W5-2a: Phase 0 absorbs multi-word (>64b) wide edges first across the entire graph so
    // wide VlWide buses collapse inside tasks before narrow 1-bit edges consume max_task_ops;
    // Phase 1 absorbs remaining direct edges, still preferring widest edge per consumer.
    if (phaseInOut == 0 || phaseInOut == 1) {
        const bool wideOnly = (phaseInOut == 0);
        for (size_t idx = cursorInOut; idx < order.size(); ++idx) {
            BtrSimTaskVertex* const consumerp = order[idx];
            if (!consumerp || consumerp->isSynthetic() || consumerp->isArrayBarrier()
                || feedsSink(consumerp)) {
                continue;
            }
            BtrSimTaskVertex* bestProdp = nullptr;
            uint32_t bestWords = 0;
            bool bestSingleOut = false;
            for (V3GraphEdge& edge : consumerp->inEdges()) {
                const BtrSimTaskEdge* const dep = edge.as<BtrSimTaskEdge>();
                if (dep->isCrossCycle()) continue;
                const uint32_t eWords = edgeWordCount(dep);
                if (wideOnly && eWords <= 1U) continue;
                BtrSimTaskVertex* const producerp = edge.fromp()->as<BtrSimTaskVertex>();
                if (producerp->isSynthetic() || producerp->isArrayBarrier()) continue;
                size_t prodOutDeg = 0;
                for (const V3GraphEdge& pe : producerp->outEdges()) {
                    (void)pe;
                    ++prodOutDeg;
                }
                if (producerp->dynArrayVarp() || producerp->writeGuardp()) continue;
                if (consumerp->dynArrayVarp() || consumerp->writeGuardp()) {
                    if (producerp->isRegCommit()) continue;
                    if (prodOutDeg != 1) continue;
                    if (!consumerp->writeGuardp()
                        && (consumerp->isRegCommit() || writesBarrier(consumerp))) {
                        continue;
                    }
                }
                if (producerp->tileId() != consumerp->tileId()) {
                    const int firstWorker = btrsimTileFirstWorker();
                    const bool canMigrateProd
                        = !producerp->dynArrayVarp() && !producerp->writeGuardp()
                          && !producerp->isRegCommit() && !producerp->isIoTask()
                          && !producerp->needsMainTile() && !consumerp->isIoTask()
                          && !consumerp->needsMainTile() && prodOutDeg == 1
                          && producerp->tileId() >= firstWorker
                          && consumerp->tileId() >= firstWorker;
                    if (!canMigrateProd) continue;
                }
                const uint32_t mergedCost = consumerp->instrCost() + producerp->instrCost();
                // W5-2d: Wide multi-word buses (>64b) pay heavy DTT + L1D/L2 spill + WAR
                // overhead when left cut; allow up to 2x maxInstructions (>=256b) or 1.5x
                // (128-192b) in Phase 0 while keeping narrow edges capped at maxInstructions
                // and still strictly honoring critPathBudget and minParallelism.
                const uint32_t effMaxInst
                    = wideOnly
                          ? ((eWords >= 4U) ? (maxInstructions * 2U)
                                            : ((maxInstructions * 3U) / 2U))
                          : maxInstructions;
                if (mergedCost > effMaxInst) continue;
                if (producerp->tileId() != consumerp->tileId() && mergedCost > effMaxInst / 2U) {
                    continue;
                }
                const uint32_t mergedDepth = std::max(consumerp->depth(), producerp->depth() + 1);
                if (mergedDepth > globalDepthP) continue;
                if (crit.wouldExceedBudget(consumerp, producerp, true, critPathBudget)) {
                    continue;
                }
                if (feedsSink(consumerp) || feedsSink(producerp)) continue;
                if (reach.wouldBreakHarness(consumerp, producerp)) continue;
                if (hasLocalVarHazard(consumerp, producerp)) continue;
                if (mergeWouldCreateCycle(consumerp, producerp)) continue;
                const bool singleOut = (prodOutDeg == 1);
                if (!bestProdp || eWords > bestWords
                    || (eWords == bestWords && singleOut && !bestSingleOut)) {
                    bestProdp = producerp;
                    bestWords = eWords;
                    bestSingleOut = singleOut;
                }
            }
            if (bestProdp) {
                outr.consumerp = consumerp;
                outr.producerp = bestProdp;
                cursorInOut = idx;
                return true;
            }
        }
        phaseInOut = wideOnly ? 1 : 2;
        cursorInOut = 0;
        return false;
    }
    auto sharesAnyAstVar = [](const BtrSimTaskVertex* consumerp,
                              const BtrSimTaskVertex* producerp) -> bool {
        auto wordKeyOf = [](const AstVarRef* refp) -> int {
            const AstNode* curp = refp;
            int idxHash = 0;
            bool hasConstSel = false;
            bool hasDynSel = false;
            while (curp->backp()) {
                if (const AstArraySel* const ap = VN_CAST(curp->backp(), ArraySel)) {
                    if (ap->fromp() != curp) break;
                    if (const AstConst* const cp = VN_CAST(ap->bitp(), Const)) {
                        idxHash = idxHash * 131 + (cp->toSInt() + 1);
                        hasConstSel = true;
                    } else {
                        hasDynSel = true;
                    }
                    curp = ap;
                } else if (const AstWordSel* const wp = VN_CAST(curp->backp(), WordSel)) {
                    if (wp->fromp() != curp) break;
                    if (const AstConst* const cp = VN_CAST(wp->bitp(), Const)) {
                        idxHash = idxHash * 131 + (cp->toSInt() + 1);
                        hasConstSel = true;
                    } else {
                        hasDynSel = true;
                    }
                    curp = wp;
                } else if (const AstSel* const sp = VN_CAST(curp->backp(), Sel)) {
                    if (sp->fromp() != curp) break;
                    if (const AstConst* const cp = VN_CAST(sp->lsbp(), Const)) {
                        idxHash = idxHash * 131 + (cp->toSInt() + 1);
                        hasConstSel = true;
                    } else {
                        hasDynSel = true;
                    }
                    curp = sp;
                } else {
                    break;
                }
            }
            return (hasConstSel && !hasDynSel) ? idxHash : -1;
        };
        std::unordered_set<const AstVar*> anyWrittenProd;
        std::set<std::pair<const AstVar*, int>> writtenProd;
        for (AstNode* const origp : producerp->origs()) {
            origp->foreach([&](const AstVarRef* refp) {
                if (!refp->access().isWriteOrRW()) return;
                const int wk = wordKeyOf(refp);
                anyWrittenProd.insert(refp->varp());
                writtenProd.emplace(refp->varp(), wk);
            });
        }
        if (anyWrittenProd.empty()) return false;
        bool conflict = false;
        for (AstNode* const origp : consumerp->origs()) {
            origp->foreach([&](const AstVarRef* refp) {
                if (!anyWrittenProd.count(refp->varp())) return;
                const int wk = wordKeyOf(refp);
                if (wk == -1 || writtenProd.count({refp->varp(), -1})
                    || writtenProd.count({refp->varp(), wk})) {
                    conflict = true;
                }
            });
            if (conflict) return true;
        }
        return false;
    };
    auto canMergeSiblings = [&](BtrSimTaskVertex* consumerp, BtrSimTaskVertex* producerp,
                                bool capOutDegree) -> bool {
        if (consumerp == producerp) return false;
        if (consumerp->depth() != producerp->depth()) return false;
        if (consumerp->isRegCommit() != producerp->isRegCommit()) return false;
        if (consumerp->isSynthetic() || producerp->isSynthetic()) return false;
        if (consumerp->isArrayBarrier() || producerp->isArrayBarrier()) return false;
        if (consumerp->writeGuardp() || producerp->writeGuardp()) return false;
        if (consumerp->dynArrayVarp() || producerp->dynArrayVarp()) return false;
        if (producerp->tileId() != consumerp->tileId()) return false;
        if (consumerp->instrCost() + producerp->instrCost() > maxInstructions) return false;
        if (crit.wouldExceedBudget(consumerp, producerp, false, critPathBudget)) {
            return false;
        }
        if (feedsSink(consumerp) || feedsSink(producerp)) return false;
        const V3GraphVertex* inPreds[8];
        size_t nIn = 0;
        for (const V3GraphEdge& e : consumerp->inEdges()) {
            const V3GraphVertex* const fp = e.fromp();
            bool dup = false;
            for (size_t k = 0; k < nIn; ++k) {
                if (inPreds[k] == fp) { dup = true; break; }
            }
            if (!dup) {
                if (nIn >= 7) return false;
                inPreds[nIn++] = fp;
            }
        }
        for (const V3GraphEdge& e : producerp->inEdges()) {
            const V3GraphVertex* const fp = e.fromp();
            bool dup = false;
            for (size_t k = 0; k < nIn; ++k) {
                if (inPreds[k] == fp) { dup = true; break; }
            }
            if (!dup) {
                if (nIn >= 7) return false;
                inPreds[nIn++] = fp;
            }
        }
        if (capOutDegree) {
            const V3GraphVertex* outSuccs[17];
            size_t nOut = 0;
            for (const V3GraphEdge& e : consumerp->outEdges()) {
                const V3GraphVertex* const tp = e.top();
                bool dup = false;
                for (size_t k = 0; k < nOut; ++k) {
                    if (outSuccs[k] == tp) { dup = true; break; }
                }
                if (!dup) {
                    if (nOut >= 16) return false;
                    outSuccs[nOut++] = tp;
                }
            }
            for (const V3GraphEdge& e : producerp->outEdges()) {
                const V3GraphVertex* const tp = e.top();
                bool dup = false;
                for (size_t k = 0; k < nOut; ++k) {
                    if (outSuccs[k] == tp) { dup = true; break; }
                }
                if (!dup) {
                    if (nOut >= 16) return false;
                    outSuccs[nOut++] = tp;
                }
            }
        }
        if (reach.wouldBreakHarness(consumerp, producerp)) return false;
        if (sharesAnyAstVar(consumerp, producerp) || sharesAnyAstVar(producerp, consumerp)) {
            return false;
        }
        if (hasLocalVarHazard(consumerp, producerp)) return false;
        if (mergeWouldCreateCycle(consumerp, producerp)) return false;
        return true;
    };
    auto canSiblingVertexParticipate = [&](const BtrSimTaskVertex* vp, bool capOutDegree) -> bool {
        if (vp->isSynthetic() || vp->isArrayBarrier() || vp->writeGuardp() || vp->dynArrayVarp()) {
            return false;
        }
        if (vp->instrCost() >= maxInstructions || feedsSink(vp)) return false;
        size_t inDeg = 0;
        for (const V3GraphEdge& e : vp->inEdges()) {
            (void)e;
            if (++inDeg > 7) return false;
        }
        if (capOutDegree) {
            size_t outDeg = 0;
            for (const V3GraphEdge& e : vp->outEdges()) {
                (void)e;
                if (++outDeg > 16) return false;
            }
        }
        return true;
    };
    if (phaseInOut == 2) {
        auto findHubPair = [&](std::vector<BtrSimTaskVertex*>& list, bool capOut) -> bool {
            list.erase(std::remove_if(list.begin(), list.end(),
                                      [&](BtrSimTaskVertex* vp) {
                                          return !canSiblingVertexParticipate(vp, capOut);
                                      }),
                       list.end());
            if (list.size() < 2) return false;
            std::sort(list.begin(), list.end(),
                      [](const BtrSimTaskVertex* a, const BtrSimTaskVertex* b) {
                          if (a->tileId() != b->tileId()) return a->tileId() < b->tileId();
                          if (a->depth() != b->depth()) return a->depth() < b->depth();
                          if (a->isRegCommit() != b->isRegCommit()) {
                              return a->isRegCommit() < b->isRegCommit();
                          }
                          if (a->instrCost() != b->instrCost()) {
                              return a->instrCost() < b->instrCost();
                          }
                          return a->color() < b->color();
                      });
            for (size_t lo = 0; lo < list.size();) {
                size_t hi = lo + 1;
                while (hi < list.size() && list[hi]->tileId() == list[lo]->tileId()
                       && list[hi]->depth() == list[lo]->depth()
                       && list[hi]->isRegCommit() == list[lo]->isRegCommit()) {
                    ++hi;
                }
                for (size_t i = lo; i + 1 < hi; ++i) {
                    if (list[i]->instrCost() + list[i + 1]->instrCost() > maxInstructions) break;
                    size_t checked = 0;
                    for (size_t j = i + 1; j < hi; ++j) {
                        if (list[i]->instrCost() + list[j]->instrCost() > maxInstructions) break;
                        if (++checked > 64) break;
                        if (canMergeSiblings(list[i], list[j], capOut)) {
                            outr.consumerp = list[i];
                            outr.producerp = list[j];
                            return true;
                        }
                    }
                }
                lo = hi;
            }
            return false;
        };
        for (size_t hIdx = cursorInOut; hIdx < order.size(); ++hIdx) {
            BtrSimTaskVertex* const hubp = order[hIdx];
            if (!hubp) continue;
            std::vector<BtrSimTaskVertex*> preds;
            for (V3GraphEdge& e : hubp->inEdges()) preds.push_back(e.fromp()->as<BtrSimTaskVertex>());
            if (findHubPair(preds, false)) {
                cursorInOut = hIdx;
                return true;
            }
            std::vector<BtrSimTaskVertex*> succs;
            for (V3GraphEdge& e : hubp->outEdges()) succs.push_back(e.top()->as<BtrSimTaskVertex>());
            if (findHubPair(succs, true)) {
                cursorInOut = hIdx;
                return true;
            }
        }
        phaseInOut = 3;
        cursorInOut = 0;
        return false;
    }
    for (size_t i = cursorInOut; i < order.size(); ++i) {
        if (!order[i] || !canSiblingVertexParticipate(order[i], true)) continue;
        size_t checked = 0;
        for (size_t j = i + 1;
             j < order.size() && (!order[j] || order[j]->depth() == order[i]->depth()); ++j) {
            if (!order[j]) continue;
            if (++checked > 64) break;
            if (canMergeSiblings(order[i], order[j], true)) {
                outr.consumerp = order[i];
                outr.producerp = order[j];
                cursorInOut = i;
                return true;
            }
        }
    }
    return false;
}

// Duplicated verbatim from V3BtrSimGraph.cpp/V3BtrSimDAllocateArgs.cpp - same convention as
// findMergeableEdge() below (small single-purpose helpers duplicated per file, not
// shared across translation units - see e.g. effectiveSegments()).
int wordsForBits(uint32_t bitWidth) { return static_cast<int>((bitWidth + 63) / 64); }

// Finds an edge from 'fromp' to 'top' with the same isCrossCycle()-ness, if one
// already exists. Mirrors V3BtrSimGraph.cpp's own findMergeableEdge() (same signature,
// same purpose) and V3BtrSimDAllocateArgs.cpp's findEdge() - duplicated locally rather
// than shared across translation units, matching this codebase's existing convention
// for small single-purpose graph-query helpers (see e.g. effectiveSegments()/
// sliceSegments(), deliberately duplicated between V3BtrSimDAllocateArgs.cpp and
// V3BtrSimDEmitTask.cpp). Used by rewireEdgeOnto() below.
BtrSimTaskEdge* findMergeableEdge(BtrSimTaskVertex* fromp, BtrSimTaskVertex* top, bool isCrossCycle) {
    for (V3GraphEdge& edge : fromp->outEdges()) {
        BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
        if (edge.top() == top && dedgep->isCrossCycle() == isCrossCycle) return dedgep;
    }
    return nullptr;
}

// Rewires 'edgep' (one of producerp's own edges, about to be absorbed) so it
// originates/terminates at 'newFromp'/'newTop' instead - merging into an edge that
// already connects that exact pair (same isCrossCycle()-ness), if one exists, rather
// than leaving two parallel edges to the same target. This is the same "one edge per
// producer/consumer pair" invariant V3BtrSimGraph.cpp's own addOrMergeDataEdge()
// establishes at edge-creation time (Phase 1) - the corresponding fixup for the one
// place *after* Phase 1 that can still introduce a producer/consumer pair's second
// edge: absorbing producerp into consumerp can create a "diamond" - producerp and
// consumerp both already had their own separate edge to some common third vertex X
// (a real, common shape, not hypothetical - see mergeWouldCreateCycle()'s own diamond
// example above, which is exactly this shape one edge earlier in the chain) - without
// this, that edge to X would end up duplicated rather than merged once producerp's
// copy gets rewired onto consumerp.
void rewireEdgeOnto(BtrSimTaskGraph& graph, BtrSimTaskEdge* edgep, BtrSimTaskVertex* newFromp,
                    BtrSimTaskVertex* newTop) {
    BtrSimTaskEdge* const existingp = findMergeableEdge(newFromp, newTop, edgep->isCrossCycle());
    if (existingp) {
        std::vector<BtrSimVarSegment> segs = existingp->segments();
        if (segs.empty() && existingp->bitWidth() > 0) {
            segs.push_back(BtrSimVarSegment{existingp->var(), existingp->wordOffset(),
                                          wordsForBits(existingp->bitWidth())});
        }
        std::vector<BtrSimVarSegment> addSegs = edgep->segments();
        if (addSegs.empty() && edgep->bitWidth() > 0) {
            addSegs.push_back(BtrSimVarSegment{edgep->var(), edgep->wordOffset(),
                                             wordsForBits(edgep->bitWidth())});
        }
        uint32_t addedBits = 0;
        for (const BtrSimVarSegment& addSeg : addSegs) {
            for (int w = 0; w < addSeg.wordCount; ++w) {
                const int wOff = addSeg.wordOffset + w;
                bool present = false;
                for (const BtrSimVarSegment& exSeg : segs) {
                    if (exSeg.varp == addSeg.varp && wOff >= exSeg.wordOffset
                        && wOff < exSeg.wordOffset + exSeg.wordCount) {
                        present = true;
                        break;
                    }
                }
                if (present) continue;
                if (!segs.empty() && segs.back().varp == addSeg.varp
                    && segs.back().wordOffset + segs.back().wordCount == wOff) {
                    segs.back().wordCount += 1;
                } else {
                    segs.push_back(BtrSimVarSegment{addSeg.varp, wOff, 1});
                }
                const uint32_t vBits = addSeg.varp ? static_cast<uint32_t>(addSeg.varp->width()) : 64U;
                const uint32_t rem = vBits > static_cast<uint32_t>(wOff * 64)
                                         ? vBits - static_cast<uint32_t>(wOff * 64)
                                         : 64U;
                addedBits += std::min(64U, rem);
            }
        }
        if (!segs.empty()) existingp->setSegments(std::move(segs));
        existingp->bitWidth(existingp->bitWidth() + addedBits);
    } else {
        BtrSimTaskEdge* const newp
            = new BtrSimTaskEdge{&graph, newFromp, newTop, edgep->bitWidth(), edgep->isCrossCycle()};
        newp->setVar(edgep->var(), edgep->wordOffset());
        // Threaded through unchanged, exactly like bitWidth()/isCrossCycle() already
        // are just above - without this, a multi-segment edge created by
        // V3BtrSimGraph.cpp's addOrMergeDataEdge() (Phase 1) would silently revert to
        // its stale, single-word var()/wordOffset() view the moment either of its
        // endpoints gets coarsened, losing every word but its first.
        newp->setSegments(edgep->segments());
    }
    edgep->unlinkDelete();
}

// Executes one merge: absorbs producerp into consumerp (there is a direct edge, or
// possibly several parallel ones, from producerp to consumerp - consumerp keeps its
// identity so nothing else referencing it needs updating), rewires every other edge
// touching producerp onto consumerp, and removes producerp from the graph. Callers must
// have already checked mergeWouldCreateCycle().
void mergeInto(BtrSimTaskGraph& graph, BtrSimTaskVertex* consumerp, BtrSimTaskVertex* producerp) {
    UINFO(6, "mergeInto consumer=" << consumerp->name() << " producer=" << producerp->name());
    std::vector<BtrSimTaskEdge*> outEdges;
    for (V3GraphEdge& edge : producerp->outEdges()) outEdges.push_back(edge.as<BtrSimTaskEdge>());
    std::vector<BtrSimTaskEdge*> inEdges;
    for (V3GraphEdge& edge : producerp->inEdges()) {
        if (edge.fromp() != producerp) inEdges.push_back(edge.as<BtrSimTaskEdge>());
    }

    consumerp->absorbAsProducer(producerp);

    for (BtrSimTaskEdge* const edgep : outEdges) {
        if (edgep->top() == producerp) {
            rewireEdgeOnto(graph, edgep, consumerp, consumerp);
        } else if (edgep->top() == consumerp && !edgep->isCrossCycle()) {
            edgep->unlinkDelete();  // The contracted producer->consumer edge itself
        } else {
            rewireEdgeOnto(graph, edgep, consumerp, edgep->top()->as<BtrSimTaskVertex>());
        }
    }
    for (BtrSimTaskEdge* const edgep : inEdges) {
        rewireEdgeOnto(graph, edgep, edgep->fromp()->as<BtrSimTaskVertex>(), consumerp);
    }
    producerp->unlinkDelete(&graph);
}

// Why coarsening stopped, measured ONCE at the fixpoint rather than counted during the
// search. The search returns on its first viable candidate, so counting rejections as it
// goes would report whatever the scan order happened to trip over, and would count the same
// blocked pair once per round. A single pass over the final graph asking "for every edge that
// could have been contracted, what forbids it" is order-independent and answers the question
// that actually matters: whether more coarsening is available at all, and if so what to
// relax. Coarsening is the root lever on this backend's cost - every merge removes a task AND
// its edges, and edges are what drive the fan-tree and DTT scaffolding that Phase 4 adds.
//
// Reported, not acted on: maxInstructions (--btrsim-max-task-ops) and minParallelism
// (--btrsim-min-parallelism) reflect the target L1I RTB prefetch window and parallelism
// budget, so cap-bound edges are diagnostic telemetry rather than missed contractions.
void reportCoarsenBlockers(BtrSimTaskGraph& graph, uint32_t globalDepthP, uint64_t totalWork,
                           uint64_t finalCritPath, uint32_t maxInstructions,
                           uint32_t minParallelism) {
    int crossCycle = 0, synthetic = 0, guarded = 0, crossTile = 0, costCap = 0, depthCap = 0,
        wouldCycle = 0, feedsSinkCount = 0, mergeable = 0;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const consumerp = vtx.as<BtrSimTaskVertex>();
        for (V3GraphEdge& edge : consumerp->inEdges()) {
            BtrSimTaskVertex* const producerp = edge.fromp()->as<BtrSimTaskVertex>();
            // Same order as tryFindCandidate()'s own constraint sequence, so each edge is
            // attributed to the FIRST thing that forbids it - the one that would have to be
            // relaxed first for this merge to become available.
            size_t prodOutDeg = 0;
            for (const V3GraphEdge& pe : producerp->outEdges()) {
                (void)pe;
                ++prodOutDeg;
            }
            bool dynBlocked = false;
            if (producerp->dynArrayVarp() || consumerp->dynArrayVarp()
                || producerp->writeGuardp() || consumerp->writeGuardp()) {
                if (producerp->dynArrayVarp() && consumerp->dynArrayVarp()) {
                    if (producerp->dynArrayVarp() != consumerp->dynArrayVarp()
                        || writesBarrier(producerp) != writesBarrier(consumerp)
                        || producerp->isRegCommit() != consumerp->isRegCommit()) {
                        dynBlocked = true;
                    }
                } else if (!producerp->dynArrayVarp() && consumerp->dynArrayVarp()) {
                    if (producerp->isRegCommit() || producerp->writeGuardp() || prodOutDeg != 1) {
                        dynBlocked = true;
                    }
                } else {
                    dynBlocked = true;
                }
            }
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) {
                ++crossCycle;
            } else if (consumerp->isSynthetic() || producerp->isSynthetic()) {
                ++synthetic;
            } else if (dynBlocked) {
                ++guarded;
            } else if (producerp->tileId() != consumerp->tileId()) {
                ++crossTile;
            } else if (consumerp->instrCost() + producerp->instrCost() > maxInstructions) {
                ++costCap;
            } else if (std::max(consumerp->depth(), producerp->depth() + 1) > globalDepthP) {
                ++depthCap;
            } else if (mergeWouldCreateCycle(consumerp, producerp)
                       || hasLocalVarHazard(consumerp, producerp)) {
                ++wouldCycle;
            } else if (feedsSink(consumerp) || feedsSink(producerp)) {
                ++feedsSinkCount;
            } else {
                ++mergeable;
            }
        }
    }
    const uint64_t effParallelism = finalCritPath ? (totalWork / finalCritPath) : 0ULL;
    const bool parallelismFloorHit = finalCritPath && effParallelism <= minParallelism;
    std::cout << "- ButterSim Coarsen blockers: mergeable_left=" << mergeable
              << " cost_cap=" << costCap << " cross_cycle=" << crossCycle
              << " synthetic=" << synthetic << " guarded_or_dynarray=" << guarded
              << " cross_tile=" << crossTile << " depth_cap=" << depthCap
              << " would_cycle=" << wouldCycle << " feeds_sink=" << feedsSinkCount
              << " max_task_ops=" << maxInstructions
              << " parallelism_floor_hit=" << (parallelismFloorHit ? 1 : 0)
              << " parallelism=" << effParallelism << std::endl;
}

}  // namespace

void V3BtrSimDCoarsen::coarsen(BtrSimTaskGraph& graph) {
    HarnessReach reach;
    CritPathTracker crit;
    const uint64_t totalWork = graph.totalCost();
    const uint32_t minParallelism
        = static_cast<uint32_t>(std::max(1, v3Global.opt.btrsimMinParallelism()));
    const uint32_t optMaxTaskOps = static_cast<uint32_t>(v3Global.opt.btrsimMaxTaskOps());
    const uint32_t maxInstructions
        = (optMaxTaskOps > 0)
              ? optMaxTaskOps
              : std::max(kMaxInstructions, static_cast<uint32_t>(totalWork / minParallelism));
    uint32_t globalDepthP = graph.computeHopDepths();
    if (globalDepthP > 0) {
        reach.recompute(graph);
        const uint64_t initialCritPath = crit.recompute(graph);
        const uint64_t tightBudget
            = initialCritPath + std::max<uint64_t>(16ULL, initialCritPath / 20ULL);
        // W5-1d (Brent's Theorem): When a manycore DAG is strongly work-bound
        // (parallelism >> minParallelism), allow coarsening up to parallelism >= 1.5*minP
        // (critPath <= totalWork / (1.5 * minP)) so fixing fake AstCond costs does not starve
        // coarsening; when crit-path-bound (parallelism <= 1.5*minP), keep strict tightBudget (+5%).
        const uint64_t workBoundBudget
            = (minParallelism > 0)
                  ? (totalWork * 2ULL) / (static_cast<uint64_t>(minParallelism) * 3ULL)
                  : 0ULL;
        const uint64_t critPathBudget = std::max(tightBudget, workBoundBudget);
        std::vector<BtrSimTaskVertex*> order;
        std::unordered_map<const BtrSimTaskVertex*, size_t> orderIdxOf;
        const auto rebuildOrder = [&]() {
            order.clear();
            orderIdxOf.clear();
            for (V3GraphVertex& vtx : graph.vertices()) order.push_back(vtx.as<BtrSimTaskVertex>());
            std::stable_sort(order.begin(), order.end(),
                             [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                                 if (ap->depth() != bp->depth()) return ap->depth() > bp->depth();
                                 if (ap->tileId() != bp->tileId()) return ap->tileId() < bp->tileId();
                                 if (ap->isRegCommit() != bp->isRegCommit()) {
                                     return ap->isRegCommit() < bp->isRegCommit();
                                 }
                                 return ap->instrCost() < bp->instrCost();
                             });
            for (size_t idx = 0; idx < order.size(); ++idx) orderIdxOf[order[idx]] = idx;
        };
        rebuildOrder();
        int phase = 0;
        size_t cursor = 0;
        bool mergedInSweep = false;
        std::vector<BtrSimTaskVertex*> depthQ;
        while (globalDepthP > 0) {
            const int prevPhase = phase;
            MergeCandidate candidate;
            if (!tryFindCandidate(order, globalDepthP, maxInstructions, critPathBudget, reach, crit,
                                  phase, cursor, candidate)) {
                if (phase != prevPhase) {
                    globalDepthP = graph.computeHopDepths();
                    const uint64_t prevTracked = crit.maxCritPath();
                    const uint64_t recomp = crit.recompute(graph);
                    UASSERT(recomp <= prevTracked,
                            "ButterSim Coarsen: CritPathTracker underestimated critical path ("
                                << recomp << " > " << prevTracked << ")");
                    rebuildOrder();
                    continue;
                }
                if (mergedInSweep) {
                    mergedInSweep = false;
                    phase = 0;
                    cursor = 0;
                    globalDepthP = graph.computeHopDepths();
                    const uint64_t prevTracked = crit.maxCritPath();
                    const uint64_t recomp = crit.recompute(graph);
                    UASSERT(recomp <= prevTracked,
                            "ButterSim Coarsen: CritPathTracker underestimated critical path ("
                                << recomp << " > " << prevTracked << ")");
                    rebuildOrder();
                    continue;
                }
                break;
            }
            mergedInSweep = true;
            const auto oIt = orderIdxOf.find(candidate.producerp);
            if (oIt != orderIdxOf.end()) {
                order[oIt->second] = nullptr;
                orderIdxOf.erase(oIt);
            }
            const uint32_t prodColor = candidate.producerp->color();
            mergeInto(graph, candidate.consumerp, candidate.producerp);
            reach.onMerge(candidate.consumerp, prodColor);
            crit.onMerge(candidate.consumerp);
            uint32_t newConsDepth = candidate.consumerp->depth();
            for (const V3GraphEdge& e : candidate.consumerp->inEdges()) {
                if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                const BtrSimTaskVertex* const inp = e.fromp()->as<BtrSimTaskVertex>();
                if (inp->depth() + 1 > newConsDepth) newConsDepth = inp->depth() + 1;
            }
            candidate.consumerp->depth(newConsDepth);
            globalDepthP = std::max(globalDepthP, newConsDepth);
            depthQ.clear();
            depthQ.push_back(candidate.consumerp);
            for (size_t qi = 0; qi < depthQ.size(); ++qi) {
                BtrSimTaskVertex* const up = depthQ[qi];
                for (const V3GraphEdge& e : up->outEdges()) {
                    if (e.as<BtrSimTaskEdge>()->isCrossCycle()) continue;
                    BtrSimTaskVertex* const vp = e.top()->as<BtrSimTaskVertex>();
                    if (vp->depth() < up->depth() + 1) {
                        vp->depth(up->depth() + 1);
                        globalDepthP = std::max(globalDepthP, vp->depth());
                        depthQ.push_back(vp);
                    }
                }
            }
        }
    }
    const uint32_t finalDepthP = graph.computeHopDepths();
    const uint64_t finalCritPath = graph.computeCriticalPath();
    reportCoarsenBlockers(graph, finalDepthP, graph.totalCost(), finalCritPath, maxInstructions,
                          minParallelism);
}
