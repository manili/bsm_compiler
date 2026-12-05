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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3BtrSimGraph.h"

#include "V3InstrCount.h"

#include <algorithm>
#include <climits>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS)
// - toggle with '--debugi-V3BtrSimGraph N' (space-separated value). Permanent, not
// throwaway - see the matching comment in V3BtrSimDAllocateArgs.cpp for why.
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================
// BtrSimTaskEdge

string BtrSimTaskEdge::dotLabel() const {
    std::ostringstream out;
    bool any = false;
    // Which RTL variable this edge carries. Not cosmetic: without it a dump shows the shape of
    // the dataflow but not WHAT flows, so tracing "where did this signal get one cycle late"
    // means cross-referencing the generated C++ by hand. With it, a script over the dump can
    // check that every path delivering one variable to one consumer agrees on how many cycle
    // boundaries it crosses - which is the check that finds a relay-latency bug directly.
    if (m_var) {
        out << "var " << m_var->prettyName();
        if (m_wordOffset != 0) out << "[w" << m_wordOffset << "]";
        any = true;
    }
    if (m_bitWidth > 0) {
        if (any) out << " | ";
        out << m_bitWidth << "b";
        any = true;
    }
    if (m_argSlotCount > 0) {
        if (any) out << " | ";
        out << "arg" << m_argSlot << "+" << m_argSlotCount;
        any = true;
    }
    if (m_memWordCount > 0) {
        if (any) out << " | ";
        out << "mem" << m_memOffset << "+" << m_memWordCount;
        any = true;
    }
    if (m_segments.size() > 1) {
        if (any) out << " | ";
        out << m_segments.size() << "segs";
        any = true;
    }
    if (m_tsOffset != 0 || m_needsBootstrap) {
        if (any) out << " | ";
        out << "+" << m_tsOffset;
        if (m_needsBootstrap) out << " BOOT";
        any = true;
    }
    // The sync bit Phase 4 gave a payload-free edge. Only for payload-free edges: one that
    // carries argument registers already shows them as "argN+K" above, and btrsimParentBitsText()
    // would just spell the same slots out again. Nothing is printed before Phase 4 has run
    // (parentBit() is still -1), which is honest - the bit genuinely does not exist yet - and it
    // keeps the earlier dumps byte-identical to what they were.
    if (m_argSlotCount == 0 && m_parentBit >= 0) {
        if (any) out << " | ";
        out << btrsimParentBitsText(this);
        any = true;
    }
    return out.str();
}

//=============================================================================
// BtrSimTaskVertex

uint32_t BtrSimTaskVertex::s_nextId = 0;

string BtrSimTaskVertex::name() const {
    std::ostringstream out;
    if (isSynthetic()) {
        out << m_syntheticLabel;
    } else {
        out << origp()->typeName() << " | " << origp()->fileline()->ascii();
        if (m_origs.size() > 1) out << " | x" << m_origs.size();
    }
    out << " | cost " << m_instrCost << " | depth " << m_depth;
    if (m_tileId >= 0) out << " | tile " << m_tileId;
    if (m_isRegCommit) out << " | REG";
    if (m_isIoTask) out << " | IO";
    if (m_needsMainTile) out << " | MAIN";
    return out.str();
}

//=============================================================================
// BtrSimTaskGraph

uint64_t BtrSimTaskGraph::totalCost() const {
    uint64_t total = 0;
    for (const V3GraphVertex& vtx : vertices()) total += vtx.as<BtrSimTaskVertex>()->instrCost();
    return total;
}

uint64_t BtrSimTaskGraph::criticalPathCost() const {
    uint64_t maxRank = 0;
    for (const V3GraphVertex& vtx : vertices()) {
        if (vtx.rank() > maxRank) maxRank = vtx.rank();
    }
    return maxRank;
}

namespace {
// Excludes cross-cycle edges from rank()'s own traversal - see computeHopDepths()'s
// matching comment for why this is required, not optional. A cross-cycle edge
// (isCrossCycle()==true - a register commit, or after V3BtrSimDAllocateArgs has run, a
// WAR edge too) represents a value arriving from a *previous* cycle's commit, not a
// same-instant dependency - it structurally cannot participate in a real
// combinational cycle, but rank()'s own default edge-follow function
// (followAlwaysTrue) doesn't know that, and V3Graph's underlying cycle-detection is
// generic graph topology only, with no awareness of ButterSim's own cross-cycle metadata.
// Found via a real, confirmed internal error ("Loops detected in graph"), not
// guessed: a dynamic array read via its own value into its own later write - e.g. a
// register file reading rs1/rs2 combinationally, computing an ALU result, and
// writing it back on the next clock edge (tests/rv32i/rv32i.v's own regs[] - the first
// design in this project actually shaped this way; neither tests/gatedreg/gatedreg.v nor
// tests/regfile/regfile.v happens to feed a read back into that same array's own write).
// Since the array's read edge (barrier -> reader) is genuinely cross-cycle (the
// barrier's own crossCycle flag is set from btrsimClockedState(), same as an ordinary
// register commit), excluding it here removes the spurious cycle without weakening
// same-cycle acyclicity checking anywhere else - this is purely a diagnostic-stats
// computation (V3EmitBtrSim.cpp's own summary line), not load-bearing for correctness,
// but it must not crash on any valid per-cycle dataflow graph, cross-cycle feedback
// included.
bool followNonCrossCycle(const V3GraphEdge* edgep) {
    return !edgep->as<BtrSimTaskEdge>()->isCrossCycle();
}
}  // namespace

uint64_t BtrSimTaskGraph::computeCriticalPath() {
    rank(&followNonCrossCycle);  // Uses BtrSimTaskVertex::rankAdder(), so cost-weighted
    return criticalPathCost();
}

uint32_t BtrSimTaskGraph::computeHopDepths() {
    // Kahn's-algorithm topological sweep with longest-path relaxation (unit edge
    // weight): each vertex's depth is finalized only once every predecessor's is,
    // and every successor is relaxed to max(current, predecessor's depth + 1) as
    // each vertex is processed - standard longest-path-via-topological-order.
    //
    // Cross-cycle edges (isCrossCycle()==true - register commits, and after
    // V3BtrSimDAllocateArgs has run, WAR edges too) are skipped entirely here, both in
    // the in-degree count below and in the relaxation loop - see the doc comment on
    // this method in V3BtrSimGraph.h for why this isn't optional.
    std::vector<BtrSimTaskVertex*> ready;
    size_t totalVertices = 0;
    for (V3GraphVertex& vtx : vertices()) {
        ++totalVertices;
        uint32_t inCount = 0;
        for (V3GraphEdge& edge : vtx.inEdges()) {
            if (!edge.as<BtrSimTaskEdge>()->isCrossCycle()) ++inCount;
        }
        BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        dvtxp->depth(0);
        dvtxp->user(inCount);
        if (inCount == 0) ready.push_back(dvtxp);
    }

    uint32_t maxDepth = 0;
    for (size_t qi = 0; qi < ready.size(); ++qi) {
        BtrSimTaskVertex* const vp = ready[qi];
        for (V3GraphEdge& edge : vp->outEdges()) {
            BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->isCrossCycle()) continue;
            BtrSimTaskVertex* const top = edge.top()->as<BtrSimTaskVertex>();
            const uint32_t candidate = vp->depth() + 1;
            if (candidate > top->depth()) top->depth(candidate);
            if (candidate > maxDepth) maxDepth = candidate;
            const uint32_t rem = top->user() - 1;
            top->user(rem);
            if (rem == 0) ready.push_back(top);
        }
    }
    UASSERT(ready.size() == totalVertices,
            "ButterSim backend: task graph has a cycle - not a valid per-cycle dataflow DAG");
    return maxDepth;
}

//=============================================================================
// Builder

namespace {

// True if 'nodep' is a construct ButterSim must pin to TILE_MAIN (I/O, cannot be
// meaningfully partitioned/replicated across tiles). Checked directly on
// AstNodeCCall targets for DPI, and via foreach() for everything else.
bool isDpiCall(const AstNodeCCall* callp) {
    const AstCFunc* const funcp = callp->funcp();
    return funcp->dpiImportPrototype() || funcp->dpiImportWrapper() || funcp->dpiExportImpl();
}

bool isIoNode(const AstNode* nodep) {
    return VN_IS(nodep, Display) || VN_IS(nodep, Finish) || VN_IS(nodep, Stop)
           || VN_IS(nodep, FOpen) || VN_IS(nodep, FOpenMcd) || VN_IS(nodep, FClose)
           || VN_IS(nodep, FFlush) || VN_IS(nodep, FScanF) || VN_IS(nodep, SScanF)
           || VN_IS(nodep, SFormat) || VN_IS(nodep, PrintTimeScale) || VN_IS(nodep, DumpCtl)
           // File-cursor ops isIoNode() originally missed (found while building the
           // 3-tile-type model's needsMainTile() check, same category as the file ops
           // already listed above, not specific to that new feature).
           || VN_IS(nodep, FRead) || VN_IS(nodep, FRewind) || VN_IS(nodep, FSeek)
           || VN_IS(nodep, FTell) || VN_IS(nodep, FGetS) || VN_IS(nodep, FUngetC)
           || VN_IS(nodep, FGetC) || VN_IS(nodep, ReadMem);
}

// True if 'dtypep' (after skipping any AstRefDType/typedef indirection) is one of
// Verilator's non-synthesizable dtype categories - exactly the set V3AstNodes.cpp's
// own cTypeRecurse() (the function deciding what C++ type any dtype renders as, used
// identically by normal --cc output and ButterSim alike) already treats as needing
// something other than a plain integer C++ type: a dynamic, heap-shaped container
// (VlAssocArray/VlQueue/etc.), a class/interface handle (pointer-shaped, needs a heap
// and vtable-ish dispatch), or - within a plain packed/unpacked scalar - a char/scope
// pointer, a real/shortreal ('double'), a SystemVerilog 'string', or an event. The
// same reasoning applies uniformly to a plain RV64IM integer datapath as it does to
// cTypeRecurse()'s own C++ rendering: none of these have a fixed-size, purely-integer
// hardware representation. Deliberately does not check the scheduler-internal marker
// dtypes cTypeRecurse() also handles (isMTaskState()/isDelayScheduler()/
// isTriggerScheduler()/isDynamicTriggerScheduler()/isForkSync()/isProcessRef()/
// isRandomGenerator()/isStdRandomGenerator()) - these are Verilator-internal
// scheduling-support types that should never legitimately appear on a variable this
// pass's own per-cycle-logic walk reaches in the first place (the same category the
// trigger-vector scaffolding checks near the top of this file already exclude from
// being walked into at all as real dataflow).
bool dtypeNeedsMainTile(AstNodeDType* dtypep) {
    if (!dtypep) return false;
    dtypep = dtypep->skipRefp();
    if (VN_IS(dtypep, AssocArrayDType) || VN_IS(dtypep, WildcardArrayDType)
        || VN_IS(dtypep, DynArrayDType) || VN_IS(dtypep, QueueDType)
        || VN_IS(dtypep, SampleQueueDType) || VN_IS(dtypep, ClosurePoolDType)
        || VN_IS(dtypep, ClassRefDType) || VN_IS(dtypep, IfaceRefDType)) {
        return true;
    }
    const AstBasicDType* const bdtypep = dtypep->basicp();
    if (!bdtypep) return false;
    return bdtypep->keyword() == VBasicDTypeKwd::CHARPTR
           || bdtypep->keyword() == VBasicDTypeKwd::SCOPEPTR || bdtypep->keyword().isDouble()
           || bdtypep->keyword().isString() || bdtypep->isEvent()
           || bdtypep->isNbaGenericQueue();
}

// True if 'nodep' is a non-synthesizable *operation* (as opposed to dtype - see
// dtypeNeedsMainTile() just above): a PRNG call with no RTL-hardware equivalent
// ($random/$urandom_range), a simulation-time read with no ButterSim-hardware analogue
// ($time/$realtime - ButterSim's own 'ts' is a compiler-managed task timestamp, not a
// readable register), or any node Verilator itself already tags isTimingControl()
// (a real, existing Verilator predicate - src/V3Ast.h - for a delay/event-control/
// wait/fork construct requiring explicit event-driven simulation time, not a
// synthesizable clocked/comb datapath).
bool needsMainTileNode(const AstNode* nodep) {
    return VN_IS(nodep, Rand) || VN_IS(nodep, URandomRange) || VN_IS(nodep, Time)
           || VN_IS(nodep, TimeD) || nodep->isTimingControl();
}

// Element-index key for a dynamic-array access whose index is NOT a compile-time constant -
// see BtrSimGraphBuilder::m_dynArrayOrderOf. Deliberately a value no real key can take:
// resolveStmtDependencies()'s own resolvedOfRef stores elemIndex*elemWords, which is >= 0.
constexpr int kDynArrayUnknownIdx = -1;

// Dynamic-array index aliasing contract enforced by DynArrayOrder in O(1) per access:
// an unknown runtime index (kDynArrayUnknownIdx) may alias any element, whereas two
// compile-time constant element indices alias iff they name the exact same element
// offset. Distinct symbolic expressions (e.g. 'i' and 'i+1') are both treated as
// kDynArrayUnknownIdx and conservatively ordered through the array's barrier maps
// without attempting symbolic affine dependence analysis on arbitrary RTL expressions.
// See BtrSimGraphBuilder::DynArrayOrder for the per-index / unknown-index state maps.
//

// True if 'name' is one of V3SchedTrigger.cpp's own internal trigger-vector support
// functions (computing/checking/clearing/dumping the software "did this region's
// sensitivity condition fire" bits the *stock* scheduler uses to decide whether to run
// a region) rather than real RTL dataflow - found via a real crash (not anticipated
// when Phase 1 was first written and verified): ButterSim's task firing is entirely
// dataflow/argument-driven (this file's own visitStmtList() doc comment already notes
// this for AstIf's own condition), so this machinery must not be walked into at all,
// exactly like an AstIf's condition itself is already dropped rather than turned into
// a graph dependency. One of these functions' real body turned out to contain a real,
// non-constant-indexed loop over the (internal, compiler-synthesized) trigger-vector
// variable. Matched by
// name prefix, mirroring findPhaseRoots()'s own '_eval_phase__'-prefix convention -
// these are Verilator's own fixed, documented naming scheme (see V3SchedTrigger.cpp /
// V3SchedUtil.cpp's makeSubFunction() call sites), not something RTL-derived code
// could ever collide with.
bool isTriggerSchedFuncName(const string& name) {
    static const char* const kPrefixes[]
        = {"_trigger_anySet__",    "_trigger_clear__",     "_trigger_orInto__",
           "_eval_triggers_vec__", "_eval_triggers_ext__", "_dump_triggers__",
           "_eval_dump_triggers__"};
    for (const char* const prefix : kPrefixes) {
        if (name.rfind(prefix, 0) == 0) return true;
    }
    return false;
}

bool isTriggerSchedFunc(const AstCFunc* funcp) { return isTriggerSchedFuncName(funcp->name()); }

// True if 'scopep' is the AstCLocalScope V3InlineCFuncs.cpp (a *stock* pass that
// already ran before ButterSim's own insertion point) wrapped around an already-inlined
// call to one of isTriggerSchedFuncName()'s functions - by the time this pass walks
// the AST, such a call is no longer a real AstNodeCCall at all (tryInlineCall() below
// would never see it), just an AstCLocalScope holding the callee's spliced-in body -
// V3InlineCFuncs.cpp's own, fixed convention is to make that scope's first statement
// exactly 'AstComment{"Inlined CFunc: " + calleeName}', which is what this checks.
bool isInlinedTriggerSchedScope(const AstCLocalScope* scopep) {
    const AstComment* const commentp = VN_CAST(scopep->stmtsp(), Comment);
    if (!commentp) return false;
    const string kPrefix = "Inlined CFunc: ";
    const string& text = commentp->name();
    if (text.rfind(kPrefix, 0) != 0) return false;
    return isTriggerSchedFuncName(text.substr(kPrefix.size()));
}

// True if 'stmtp' calls one of isTriggerSchedFuncName()'s functions *anywhere* within
// it, not just as its own top-level statement - e.g. as a subexpression of a
// containing assignment, '__VicoExecute = _trigger_anySet__ico(__VicoTriggered)'.
// tryInlineCall() below only ever sees a call that *is* the whole statement (a bare or
// AstStmtExpr-wrapped AstNodeCCall); this catches the case (found via a real crash)
// where the call's return value instead feeds a containing expression - the whole
// statement is still just scheduler scaffolding, not real dataflow, regardless of
// which shape the call itself takes.
bool callsTriggerSchedFunc(AstNode* stmtp) {
    bool found = false;
    stmtp->foreach([&](const AstNodeCCall* callp) {
        if (isTriggerSchedFunc(callp->funcp())) found = true;
    });
    return found;
}

// True if 'varp' is one of Verilator's own per-phase scheduling-state variables -
// '__V<phase>Execute' (a plain bool, "did anything in this phase need to run") or
// '__V<phase>Triggered' (the trigger-vector V3SchedTrigger.cpp's own createTemp()
// calls build, cited in isTriggerSchedFuncName()'s own comment above - 'name' there
// is the phase tag, e.g. "nba"/"ico"/"act"). Both are Verilator's own fixed,
// documented naming scheme (V3Sched.cpp's own varPrefix + "Execute" construction;
// V3SchedTrigger.cpp's own "__V" + name + "Triggered" construction) - never
// something RTL-derived code could collide with, exactly like
// isTriggerSchedFuncName()'s own naming precedent.
bool isSchedulingFlagVar(const AstVar* varp) {
    const string& name = varp->name();
    if (name.rfind("__V", 0) != 0) return false;
    return VString::endsWith(name, "Execute") || VString::endsWith(name, "Triggered");
}

// True if 'stmtp' is an assignment whose LHS target is a Verilator scheduling-flag
// variable (e.g. '__VicoTriggered[0] = firstIteration;' or '__VnbaExecute = ...;').
// Verilator 5.055's VEval region entry points emit such direct trigger-flag writes at
// the top of '_eval_ico' / '_eval_act' / '_eval_nba' outside trigger helper calls.
bool writesSchedulingFlagVar(const AstNode* stmtp) {
    const AstNodeAssign* const ap = VN_CAST(stmtp, NodeAssign);
    if (!ap) return false;
    const AstNode* lhsp = ap->lhsp();
    while (lhsp) {
        if (const AstVarRef* const refp = VN_CAST(lhsp, VarRef)) {
            return refp->varp() && isSchedulingFlagVar(refp->varp());
        }
        if (const AstArraySel* const selp = VN_CAST(lhsp, ArraySel)) {
            lhsp = selp->fromp();
        } else if (const AstWordSel* const wselp = VN_CAST(lhsp, WordSel)) {
            lhsp = wselp->fromp();
        } else if (const AstSel* const bselp = VN_CAST(lhsp, Sel)) {
            lhsp = bselp->fromp();
        } else if (const AstSelBit* const sbp = VN_CAST(lhsp, SelBit)) {
            lhsp = sbp->fromp();
        } else {
            break;
        }
    }
    return false;
}

// True if every AstVarRef within 'condp' references a scheduling-flag variable
// (isSchedulingFlagVar()'s own comment) - i.e. this condition is entirely built
// from Verilator's own scheduling bookkeeping, not any real RTL signal. Found via
// a real, confirmed bug, not guessed: every '_eval_phase__<tag>' function's own
// body is wrapped in exactly this shape ('if (__V<tag>Execute) { if (<trigger-
// check, itself only referencing __V<tag>Triggered>) { <the real per-cycle logic
// this pass actually cares about> } }'), confirmed via a direct trace showing
// combinedGuard() being called with condp='VARREF __VnbaExecute' and (one level
// deeper) condp='AND' referencing only __VnbaTriggered - and since visitStmt()'s
// own AstIf handling now combines every enclosing level's own condition into
// outerGuardp (this session's own new capability, needed for a real, multi-level
// RTL guard like tests/cache/cache.v's 'if (wen) begin if (hit) ... end'), the *same*
// mechanism was, before this check existed, also combining these two purely-
// internal scheduling conditions into every real guarded write's own condition -
// producing a guard that (correctly, if uselessly) depends on __VnbaExecute/
// __VnbaTriggered, which no hand-written harness could ever know to drive,
// silently deadlocking the whole design (confirmed via a real, reproducible
// hang on tests/gatedreg/gatedreg.v, this project's own simplest write-enable-gated
// design, once its own generated __VnbaExecute-fed EXTERN was traced back to a
// never-satisfied push_args argument). Used to make an AstIf whose condition is
// exactly this shape transparent to combinedGuard() entirely (outerGuardp passes
// through unchanged, as if this level didn't exist for guard-combining purposes)
// while still recursing into its own then/else branches normally - the real
// per-cycle logic they contain still needs to be reached, just without this
// purely-scheduling condition polluting its guard.
bool isSchedulingCond(AstNodeExpr* condp) {
    bool allScheduling = true;
    bool anyVarRef = false;
    condp->foreach([&](const AstVarRef* refp) {
        anyVarRef = true;
        if (!isSchedulingFlagVar(refp->varp())) allScheduling = false;
    });
    return anyVarRef && allScheduling;
}

// True for one of V3SchedTrigger.cpp's own "previous value of the trigger expression" shadow
// variables (its __Vtrigprevexpr___TOP__<sig>__<n> naming). Their presence is what distinguishes
// an EDGE trigger from any other kind: an edge is computed as 'now & ~prev' or '~now & prev'.
bool isTrigPrevVar(const AstVar* varp) {
    return varp->name().rfind("__Vtrigprevexpr", 0) == 0;
}

// Steps past the width casts Verilator sprinkles through a trigger expression. They are
// everywhere and they are load-bearing to miss: the real shape is
// '(~ (IData)(clk)) & (IData)(prev)', so matching AstAnd's operands as bare AstNot/AstVarRef
// finds nothing at all - which is how a first version of this silently detected no epochs.
AstNodeExpr* stripCasts(AstNodeExpr* nodep) {
    while (AstCCast* const castp = VN_CAST(nodep, CCast)) nodep = castp->lhsp();
    return nodep;
}

// Classifies one term of a trigger-vector expression as a clock EDGE on some signal, returning
// the signal and whether it is the rising one. Two shapes, and only two:
//
//     clk & ~prev_clk     posedge clk
//     ~clk & prev_clk     negedge clk
//
// Anything else - most importantly the '(now != prev)' form V3SchedTrigger uses for an
// ANY-CHANGE sensitivity - returns false. That distinction is not academic: picosoc's own 'ico'
// region triggers are '@( clk)', '@( resetn)' and '@( iomem_ready)', i.e. any-change on three
// unrelated signals, and treating their bit indices as clock epochs would be meaningless.
bool edgeTermOf(AstNodeExpr* termp, const AstVar*& sigpr, bool& risingr) {
    AstAnd* const andp = VN_CAST(stripCasts(termp), And);
    if (!andp) return false;
    AstNodeExpr* operands[2] = {stripCasts(andp->lhsp()), stripCasts(andp->rhsp())};
    for (int i = 0; i < 2; ++i) {
        AstNot* const notp = VN_CAST(operands[i], Not);
        AstVarRef* const plainp = VN_CAST(operands[1 - i], VarRef);
        if (!notp || !plainp) continue;
        AstVarRef* const negatedp = VN_CAST(stripCasts(notp->lhsp()), VarRef);
        if (!negatedp) continue;
        // Exactly one side must be the shadow, so 'sig & ~prev' and '~sig & prev' are told
        // apart by WHICH of the two is negated rather than by operand order.
        const auto isPrevShadow = [](const AstVar* vp) {
            return isTrigPrevVar(vp) && !vp->isFuncLocal();
        };
        if (isPrevShadow(negatedp->varp()) && !isPrevShadow(plainp->varp())) {
            sigpr = plainp->varp();
            risingr = true;  // sig & ~prev
            return true;
        }
        if (isPrevShadow(plainp->varp()) && !isPrevShadow(negatedp->varp())) {
            sigpr = negatedp->varp();
            risingr = false;  // ~sig & prev
            return true;
        }
    }
    return false;
}

using EpochBitMap = std::map<std::pair<const AstVar*, int>, int>;

bool rawTriggerMaskOf(AstNodeExpr* condp, const AstVar*& vecpr, int& wordr, uint64_t& maskr) {
    if (const AstTriggered* const trigp = VN_CAST(condp, Triggered)) {
        const AstVarRef* const refp = trigp->trigRefp();
        if (!refp || !refp->varp() || trigp->indices().empty()) return false;
        const int word = static_cast<int>(trigp->indices().front() / 64U);
        uint64_t mask = 0;
        for (const uint32_t idx : trigp->indices()) {
            if (static_cast<int>(idx / 64U) != word) continue;
            mask |= (1ULL << (idx % 64U));
        }
        vecpr = refp->varp();
        wordr = word;
        maskr = mask;
        return maskr != 0;
    }
    AstAnd* const andp = VN_CAST(condp, And);
    if (!andp) return false;
    AstNodeExpr* operands[2] = {andp->lhsp(), andp->rhsp()};
    AstConst* constp = nullptr;
    AstNodeExpr* otherp = nullptr;
    for (int i = 0; i < 2; ++i) {
        if (AstConst* const cp = VN_CAST(operands[i], Const)) {
            constp = cp;
            otherp = operands[1 - i];
            break;
        }
    }
    if (!constp || !otherp || constp->num().isFourState() || constp->width() > 64) return false;
    const AstVar* vecp = nullptr;
    bool oneVar = true;
    otherp->foreach([&](const AstVarRef* refp) {
        if (!vecp) {
            vecp = refp->varp();
        } else if (vecp != refp->varp()) {
            oneVar = false;
        }
    });
    if (!vecp || !oneVar) return false;
    int word = 0;
    otherp->foreach([&](const AstConst* cp) {
        if (cp != constp) word = static_cast<int>(cp->toUQuad());
    });
    vecpr = vecp;
    wordr = word;
    maskr = constp->toUQuad();
    return maskr != 0;
}

bool triggerMaskOf(AstNodeExpr* condp, const AstVar*& vecpr, int& wordr, uint64_t& maskr,
                   const std::unordered_set<const AstVar*>& epochVecs) {
    const AstVar* vecp = nullptr;
    int word = 0;
    uint64_t mask = 0;
    if (!rawTriggerMaskOf(condp, vecp, word, mask)) return false;
    if (!epochVecs.count(vecp)) return false;
    vecpr = vecp;
    wordr = word;
    maskr = mask;
    return true;
}

// Every trigger vector whose bits really are the two edges of ONE clock, with bit 0 the rising
// one - the only shape whose bit indices can be read as clock epochs.
//
// Two ways a vector qualifies. Directly: it is assigned an OR of shifted edge terms, which is
// exactly what V3SchedTrigger.cpp emits, e.g.
//     __VactTriggered[0] = ((((~clk) & prev) << 1) | (clk & (~prev)));
// Or by inheritance: '_trigger_orInto__<tag>(dst, src)' copies src's bits into dst, so the nba
// vector inherits the act vector's meanings without ever being assigned an edge expression of
// its own. Both are needed - the regions this pass actually cares about are guarded by
// __VnbaTriggered, which only ever arrives via that call.
//
// Strict on purpose: exactly two edges, on the same signal, rising at bit 0. Anything else -
// three triggers, two different clocks, an any-change term, a second word - is simply not
// accepted, and every consumer then behaves as it did before epochs existed. A design ButterSim
// cannot describe in these terms should lose the refinement, not get a guess.
void collectEpochVectors(AstNetlist* netlistp, std::unordered_set<const AstVar*>& out,
                         EpochBitMap& bitEpochs) {
    std::unordered_map<const AstVar*, const AstAnd*> gatedClkDefs;
    netlistp->foreach([&](const AstAssign* ap) {
        const AstVarRef* const lr = VN_CAST(ap->lhsp(), VarRef);
        const AstAnd* const andp = VN_CAST(stripCasts(ap->rhsp()), And);
        if (lr && lr->varp() && andp && lr->varp()->width() == 1) {
            gatedClkDefs[lr->varp()] = andp;
        }
    });
    std::map<const AstVar*, std::map<int, std::pair<const AstVar*, bool>>> vecRawBits;
    netlistp->foreach([&](AstNodeAssign* assignp) {
        const AstVar* vecp = nullptr;
        int word = 0;
        if (AstArraySel* const selp = VN_CAST(assignp->lhsp(), ArraySel)) {
            if (AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef)) {
                if (const AstConst* const idxp = VN_CAST(selp->bitp(), Const)) {
                    vecp = refp->varp();
                    word = static_cast<int>(idxp->toUQuad());
                }
            }
        } else if (AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef)) {
            vecp = refp->varp();
        }
        if (!vecp || !isSchedulingFlagVar(vecp) || VN_IS(assignp->rhsp(), CReset)) return;
        std::vector<std::pair<AstNodeExpr*, int>> work{{assignp->rhsp(), 0}};
        while (!work.empty()) {
            AstNodeExpr* nodep = stripCasts(work.back().first);
            const int shift = work.back().second;
            work.pop_back();
            if (AstOr* const orp = VN_CAST(nodep, Or)) {
                work.push_back({orp->lhsp(), shift});
                work.push_back({orp->rhsp(), shift});
                continue;
            }
            if (AstShiftL* const shlp = VN_CAST(nodep, ShiftL)) {
                if (const AstConst* const amtp = VN_CAST(stripCasts(shlp->rhsp()), Const)) {
                    work.push_back({shlp->lhsp(), shift + static_cast<int>(amtp->toUQuad())});
                }
                continue;
            }
            const AstVar* sigp = nullptr;
            bool rising = false;
            if (edgeTermOf(nodep, sigp, rising)) {
                vecRawBits[vecp][word * 64 + shift] = {sigp, rising};
            }
        }
    });
    for (const auto& vkv : vecRawBits) {
        const AstVar* const vecp = vkv.first;
        const auto& bits = vkv.second;
        std::unordered_set<const AstVar*> hasRise, hasFall, dualClocks;
        for (const auto& b : bits) {
            if (b.second.second) hasRise.insert(b.second.first);
            else hasFall.insert(b.second.first);
        }
        for (const AstVar* const s : hasRise) {
            if (hasFall.count(s)) dualClocks.insert(s);
        }
        if (dualClocks.empty()) continue;
        out.insert(vecp);
        for (const auto& b : bits) {
            const AstVar* sigp = b.second.first;
            bool rising = b.second.second;
            if (!dualClocks.count(sigp) && rising) {
                const auto git = gatedClkDefs.find(sigp);
                if (git != gatedClkDefs.end()) {
                    const AstVarRef* const lref = VN_CAST(stripCasts(git->second->lhsp()), VarRef);
                    const AstVarRef* const rref = VN_CAST(stripCasts(git->second->rhsp()), VarRef);
                    if (lref && dualClocks.count(lref->varp())) sigp = lref->varp();
                    else if (rref && dualClocks.count(rref->varp())) sigp = rref->varp();
                }
            }
            if (dualClocks.count(sigp)) {
                bitEpochs[{vecp, b.first}] = rising ? 0 : 1;
            }
        }
    }
    bool changed = true;
    while (changed) {
        changed = false;
        netlistp->foreach([&](AstNodeCCall* callp) {
            if (callp->funcp()->name().rfind("_trigger_orInto__", 0) != 0) return;
            AstNode* const arg0p = callp->argsp();
            if (!arg0p || !arg0p->nextp()) return;
            AstVarRef* const dstp = VN_CAST(arg0p, VarRef);
            AstVarRef* const srcp = VN_CAST(arg0p->nextp(), VarRef);
            if (!dstp || !srcp) return;
            if (out.count(srcp->varp()) && !out.count(dstp->varp())) {
                out.insert(dstp->varp());
                for (const auto& kv : bitEpochs) {
                    if (kv.first.first == srcp->varp()) {
                        bitEpochs[{dstp->varp(), kv.first.second}] = kv.second;
                    }
                }
                changed = true;
            }
        });
    }
}

int epochOfMask(const AstVar* vecp, int word, uint64_t mask, const EpochBitMap& bitEpochs) {
    int bestEpoch = -1;
    for (int bit = 0; bit < 64; ++bit) {
        if (!(mask & (1ULL << bit))) continue;
        const auto it = bitEpochs.find({vecp, word * 64 + bit});
        if (it != bitEpochs.end()) {
            if (bestEpoch < 0 || it->second < bestEpoch) bestEpoch = it->second;
        }
    }
    return bestEpoch;
}

// Identifies one dependency-tracking slot: a variable, plus (for a constant-indexed
// array element, OR a constant, word-aligned bit-range part-select of a wide packed
// scalar) which word-aligned sub-range, expressed as a 64-bit-word offset within
// varp's own flattened layout - directly comparable to BtrSimTaskEdge::wordOffset().
// wordOffset=-1 means "the whole variable, undifferentiated": a plain scalar access,
// a dynamically-indexed array access, or a part-select whose base isn't a compile-time
// constant multiple of 64 - see resolveWordOffset() below for all three. Two variables
// of the exact same name in different scopes are still distinct AstVar objects, so
// bare pointer identity remains correct here.
//
// Recognizes both AstArraySel (constant-indexed unpacked-array elements, e.g.
// 'out_xor[2]') and AstSel (constant bit-range part-selects on wide packed scalars,
// e.g. 'wide[127:64]') so distinct sub-ranges do not collapse into the whole-variable
// (-1) slot (which is reserved for dynamic indices/offsets).
struct VarKey {
    const AstVar* varp;
    int wordOffset;
    bool operator==(const VarKey& o) const { return varp == o.varp && wordOffset == o.wordOffset; }
};
struct VarKeyHash {
    size_t operator()(const VarKey& k) const {
        return std::hash<const AstVar*>()(k.varp) ^ (std::hash<int>()(k.wordOffset) << 1);
    }
};

int wordsForBits(uint32_t bitWidth) { return static_cast<int>((bitWidth + 63) / 64); }

// Moved here (from a BtrSimGraphBuilder-private static method) so both BtrSimGraphBuilder's
// own methods and the free-standing resolveWordOffsets()/countWritesVisitStmt() helpers
// below can use it - it never touched any instance state to begin with.
uint32_t edgeBitWidth(const AstVar* varp) { return varp->dtypep() ? varp->dtypep()->width() : 64; }

// Looks up the writer for 'key' (a specific word-aligned sub-range, or a scalar),
// falling back to the whole-variable slot (wordOffset=-1) if no sub-range-specific
// entry exists - either because the write itself was to the whole variable at once (a
// bulk register commit, or a plain scalar), or because 'key' was already
// wordOffset=-1 (a scalar read, or a dynamically-indexed/dynamically-offset read,
// which conservatively depends on whichever write to any part of the variable
// happened most recently).
BtrSimTaskVertex* findWriter(const std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash>& map,
                            const AstVar* varp, int wordOffset) {
    if (wordOffset >= 0) {
        const auto it = map.find(VarKey{varp, wordOffset});
        if (it != map.end()) return it->second;
    }
    const auto wholeIt = map.find(VarKey{varp, -1});
    return wholeIt != map.end() ? wholeIt->second : nullptr;
}

// Registers 'vtxp' as the writer of every btrsim-word in [wordOffset, wordOffset+
// wordCount) of 'varp' within 'map' (m_lastWriter or m_regCommitOf), plus the
// whole-variable alias. Generalizes the pre-existing single-word "map[key]=vtxp"
// pattern, which only ever recorded a write's *starting* word: a multi-word write (a
// 128-bit-or-wider AstSel part-select, or a coalesced word-copy run - see
// findWordCopyRun() below) needs to be resolvable at every word it actually covers, not
// just the first - a real, pre-existing latent bug (not just imprecision) otherwise:
// a later read of a *different* word within that same multi-word write would miss this
// writer entirely and silently fall back through findWriter()'s whole-variable alias to
// whichever *other* write of any part of the same variable happened most recently in
// the linear walk, which is not necessarily this one.
void recordWriterRange(std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash>& map,
                        const AstVar* varp, int wordOffset, int wordCount,
                        BtrSimTaskVertex* vtxp) {
    for (int w = 0; w < wordCount; ++w) map[VarKey{varp, wordOffset + w}] = vtxp;
    const bool isUnpackArr
        = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
    if (!isUnpackArr) map[VarKey{varp, -1}] = vtxp;
}

// recordWriterRange(), preserving the displaced occupants: before each key is
// overwritten, its current holder (if any, and if a different vertex) is stored into
// 'shadowMap' under the same key. Exists for the same-phase register RMW CHAIN case
// (see m_regWriterThisPhase's own comment): statement k's read of the register it
// itself writes must bind to statement k-1's vertex - but by the time that read
// resolves, the same-phase writer map may already hold statement k's own vertex
// (whether it does depends only on AST child order within the statement), so the
// displaced previous writer has to survive somewhere. wordOffset<0 (a whole-variable
// write) records only the whole-variable alias, mirroring the write-side call sites'
// own convention.
void recordWriterRangeShadowed(std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash>& map,
                                std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash>& shadowMap,
                                const AstVar* varp, int wordOffset, int wordCount,
                                BtrSimTaskVertex* vtxp) {
    const auto record = [&](const VarKey& key) {
        const auto it = map.find(key);
        if (it != map.end() && it->second != vtxp) shadowMap[key] = it->second;
        map[key] = vtxp;
    };
    const bool isUnpackArr
        = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
    if (wordOffset >= 0) {
        for (int w = 0; w < wordCount; ++w) record(VarKey{varp, wordOffset + w});
    }
    if (wordOffset < 0 || !isUnpackArr) record(VarKey{varp, -1});
}

// Every distinct (wordOffset, vertex) that writes some part of 'varp' in 'map', for
// wiring a SINK vertex (see build()'s final pass) when a variable has no internal
// reader at all. If any sub-range-specific entry exists for 'varp', the whole-variable
// (wordOffset=-1) entry is skipped - it is only ever an alias for "whichever sub-range
// was written most recently" (see the write-side of makeLeafVertex()), not a distinct
// write of its own.
//
// wordOffset is the *minimum* word each distinct vertex writes, not "whichever
// (varp, word) entry this function happens to visit first for it" - a real, confirmed
// bug (not just imprecision) the original implementation had: 'map' is an
// unordered_map, so its iteration order is hash-bucket order, unrelated to word
// order, and recordWriterRange() inserts one entry per word for a multi-word write
// (e.g. 16 entries, one per word, all mapping to the same vertex for a single-writer
// wide register commit like tests/stress/stress.v's out_wide_sum). Picking the first-
// encountered entry per vertex previously returned an essentially arbitrary word
// (whichever happened to land in the earliest-iterated bucket - concretely, 11 rather
// than 0 for out_wide_sum in one real build) instead of that vertex's own true range
// start, corrupting every downstream user of this SINK edge's wordOffset (Phase 4's
// direct-arg/DTT-chunk word slicing, ultimately generating out-of-bounds
// VlWide<32>::at() indices in Phase 6 - found via a real g++-observed wrong runtime
// value on out_fanout_result, not guessed). Tracking the minimum instead is correct
// for both the single-writer case (this bug's concrete manifestation - the minimum
// is simply that writer's own real starting word) and the multi-writer case (each
// writer's own minimum is exactly where its own sub-range begins).
std::vector<std::pair<int, BtrSimTaskVertex*>> collectDistinctWriters(
        const std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash>& map, const AstVar* varp) {
    bool hasSpecific = false;
    for (const auto& entry : map) {
        if (entry.first.varp == varp && entry.first.wordOffset >= 0) {
            hasSpecific = true;
            break;
        }
    }
    std::unordered_map<BtrSimTaskVertex*, int> minWordOffsetOf;
    for (const auto& entry : map) {
        if (entry.first.varp != varp) continue;
        if (hasSpecific && entry.first.wordOffset < 0) continue;  // whole-var alias, skip
        const auto it = minWordOffsetOf.find(entry.second);
        if (it == minWordOffsetOf.end() || entry.first.wordOffset < it->second) {
            minWordOffsetOf[entry.second] = entry.first.wordOffset;
        }
    }
    // Sorted by the vertex's own stable creation-order id() (see BtrSimTaskVertex::id()'s
    // own doc comment), not the hash-bucket order minWordOffsetOf (another
    // unordered_map, keyed by BtrSimTaskVertex*) would otherwise yield - for the exact
    // same non-determinism reason documented on this function's own header comment,
    // just for the genuine-multi-writer case rather than that comment's single-writer
    // one: with more than one distinct writer, the *order* callers see them in (e.g.
    // build()'s SINK-wiring loop, which creates one edge per entry in this order)
    // would otherwise vary run to run even for byte-identical input.
    std::vector<std::pair<int, BtrSimTaskVertex*>> writers;
    for (const auto& kv : minWordOffsetOf) writers.emplace_back(kv.second, kv.first);
    std::sort(writers.begin(), writers.end(), [](const auto& a, const auto& b) {
        return a.second->id() < b.second->id();
    });
    return writers;
}

// Finds an edge from 'fromp' to 'top' with the same isCrossCycle()-ness, if one
// already exists - the anchor addOrMergeDataEdge() (a BtrSimGraphBuilder method, further
// down) uses to decide whether to widen an existing edge instead of creating a new,
// parallel one. isCrossCycle must match exactly: a same-cycle dependency and a
// cross-cycle register read between the same two vertices are semantically distinct
// (Algorithm 6's own Depth computation, computeHopDepths(), treats them completely
// differently - see V3BtrSimGraph.h's own comment) and must never be merged into one.
// Mirrors V3BtrSimDAllocateArgs.cpp's own findEdge(), which already documents (and
// relies on) "Algorithm 4 already consolidated all traffic between one
// producer/consumer pair into a single edge" as a pre-existing invariant -
// addOrMergeDataEdge() is what actually establishes that invariant at creation time,
// rather than merely assuming it holds.
BtrSimTaskEdge* findMergeableEdge(BtrSimTaskVertex* fromp, BtrSimTaskVertex* top, bool isCrossCycle) {
    for (V3GraphEdge& edge : fromp->outEdges()) {
        BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
        if (edge.top() == top && dedgep->isCrossCycle() == isCrossCycle) return dedgep;
    }
    return nullptr;
}

// --- V3Expand word-copy-run coalescing -------------------------------------
//
// V3Expand.cpp lowers a wide (>64-bit) variable-to-variable copy (e.g. a register
// commit like 'out_wide_sum <= wide_sum;', or a plain wide assign) into N separate
// 32-bit-granularity statements - ExpandVisitor::expandWide(AstNodeAssign*,
// AstVarRef*) (V3Expand.cpp:305-315) replaces the one original statement with
// 'AstAssign{WordSel(lhsVar,w), WordSel(rhsVar,w)}' for w=0..N-1 (N=widthWords(),
// VL_EDATASIZE=32 bits/word), via addWordAssign()/newWordAssign() (V3Expand.cpp:141-
// 155), then deletes the original. Confirmed emitted in strictly ascending word order
// (traced through AstNode::addHereThisAsNext's actual insertion semantics, not just
// assumed) and always as a run of *sibling* statements occupying exactly where the one
// original statement was.
//
// Without recognizing this, each of the N fragments becomes its own BtrSimTaskVertex,
// each falling through resolvedOfRef's existing AstArraySel/AstSel-only handling
// (below) to the whole-variable fallback (WordSel is neither) - turning one logical
// copy into N redundant vertices/edges. For a design with many real consumers of the
// source variable, this multiplies against Algorithm 4/5's own per-consumer DTT
// chunking and WAR protection, confirmed to cause a genuine, unbounded blowup in
// V3BtrSimDAllocateArgs::allocate()'s convergence loop on medium designs if left uncoalesced.
//
// Deliberately narrow: matches only a WordSel directly over a plain AstVarRef on both
// sides (the exact shape expandWide(AstNodeAssign*, AstVarRef*) produces). A wide
// *array-element* copy lowers through the different expandWide(AstNodeAssign*,
// AstArraySel*) overload (V3Expand.cpp:316-325), which wraps WordSel around the
// AstArraySel itself rather than a bare AstVarRef - that shape doesn't match here and
// correctly falls through to today's existing (safe, just unoptimized) per-statement
// handling, not silently mishandled.
struct WordCopyStmt {
    AstVar* lhsVarp = nullptr;  // nullptr means "did not match"
    AstVar* rhsVarp = nullptr;
    int word = 0;
};

WordCopyStmt matchWordCopyStmt(AstNode* stmtp) {
    AstAssign* const assignp = VN_CAST(stmtp, Assign);
    if (!assignp) return WordCopyStmt{};
    const AstWordSel* const lselp = VN_CAST(assignp->lhsp(), WordSel);
    const AstWordSel* const rselp = VN_CAST(assignp->rhsp(), WordSel);
    if (!lselp || !rselp) return WordCopyStmt{};
    const AstConst* const lwordp = VN_CAST(lselp->bitp(), Const);
    const AstConst* const rwordp = VN_CAST(rselp->bitp(), Const);
    if (!lwordp || !rwordp || lwordp->toSInt() != rwordp->toSInt()) return WordCopyStmt{};
    const AstVarRef* const lrefp = VN_CAST(lselp->fromp(), VarRef);
    const AstVarRef* const rrefp = VN_CAST(rselp->fromp(), VarRef);
    if (!lrefp || !rrefp) return WordCopyStmt{};
    return WordCopyStmt{lrefp->varp(), rrefp->varp(), static_cast<int>(lwordp->toSInt())};
}

struct WordCopyRun {
    std::vector<AstNode*> stmts;  // Ascending word order; empty means "did not match"
    AstVar* lhsVarp = nullptr;
    AstVar* rhsVarp = nullptr;
    int loWord = 0;
};

// The maximal run of sibling statements starting at 'headp', all matching
// matchWordCopyStmt() with the same (lhsVarp, rhsVarp) pair and consecutive ascending
// word indices - i.e. exactly what one expandWide(AstNodeAssign*, AstVarRef*) call
// produces, found generically rather than assumed, so a run broken up by some
// unrelated interleaved statement (not expected, per the comment above, but not
// verified impossible for every existing and future Verilator pass) safely yields a
// shorter run instead of silently matching across a gap.
WordCopyRun findWordCopyRun(AstNode* headp) {
    const WordCopyStmt first = matchWordCopyStmt(headp);
    if (!first.lhsVarp) return WordCopyRun{};
    WordCopyRun run;
    run.lhsVarp = first.lhsVarp;
    run.rhsVarp = first.rhsVarp;
    run.loWord = first.word;
    run.stmts.push_back(headp);
    int expectedWord = first.word + 1;
    for (AstNode* stmtp = headp->nextp(); stmtp; stmtp = stmtp->nextp()) {
        const WordCopyStmt next = matchWordCopyStmt(stmtp);
        if (!next.lhsVarp || next.lhsVarp != run.lhsVarp || next.rhsVarp != run.rhsVarp
            || next.word != expectedWord) {
            break;
        }
        run.stmts.push_back(stmtp);
        ++expectedWord;
    }
    return run;
}

// --- Generalized word-write coalescing (arbitrary RHS) ---------------------
//
// findWordCopyRun() above only fires when V3Expand's split is a *plain copy*
// (WordSel(lhs,w) = WordSel(rhs,w) on both sides). A register commit whose RHS is a
// complex expression rather than a bare variable copy - e.g. 'wide_reg <= a * b;',
// where 'a * b' has exactly one reader (its own commit) so V3Subst inlines it
// directly - gets the *same* V3Expand word-split treatment (WordSel(wide_reg,w) <=
// someExpr, for w=0..N-1), but with the inlined expression duplicated into every
// fragment rather than a bare WordSel on the right - so findWordCopyRun() never
// matches, and each 32-bit fragment becomes its own independent BtrSimTaskVertex,
// each redundantly re-evaluating the full expression and keeping only its own slice.
//
// Real bug this causes, confirmed via direct generated-code inspection on
// tests/dtt/dtt.v (not guessed): two such fragments (say, computing bits[31:0] and
// bits[63:32] of the same btrsim-word) end up as two separate generated functions,
// each with its own separate local VlWide<N> standing in for the whole target
// variable (word-select-over-a-plain-scalar isn't a case Phase 6 codegen's own
// AstArraySel-only local-declaration logic recognizes either, so it falls to the
// same "whole variable" fallback in both fragments) - and since a push_args call
// needing to bundle two adjacent btrsim-sub-words assumes both live in *its own*
// task's local array, whichever fragment didn't independently forward its own half
// reads the other fragment's local as uninitialized garbage (both fragments have
// the same variable's memory backing, but as two entirely separate stack frames).
// Confirmed to affect 5 of tests/dtt/dtt.v's 7 wide-value words (every one whose
// defining RTL statement has exactly one reader, so V3Subst inlines it into the
// split commit - the other 2 have multiple readers, so V3Subst leaves them as one
// un-split vertex that every commit-fragment correctly reads via a real edge
// instead, exactly like a plain word-copy would).
//
// Fix: coalesce these fragments back into one vertex too, exactly like a plain
// word-copy run - but since the RHS can be anything (not just a bare WordSel), this
// doesn't try to track "the" source variable/word the way WordCopyRun does; it just
// applies the ordinary per-statement dependency walk (resolveStmtDependencies(),
// shared with makeLeafVertex()) to every statement in the run against one shared
// vertex, exactly as if all N statements had always been one original statement
// with N sub-assignments - which, before V3Expand's own splitting, is exactly what
// they were. Once coalesced, Phase 6 codegen needs no changes at all: its existing
// (unmodified) AstArraySel-only local-declaration logic already treats the whole
// run's shared target variable as one local, and since all N fragments' writes to
// it now happen within one function, they correctly land in that one shared local
// instead of N separate ones - which is exactly the missing piece.
struct WordWriteStmt {
    AstVar* lhsVarp = nullptr;  // nullptr means "did not match"
    int word = 0;
    int elem = -1;
};

WordWriteStmt matchWordWriteStmt(AstNode* stmtp) {
    AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);  // AstAssign or AstAssignDly
    if (!assignp) return WordWriteStmt{};
    const AstWordSel* const lselp = VN_CAST(assignp->lhsp(), WordSel);
    if (!lselp) return WordWriteStmt{};
    const AstConst* const lwordp = VN_CAST(lselp->bitp(), Const);
    if (!lwordp) return WordWriteStmt{};
    if (const AstVarRef* const lrefp = VN_CAST(lselp->fromp(), VarRef)) {
        return WordWriteStmt{lrefp->varp(), static_cast<int>(lwordp->toSInt()), -1};
    }
    if (const AstArraySel* const aselp = VN_CAST(lselp->fromp(), ArraySel)) {
        const AstVarRef* const lrefp = VN_CAST(aselp->fromp(), VarRef);
        const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
        if (lrefp && idxp) {
            return WordWriteStmt{lrefp->varp(), static_cast<int>(lwordp->toSInt()),
                                 static_cast<int>(idxp->toSInt())};
        }
    }
    return WordWriteStmt{};
}

struct WordWriteRun {
    std::vector<AstNode*> stmts;  // Ascending word order; empty means "did not match"
    AstVar* lhsVarp = nullptr;
    int loWord = 0;
    int elem = -1;
};

WordWriteRun findWordWriteRun(AstNode* headp) {
    const WordWriteStmt first = matchWordWriteStmt(headp);
    if (!first.lhsVarp) return WordWriteRun{};
    WordWriteRun run;
    run.lhsVarp = first.lhsVarp;
    run.loWord = first.word;
    run.elem = first.elem;
    run.stmts.push_back(headp);
    int expectedWord = first.word + 1;
    for (AstNode* stmtp = headp->nextp(); stmtp; stmtp = stmtp->nextp()) {
        const WordWriteStmt next = matchWordWriteStmt(stmtp);
        if (!next.lhsVarp || next.lhsVarp != first.lhsVarp || next.elem != first.elem
            || next.word != expectedWord) {
            break;
        }
        run.stmts.push_back(stmtp);
        ++expectedWord;
    }
    return run;
}

// --- "Guarded dynamic-array word-write run" detection (Capability 5) -----------
//
// V3Delayed's ShadowVar scheme for a write-enable-gated write of a value wider than 32
// bits to a dynamically-indexed array element (e.g. tests/cache/cache.v's own
// 'data_ram[addr_index][511:448] <= data_in;', a 64-bit slice, or
// 'data_ram[addr_index] <= {448'b0,data_in};', a 512-bit whole-element write) produces
// a real commit shaped 'if (__VdlySet) { <N statements> }' with N>1 - V3Expand splits
// the wide commit into N separate 'WordSel(ArraySel(arr,__VdlyDim0),constWord) = <val>;'
// statements sharing one shadow-variable triple, confirmed via direct --dumpi-tree
// inspection (not guessed) on tests/cache/cache.v's own write-hit (2-statement runs, one per
// 64-bit slice) and write-miss (16-statement run, the whole 512-bit element) branches
// alike. makeGuardedWriteVertex()'s own dispatch (visitStmt()'s AstIf handling) only
// recognizes a *single*-statement then-branch whose LHS is a bare AstArraySel - neither
// shape here matches that, so without this detector the whole run falls through to
// generic "recurse into both branches, drop the condition" handling, silently making
// the write-enable gate unconditional (the exact bug Capability 1 exists to prevent,
// just for a value wider than 32 bits, which it was never designed to see pre-split).
//
// Deliberately narrow, matching this file's own "document the boundary" precedent:
// only a bare-variable index is recognized - the same shadow-variable scheme that
// produces this shape always uses a plain __VdlyDim0 temporary (never a more complex
// expression), so a general index expression is not yet needed here (unlike
// DynArrayAccess::idxExprp in V3BtrSimDEmitTask.cpp, which generalizes a *different* call
// site - an ordinary RTL index wire inlined into an AstArraySel directly, not a
// V3Delayed-synthesized shadow variable). Whether the array variable is actually a
// known dynamic-array barrier is the caller's job (mirroring the existing single-
// statement check just below in visitStmt(), which discovers the array variable from
// the statement itself before checking m_dynamicArrayVars) - this function is purely
// syntactic, matching findWordWriteRun()'s own style.
struct GuardedWordWriteRun {
    std::vector<AstNode*> stmts;  // Empty means "did not match"
    AstVar* arrVarp = nullptr;
    AstVar* idxVarp = nullptr;
};

// Matches a maximal run of consecutive statements *starting exactly at stmtp*
// (unlike the original all-or-nothing version below this comment replaced -
// scanning the *entire* remainder of a then-branch and failing the whole match on
// the first non-conforming sibling). Confirmed via direct --dumpi-tree inspection
// on tests/cache/cache.v (not guessed) that V3Delayed can share ONE guard flag across
// MULTIPLE independent dynamically-indexed arrays' commits when none of them has
// any condition distinguishing it from the others - tests/cache/cache.v's own write-
// miss branch commits tag_ram, valid_ram, AND data_ram unconditionally together
// (RTL: 'if (!hit) begin tag_ram[idx]<=tag; valid_ram[idx]<=1; data_ram[idx]<=
// concat; end'), so V3Delayed reuses one shared '__VdlySet' flag for all three
// rather than three redundant, always-identical ones - producing one then-branch
// containing 16 data_ram-word statements immediately followed by one plain
// (unsplit, <=64-bit) valid_ram statement and one plain tag_ram statement, not a
// single homogeneous run. The original version of this function required
// ifp->thensp() to be consumed entirely by one run for one array; on this shape it
// matched the first 16 data_ram statements internally but then discarded that
// entire match the moment it reached valid_ram's statement (a different array),
// falling through to the generic "recurse unconditionally, drop the condition"
// handler for the *whole* branch - silently making all three writes unconditional,
// the exact bug this capability exists to prevent. The caller (visitStmt()'s AstIf
// handling) now calls this repeatedly, advancing past whatever it consumes each
// time and falling back to a single-bare-write check (Capability 1's own shape)
// or ordinary per-statement handling for anything this function doesn't match at
// the current position - so a then-branch mixing several independently-shaped
// guarded array writes for different arrays gets each one recognized and
// correctly guarded, rather than requiring uniform shape across the whole branch.
GuardedWordWriteRun findGuardedDynArrayWordWriteRunAt(AstNode* stmtp) {
    GuardedWordWriteRun out;
    AstVar* arrVarp = nullptr;
    AstVar* idxVarp = nullptr;
    AstNode* firstIdxp = nullptr;
    int expectedWord = -1;
    for (; stmtp; stmtp = stmtp->nextp()) {
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        AstWordSel* const wselp = assignp ? VN_CAST(assignp->lhsp(), WordSel) : nullptr;
        AstArraySel* const aselp = wselp ? VN_CAST(wselp->fromp(), ArraySel) : nullptr;
        AstVarRef* const arrRefp = aselp ? VN_CAST(aselp->fromp(), VarRef) : nullptr;
        AstNode* const idxp = aselp ? aselp->bitp() : nullptr;
        AstConst* const wordp = wselp ? VN_CAST(wselp->bitp(), Const) : nullptr;
        if (!arrRefp || !idxp || !wordp) break;
        if (!arrVarp) {
            arrVarp = arrRefp->varp();
            idxVarp = VN_CAST(idxp, VarRef) ? VN_AS(idxp, VarRef)->varp() : nullptr;
            firstIdxp = idxp;
        } else if (arrVarp != arrRefp->varp() || !idxp->sameTree(firstIdxp)) {
            break;
        }
        const int word = static_cast<int>(wordp->toSInt());
        if (expectedWord == -1) expectedWord = word;
        else if (word != expectedWord) break;
        out.stmts.push_back(stmtp);
        ++expectedWord;
    }
    if (out.stmts.size() < 2) return GuardedWordWriteRun{};
    out.arrVarp = arrVarp;
    out.idxVarp = idxVarp;
    return out;
}

// makeCoalescedWriteVertex() - the constructor for a findWordWriteRun() run - needs
// access to BtrSimGraphBuilder's own members (m_graph, m_vertexOf,
// resolveStmtDependencies()), so unlike this file's detector functions above, it is
// a method of that class - see makeCoalescedVertex()'s own definition further down
// for where it lives, right alongside it.

// --- "Reset-then-conditional-override" detection ----------------------------
//
// V3Delayed.cpp's ShadowVar scheme for a *dynamically-indexed*, write-enable-gated
// array NBA (e.g. 'if (we) mem[waddr] <= wdata;') does not lower to the single
// conditional commit makeGuardedWriteVertex() already detects. Confirmed via direct
// --dump-tree inspection at the _078_subst.tree stage on tests/gatedreg/gatedreg.v (not
// guessed): it lowers to three parts - '__VdlySet = 1'h0;' (an unconditional
// default - stmtp below), then 'if (we) { __VdlyVal = wdata; __VdlyDim0 = waddr;
// __VdlySet = 1'h1; }' (a multi-statement, no-else guarded override - ifp below),
// then a separate, later 'if (__VdlySet) { mem[__VdlyDim0] <= __VdlyVal; }' (the
// real commit, which - being a single-statement then-branch - already matches
// makeGuardedWriteVertex()'s own detection correctly). The middle part is the
// problem: without this detector, visitStmt()'s general "recurse into both
// branches, drop the condition" handling would model '__VdlySet's own override as
// unconditional, defeating 'we's gating entirely - confirmed via direct generated-
// code inspection: the flag-set task pushed '__VdlySet=1' with zero parameters,
// unconditionally, every cycle, regardless of 'we'.
//
// Deliberately general (not scoped to V3Delayed's own '__Vdly*' naming) - the
// underlying shape is a genuine, nameable RTL idiom (a default value conditionally
// overridden), not specific to how V3Delayed happens to implement this one case of
// it, so a name-based scope would be needlessly fragile. Semantically, collapsing
// 'varp = constA; if (cond) { ...; varp = constB; ...; }' into one unconditional
// 'varp = cond ? constB : constA;' is exactly value-preserving for varp itself
// (regardless of what generated the pattern) - the only way it could NOT be is if
// some *other* statement's own behavior depends on seeing varp's specific
// intermediate (reset-only, or overridden-but-not-yet-collapsed) value at a
// specific point in the original ordering, which the two safety checks below rule
// out directly rather than assuming away.
//
// Scoped away from a genuine clocked register (varp->btrsimClockedState()): that case
// is the *already*-documented "known Phase 1 limitation" for a same-variable
// multi-driver write (visitStmtList()'s own doc comment, just above) - a different,
// deliberately-deferred ambiguity this detector must not silently also start
// resolving. Never excludes the one real shape this fixes: '__VdlySet' et al. are
// purely-combinational compiler bookkeeping, never themselves btrsimClockedState() -
// the *array* (e.g. 'mem') is what's actually clocked, via the separate, later
// commit statement this detector never touches.
//
// Finds the AstIf that pairs with resetStmtp for matchResetThenOverride(), without
// requiring it to be resetStmtp's *immediate* next sibling. Confirmed via direct
// --dumpi-tree inspection on tests/rv32i/rv32i.v (not guessed): Verilator's own statement
// ordering can freely interleave an *unrelated* variable's own NBA commit between
// one variable's shadow-reset and its guarded override - 'pc's own ASSIGNDLY sits
// directly between 'regs' own '__VdlySet = 1'h0;' reset and its guarded override,
// because pc and regs are two independent always_ff blocks whose lowered statements
// share one flat list. tests/gatedreg/gatedreg.v's simpler, single-clocked-signal design
// never exercised this (nothing else competes for statement-list position there).
//
// Scans forward, skipping any sibling that does not reference resetStmtp's own LHS
// variable at all (an unrelated statement - safe to skip over, since it can't
// depend on or affect this variable's value either way). The *first* sibling that
// DOES reference the variable must be exactly an AstIf (the guard itself), or this
// returns nullptr - mirrors matchResetThenOverride()'s own Safety Check 2 (some
// other statement's behavior may depend on the variable's specific intermediate
// value/position, which a collapsed ternary cannot reproduce for anything but the
// override itself).
//
// requireNoElse (default true, preserving every existing call site's exact
// behavior unchanged) gates whether the found AstIf must itself have no else -
// matchResetThenOverride()'s own single-override shape needs that (an if WITH an
// else is a genuine multi-arm chain, a different shape entirely - see
// findResetThenMultiArmOverride()'s own header comment for why passing false here
// is safe and necessary for that chain case, found on picorv32.v's alu_out/
// alu_out_0: 'alu_out=\'bx; (* full_case *) case(1\'b1) cond1: alu_out=val1; ...;
// endcase' lowers to an OPEN if-elseif chain - the outermost if genuinely has an
// else (the rest of the chain), so today's requireNoElse=true default correctly
// declines it, same as it always has).
AstIf* findFollowingGuardIf(AstNode* resetStmtp, bool requireNoElse = true) {
    AstNodeAssign* const resetAssignp = VN_CAST(resetStmtp, NodeAssign);
    if (!resetAssignp) return nullptr;
    AstVarRef* const resetRefp = VN_CAST(resetAssignp->lhsp(), VarRef);
    if (!resetRefp) return nullptr;
    AstVar* const varp = resetRefp->varp();
    for (AstNode* candp = resetStmtp->nextp(); candp; candp = candp->nextp()) {
        const bool touchesVar
            = candp->exists([&](const AstVarRef* refp) { return refp->varp() == varp; });
        if (!touchesVar) continue;
        if (AstIf* const ifp = VN_CAST(candp, If)) {
            if (!requireNoElse || !ifp->elsesp()) return ifp;
        }
        return nullptr;
    }
    return nullptr;
}

// Returns the matching override statement (nullptr = no match, meaning the caller
// falls through to today's unconditional-recursion handling unchanged). Requires a
// CONST value on both the reset and the override side (not e.g. a variable) -
// matching the one real shape this fixes exactly; a more general RHS is left
// unhandled (falls through safely) rather than guessed at now.
AstNodeAssign* matchResetThenOverride(AstNode* resetStmtp, AstIf* ifp) {
    AstNodeAssign* const resetAssignp = VN_CAST(resetStmtp, NodeAssign);
    if (!resetAssignp) return nullptr;
    AstVarRef* const resetRefp = VN_CAST(resetAssignp->lhsp(), VarRef);
    if (!resetRefp) return nullptr;
    // The RESET's own RHS may be an arbitrary expression too, not just a CONST - the
    // same relaxation (and the same reasoning) already applied to the OVERRIDE's own RHS
    // below. Found via a real, confirmed wrong value, not guessed:
    // tests/shadowreg/shadowreg.v's 'out_reg <= !trigger && !other_sig;' followed by
    // 'if (trigger) out_reg <= 1'b1;' was declined here purely because that reset RHS is a
    // logical expression rather than a literal - after which matchGuardedRegHoldWrite()
    // (Capability 5) claimed the override on its own and synthesized a self-referencing
    // HOLD, silently dropping the reset's contribution entirely (its vertex ended up with
    // no outgoing edge at all). An ordinary --cc Verilator simulation of that design gives
    // out_reg == (trigger ? 1 : !other_sig); ButterSim produced (trigger ? 1 : out_reg_prev),
    // wrong on 2 of 6 cycles.
    // Nothing about the Const-ness of the reset was load-bearing here: this detector's
    // specificity comes entirely from its own structural checks - findFollowingGuardIf()
    // requires the very next sibling that touches varp at all to be a no-else AstIf (so
    // any intervening reader of varp declines the match), the if's condition must not read
    // varp (Safety check 1), and nothing else in the then-branch may touch varp (Safety
    // check 2). That combination already *is* the reset-then-override idiom; the literal
    // check only excluded legitimate instances of it.
    //
    // AstCReset is the one RHS that must still be refused. It is not a value at all but
    // V3Delayed's internal "reset variable at startup" placeholder (src/V3AstNodeExpr.h),
    // which explicitly refuses code emission - cloning one into the synthesized ternary
    // makes Phase 6 die with "Unknown node type reached emitter: CRESET". This is exactly
    // what the Const check used to exclude incidentally: tests/gatedreg/gatedreg.v's V3Delayed
    // scaffolding (__VdlyVal/__VdlyDim0) has a CReset "reset", and relaxing the check
    // without this guard regressed that test immediately.
    if (VN_IS(resetAssignp->rhsp(), CReset)) return nullptr;
    AstVar* const varp = resetRefp->varp();
    // No btrsimClockedState() exclusion here (unlike findHoldMultiArmOverrides()'s own,
    // which is genuinely load-bearing - that detector's default value comes from a
    // *self-reference*, specifically the right tool for a variable with no textually-
    // present default at all). This detector's own default value is always a real,
    // textually-present reset - synthesizeConditionalOverride()'s own 'varp = cond ?
    // overrideVal : resetVal;' ternary, handed to the completely ordinary
    // makeLeafVertex(), needs nothing special for a register target: makeLeafVertex()
    // already correctly turns a btrsimClockedState() write into a register commit
    // (m_regCommitOf/cross-cycle edge) for every *ordinary*, non-synthesized write in
    // this file, and a synthesized one is no different from its own perspective.
    // Confirmed real, not guessed, on picorv32.v: mem_do_rinst/mem_do_rdata/
    // mem_do_wdata each reset unconditionally under one guard ('if (!resetn ||
    // mem_done) mem_do_rinst<=0;', a *sibling* statement, not a nested one) then get
    // overridden by an independent, later sibling 'if (set_mem_do_rinst)
    // mem_do_rinst<=1;' with no preceding btrsimClockedState() exclusion, matchGuardedRegHoldWrite()
    // (the newer, narrower "no preceding reset at all" detector for e.g. picorv32.v's
    // own mem_addr) would incorrectly match the override statement *on its own*,
    // synthesizing a self-referencing hold ternary that competes with - and, via
    // ordinary "last write wins", silently discards - the reset's own contribution,
    // exactly the same class of bug this whole detector family exists to prevent, one
    // level deeper. Removing the exclusion here lets this detector's own forward-
    // looking findFollowingGuardIf() lookahead (which runs strictly before
    // matchGuardedRegHoldWrite() ever gets a chance, per visitStmtList()'s own
    // dispatch order) correctly consume both statements together first.
    // Safety check 1: if the if's own condition reads varp, the condition's value in
    // the original code is evaluated *after* the unconditional reset (textually
    // first) - a synthesized ternary evaluating the (cloned) condition as a free-
    // standing expression could instead see varp's *pre-reset* value, a genuine
    // divergence. Never true for this fix's real target (V3Delayed's 'we' never
    // references '__VdlySet'), but checked directly rather than assumed.
    if (ifp->condp()->exists([&](const AstVarRef* refp) { return refp->varp() == varp; })) {
        return nullptr;
    }
    // Safety check 2 (folded into the loop below): any *other* then-branch statement
    // touching varp at all (read or write) also invalidates the match - such a
    // statement's own behavior in the original code depends on running only when
    // cond is true and seeing varp's just-overridden value, neither of which a
    // collapsed, unconditional ternary can reproduce for statements other than the
    // override itself.
    AstNodeAssign* overrideStmtp = nullptr;
    for (AstNode* candp = ifp->thensp(); candp; candp = candp->nextp()) {
        AstNodeAssign* const candAssignp = VN_CAST(candp, NodeAssign);
        AstVarRef* const candRefp = candAssignp ? VN_CAST(candAssignp->lhsp(), VarRef) : nullptr;
        // The override's own RHS may be an arbitrary expression, not just a CONST
        // (synthesizeConditionalOverride()'s own comment explains why this is safe
        // - it's cloned into a real, spliced AstCond exactly like a guard condition
        // already is elsewhere in this file). Found via a real, confirmed bug, not
        // guessed: tests/cache/cache.v's own 'data_out <= lookup_data;' (guarded by the
        // same rst_n check as 'data_out <= 64'b0;') was never recognized here since
        // its own override value isn't a CONST - leaving both as two independent,
        // unguarded leaf vertices, where "last writer wins" silently discarded the
        // *real* commit in favor of the reset's own always-zero one; since that
        // surviving vertex then has no parents at all (no guard, no override value
        // to depend on), it also never fires more than once, deadlocking any
        // harness waiting for a second, later value.
        if (!overrideStmtp && candRefp && candRefp->varp() == varp) {
            overrideStmtp = candAssignp;
            continue;
        }
        if (candp->exists([&](const AstVarRef* refp) { return refp->varp() == varp; })) {
            return nullptr;
        }
    }
    // Safety check 3: an override whose own RHS reads varp. This is precisely the hazard
    // Safety check 1 describes for the *condition*, one operand over - in the original code
    // that RHS is evaluated AFTER the reset ran, while the synthesized ternary evaluates it
    // as a free-standing expression sitting alongside the reset, i.e. on varp's PRE-reset
    // value.
    //
    // Restricted to a BLOCKING override, which is where the difference exists at all. A
    // '<=' override's RHS reads the pre-edge value by non-blocking semantics, and an
    // earlier '<=' to the same variable does not change that, so 'x <= 0; if (c) x <= x+1;'
    // really is 'x <= c ? x+1 : 0'. That is picorv32's own mem_do_rinst/mem_do_rdata/
    // mem_do_wdata shape (cited at length above) and folding it must keep working.
    //
    // Found via a real, confirmed wrong value on tests/irqaccum/irqaccum.v, not guessed:
    // 'next_pending = next_pending | irq_in;' followed by 'if (do_timer) next_pending[0] =
    // 1'b1;' - which Verilator lowers to the whole-variable RMW 'next_pending = 1 |
    // next_pending' - folded to 'do_timer ? (1 | next_pending) : (next_pending | irq_in)',
    // silently dropping irq_in's contribution on the do_timer arm. Measured on that
    // design's pending_o as 1 where the RTL gives 0x53.
    //
    // Declining is not a loss of coverage: the override then reaches maybeWrapGuardedHold(),
    // whose job this shape actually is, and which models a guarded accumulate correctly as
    // 'varp = guard ? f(varp) : varp' with both reads bound to the reset's own result.
    if (overrideStmtp && !VN_IS(overrideStmtp, AssignDly)
        && overrideStmtp->rhsp()->exists(
            [&](const AstVarRef* refp) { return refp->varp() == varp; })) {
        return nullptr;
    }
    return overrideStmtp;
}

// Finds the unique bare 'varp = expr;' write within headp's own sibling list,
// requiring that no OTHER statement in that list touches varp in a way that would
// make "the sole writer" ambiguous - mirrors matchResetThenOverride()'s own Safety
// Check 2 (just above), generalized to a plain statement list rather than one
// specific pre-identified override statement. Returns nullptr if there is no such
// write, more than one, or any other statement conflicts with it.
//
// "Touches" means different things for a register (varp->btrsimClockedState()) than
// for an ordinary combinational variable, found via a real, confirmed bug on
// tests/cache/cache.v, not guessed: matchResetThenOverride() above already excludes
// registers entirely (its own btrsimClockedState() check), since the shadow flags it
// *does* process are read/written via plain blocking assignment, where textual
// order relative to the one write genuinely matters. findBothBranchesOverrides()
// (this function's only caller) is different - it explicitly supports registers
// (see its own doc comment - tests/cache/cache.v's own 'data_out' is its motivating
// case) - and for a register's own NBA ('<=') commit, any *read* elsewhere in the
// same always_ff block sees the pre-edge (old) value regardless of textual
// position relative to the write, by IEEE NBA semantics - never ambiguous, unlike
// a genuine second *write* to the same key (which stays a real conflict either
// way). The original, stricter "any reference at all" check silently disqualified
// 'lookup_index' (RTL: 'lookup_index <= '0;' / 'lookup_index <= addr_index;', a
// perfectly ordinary two-input mux) purely because a *different* register's own
// commit in the same branch ('data_out <= lookup_data;', with 'lookup_data' -
// itself depending on lookup_index - already inlined by V3Subst, single reader)
// happened to read it too - leaving lookup_index's own real commit unbuilt, "last
// writer wins" permanently freezing it at its always-zero reset value.
AstNodeAssign* soleWriterOf(AstNode* headp, const AstVar* varp) {
    const bool isReg = varp->btrsimClockedState();
    AstNodeAssign* foundp = nullptr;
    for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        AstVarRef* const refp = assignp ? VN_CAST(assignp->lhsp(), VarRef) : nullptr;
        if (refp && refp->varp() == varp) {
            if (foundp) return nullptr;  // more than one write to varp - ambiguous
            foundp = assignp;
            continue;
        }
        const bool conflicts = stmtp->exists([&](const AstVarRef* rp) {
            if (rp->varp() != varp) return false;
            return !isReg || rp->access().isWriteOrRW();
        });
        if (conflicts) return nullptr;
    }
    return foundp;
}

struct BranchOverridePair {
    AstNodeAssign* thenStmtp;
    AstNodeAssign* elseStmtp;
};

// Finds every variable written exactly once in *both* branches of a real
// if/else, with nothing else in either branch touching it - a narrow,
// unambiguous slice of Architecture Decision correction #3's own long-
// documented, deliberately-deferred limitation ("if the same variable is
// written in both branches of a real if/else... tracks it as unconditionally
// written by whichever branch is visited last, rather than modeling it as one
// multi-input operation"). This resolves exactly the one shape that's
// unambiguous enough to safely collapse into a ternary (each branch's own sole
// write, nothing else touching the variable in either branch) - not the fully
// general "written an arbitrary number of times across arbitrarily complex
// control flow" problem, which stays deferred.
//
// Found via a real, confirmed bug, not guessed: tests/cache/cache.v's own 'if
// (rst_n) begin ... data_out <= lookup_data; ... end else begin ... data_out
// <= 64'b0; ... end' (the original RTL's 'if (!rst_n) begin reset end else
// begin normal end', after V3Const's own negation-push-down swapped it into
// this then/else order) is a genuine two-input mux neither existing detector
// recognizes: matchResetThenOverride() only matches a *sibling*-level reset-
// then-override pair (both statements at the same list level, one guarded by a
// *later* if with no else) - here they're each nested one level *inside* one
// shared if/else's own two branches, not siblings of each other at all,
// so findFollowingGuardIf() (called from the *reset*-textually-first side)
// would need to search into a *later* sibling's own nested structure, which it
// deliberately never does (see its own comment) - and
// trySynthesizeNestedOverride() only ever checks one branch's own leftover
// statement against an *already-recorded prior writer* via m_lastWriter, never
// against the *other* branch of the very same if. Left unhandled, "last writer
// wins" permanently discarded data_out's own real commit in favor of whichever
// branch's vertex the walk visits last (the always-zero reset) - and since that
// surviving vertex then has no parents at all (no guard, no dependency on
// anything), it fires exactly once, at bootstrap, and never again, deadlocking
// any harness waiting for a value reflecting real cache activity.
std::vector<BranchOverridePair> findBothBranchesOverrides(AstIf* ifp) {
    std::vector<BranchOverridePair> out;
    if (!ifp->thensp() || !ifp->elsesp()) return out;
    std::unordered_set<const AstVar*> seen;
    for (AstNode* stmtp = ifp->thensp(); stmtp; stmtp = stmtp->nextp()) {
        AstNodeAssign* const thenAssignp = VN_CAST(stmtp, NodeAssign);
        AstVarRef* const thenRefp = thenAssignp ? VN_CAST(thenAssignp->lhsp(), VarRef) : nullptr;
        if (!thenRefp) continue;
        AstVar* const varp = thenRefp->varp();
        // Deliberately does NOT exclude btrsimClockedState() variables the way
        // matchResetThenOverride() does just above - that exclusion protects
        // against a *different* if's own (later-discovered) condition reading
        // the same variable, which cannot happen here (the condition is always
        // this same ifp->condp(), never data-dependent on the variable being
        // overridden - checked directly, not assumed, since this exact
        // question is what broke the first version of this fix). Confirmed via
        // a real, direct tree-dump inspection, not guessed: tests/cache/cache.v's
        // own 'data_out' IS btrsimClockedState()-tagged (V3Delayed tags every
        // AstAssignDly target), and is exactly the variable this whole
        // detector exists to fix - excluding clocked variables here would
        // disable the fix for its own primary target. makeLeafVertex()'s own
        // generic resolveStmtDependencies() already handles a clocked LHS
        // correctly regardless of how many original statements wrote it, so
        // there is no register-commit-specific risk in letting this synthesis
        // proceed.
        //
        // A dynamic-array write's own LHS is an AstArraySel, never a bare VarRef -
        // thenRefp/soleWriterOf() above already exclude it naturally, no separate
        // m_dynamicArrayVars check needed (this function is a free function, with
        // no access to that member map anyway).
        if (!seen.insert(varp).second) continue;
        AstNodeAssign* const thenSolep = soleWriterOf(ifp->thensp(), varp);
        if (!thenSolep) continue;
        AstNodeAssign* const elseSolep = soleWriterOf(ifp->elsesp(), varp);
        if (!elseSolep) continue;
        out.push_back({thenSolep, elseSolep});
    }
    return out;
}

// A write target resolved to one specific native word of a (possibly wide) ordinary
// scalar variable - see BtrSimGraphBuilder::resolveLhsWordKey()'s own comment for why this
// is needed alongside VarKey above (V3Expand splits a wide *non-array* variable's own
// writes into per-32-bit-word WordSel assigns too, not just dynamic-array elements).
// rawWordIdx=-1 means "the whole variable" (a bare VarRef LHS).
struct WordKey {
    AstVar* varp;
    int rawWordIdx;
    bool operator==(const WordKey& o) const { return varp == o.varp && rawWordIdx == o.rawWordIdx; }
};
struct WordKeyHash {
    size_t operator()(const WordKey& k) const {
        return std::hash<AstVar*>()(k.varp) ^ (std::hash<int>()(k.rawWordIdx) << 1);
    }
};

// One arm's own contribution to a findMultiArmOverrides() match: the combined path
// condition to reach this arm's leaf (see BtrSimGraphBuilder::collectMultiArmDecision()'s
// own comment for how it's built - always a real expression, even for the final/
// default arm, though synthesizeMultiArmOverride() never actually reads that last
// arm's own pathCondp, matching how an ordinary if-elseif-else's final 'else' needs no
// condition of its own), and the one statement (found via soleWriterOfKey(), the exact
// same safety discipline findBothBranchesOverrides()'s own soleWriterOf() already
// relies on) that writes the target word within it.
//
// 'valuep'/'extraConsumedStmtps' are set only by resolveKeyThroughClosedMux() (see its
// own comment) for the case where this *level's* own contribution isn't one direct
// statement at all, but a value entangled with a *different* variable's inside one
// shared nested if/else (confirmed real on picorv32.v's mem_la_wstrb - see that
// function's header for the exact shape). When valuep is set, it is already a freshly-
// built, standalone expression tree (safe to splice directly, never re-cloned) and
// 'stmtp' is just one real, in-tree representative statement this arm still depends on
// (used for fileline()/as the primary node to delete); extraConsumedStmtps holds any
// *additional* real statements this arm also depends on and that must be deleted
// alongside stmtp once the overall override is synthesized. Every existing caller that
// never sets these two fields (aggregate-initialized to their defaults) behaves exactly
// as before - this is purely additive.
struct MultiArmWrite {
    AstNodeExpr* pathCondp;
    AstNodeAssign* stmtp;
    AstNodeExpr* valuep = nullptr;
    std::vector<AstNode*> extraConsumedStmtps;
};
struct MultiArmOverride {
    WordKey key;
    std::vector<MultiArmWrite> arms;  // in program (priority) order
};

// Constant-indexed array element accesses (AstArraySel over a plain AstVarRef, with an
// AstConst index - e.g. 'out_xor[2]', 'main_reg[i]' post-V3Unroll) AND constant,
// word-aligned bit-range part-selects of a wide packed scalar (AstSel over a plain
// AstVarRef, with an AstConst lsb that is an exact multiple of 64 - e.g.
// 'mult_res[i*128 +: 128]', 'wide[127:64]' across wide datapath buses) resolve to a
// specific (wordOffset, width-in-bits) sub-range, keyed by
// the AstVarRef occurrence itself (foreach() visits the wrapping select *and* its inner
// AstVarRef separately, and the caller - which needs refp->access(), only available from
// the AstVarRef itself - must know to treat that inner ref as the sub-range access, not
// a whole-variable one). Anything not captured here (a genuinely scalar var, a
// dynamically-indexed/dynamically-offset select, a non-word-aligned bit-range, or any
// access shape more complex than one direct select-over-AstVarRef) is simply absent from
// the returned map - the caller's own whole-variable (wordOffset=-1) fallback handles it.
// Value is (wordOffset, width-in-bits) directly, not a borrowed AstNodeDType* - AstWordSel
// below has no dtype of its own that means "one 64-bit btrsim-word" (its own dtype is
// always a fixed 32-bit EData, V3AstNodeExpr.h's AstWordSel constructor), so this needs a
// width computed directly, not read off a node.
//
// Factored out of makeLeafVertex() so the write-counting walker
// (countWritesVisitStmt() below) resolves the exact same sub-ranges as leaf statements.
std::unordered_map<const AstVarRef*, std::pair<int, uint32_t>> resolveWordOffsets(
        AstNode* stmtp) {
    std::unordered_map<const AstVarRef*, std::pair<int, uint32_t>> resolvedOfRef;
    stmtp->foreach([&](const AstArraySel* selp) {
        const AstConst* const constp = VN_CAST(selp->bitp(), Const);
        const AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef);
        if (constp && refp) {
            const int elemWords = wordsForBits(edgeBitWidth(refp->varp()));
            resolvedOfRef[refp] = {constp->toSInt() * elemWords, selp->dtypep()->width()};
        }
    });
    stmtp->foreach([&](const AstSel* selp) {
        const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const);
        const AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef);
        if (lsbp && refp && lsbp->toSInt() % 64 == 0) {
            resolvedOfRef[refp] = {lsbp->toSInt() / 64, selp->dtypep()->width()};
        }
    });
    // AstWordSel over a plain AstVarRef with a constant index (V3Expand's own
    // 32-bit-granularity word-select node - see findWordCopyRun()'s comment for where it
    // comes from) - a real, separate gap from the word-copy-run case above, found the
    // same way (a genuine, unrelated blowup after fixing that one): a wide reduction
    // operator (e.g. '^wide_sum[127:0]', an XOR-reduce over a >64-bit slice) also lowers
    // through AstWordSel reads of the *original* variable, several per statement (one per
    // 32-bit word in the reduced range) - every one of which, unrecognized, fell through
    // to the whole-variable fallback (edgeBitWidth(varp), i.e. the *entire* variable's
    // width, 1024 for wide_sum) *and* got recorded as its own separate, undeduplicated
    // edge - compounding into a self-sustaining allocate() blowup exactly like the
    // word-copy case, just via a different statement shape. Resolves to the *whole*
    // 64-bit btrsim-word containing the referenced 32-bit half (index/2, width 64) rather
    // than the bare 32 bits actually touched - deliberately conservative (a superset of
    // the real dependency, per this same function's own existing AstSel/AstArraySel
    // convention), since ButterSim's own tracking granularity is 64-bit throughout and a
    // same-statement second AstWordSel over the other half of the same btrsim-word (also
    // common) would need this same key regardless.
    stmtp->foreach([&](const AstWordSel* selp) {
        const AstConst* const idxp = VN_CAST(selp->bitp(), Const);
        if (!idxp) return;
        if (const AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef)) {
            if (resolvedOfRef.find(refp) == resolvedOfRef.end()) {
                resolvedOfRef[refp] = {idxp->toSInt() / 2, 64};
            }
        } else if (const AstArraySel* const aselp = VN_CAST(selp->fromp(), ArraySel)) {
            const AstConst* const elemConstp = VN_CAST(aselp->bitp(), Const);
            const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
            if (elemConstp && refp) {
                const int elemWords = wordsForBits(edgeBitWidth(refp->varp()));
                resolvedOfRef[refp] = {elemConstp->toSInt() * elemWords + idxp->toSInt() / 2, 64};
            }
        }
    });
    return resolvedOfRef;
}

class BtrSimGraphBuilder final {
    // NODE STATE
    //  AstNode::user1()     -> bool: statement already has a BtrSimTaskVertex (dedup)
    // Since we hold vertices in an unordered_map keyed by AstNode* below rather than
    // AstUser, no AstUserInUse guard is required.

    BtrSimTaskGraph& m_graph;

    // Every AstVar with >=1 dynamically-indexed (non-constant AstArraySel index)
    // access anywhere in the whole netlist - computed once, up front, by
    // BtrSimTaskGraph::build() before this class's own walk begins (see its own comment
    // for why a coarse, whole-netlist scan is deliberately used rather than mirroring
    // this class's own careful phase-reachable recursion). Once a variable is in this
    // set, *every* access to it (read or write, static or dynamic index alike) is
    // handled uniformly via its one barrier vertex (barrierVertexFor() below) instead
    // of the ordinary VarKey-based per-word tracking - see resolveStmtDependencies().
    const std::unordered_set<const AstVar*> m_dynamicArrayVars;

    // Statement -> its vertex; also serves as the recursion/dedup guard for shared
    // leaf functions reached from more than one call site.
    std::unordered_map<const AstNode*, BtrSimTaskVertex*> m_vertexOf;
    std::unordered_set<const AstCFunc*> m_tracedFuncs;

    // Same-cycle data dependencies: most recent writer of each (non-register) variable
    // (or, for a constant-indexed array element/bit-range, each individual sub-range -
    // see VarKey) seen so far in the walk, in true execution order.
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_lastWriter;
    // Register (NBA-committed) variables/sub-ranges: the vertex performing the commit.
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_regCommitOf;
    // Non-register keys written SO FAR in the phase currently being walked, reset per phase.
    // Answers exactly one question, for maybeWrapGuardedHold(): "does an EARLIER definition
    // of this variable exist in this cycle?" - which decides whether a guarded write's
    // guard-false value is that definition's result (a same-cycle read) or genuinely the
    // previous cycle's value (a cross-cycle self-hold).
    //
    // Deliberately separate from both neighbours above. m_lastWriter persists ACROSS phases
    // by design (so a cross-phase read can resolve), and answering "earlier in this cycle"
    // from it would bind a hold to some other phase's vertex. m_definerThisPhase below is
    // per-phase but exists purely for the last-write-wins DIAGNOSTIC, and is deliberately
    // not updated for a part-select write (see noteDefinition()'s own 'wholeVar' comment for
    // the false positives that avoids); this set records every write, partial included,
    // because a partial write really has defined the variable as far as a later reader is
    // concerned.
    std::unordered_set<VarKey, VarKeyHash> m_writtenThisPhase;

    // --- Last-write-wins reporting (see noteDefinition()/reportLastWriteWins()) -------
    // Which vertex currently defines each key *within the phase being walked* - reset per
    // phase (unlike m_lastWriter/m_regCommitOf above, which deliberately persist across
    // phases so a cross-phase read can resolve). Existing only so noteDefinition() can
    // tell "a second, different definition displaced the first one inside one phase"
    // (the silent last-write-wins resolution this file's Architecture Decision
    // correction #3 documents) from the completely ordinary "a later phase redefines a
    // variable an earlier phase also wrote", which is not a limitation at all.
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_definerThisPhase;
    // One entry per variable resolved by last-write-wins anywhere in the build, in
    // first-seen order (std::map on the pretty name, so the emitted report is stable
    // across runs - m_definerThisPhase above is an unordered_map and its iteration order
    // is hash order, which this project has already been bitten by once, see
    // btrsim-sink-numbering-nondeterminism).
    struct LastWriteWinsInfo {
        int displacedCount = 0;  // how many earlier definitions were displaced
        std::string firstLoc;  // where the definition that survived is
        std::string displacedLoc;  // where the first displaced one was
    };
    std::map<std::string, LastWriteWinsInfo> m_lastWriteWins;
    // Reads of register variables, deferred until the whole walk completes, since a
    // register's commit vertex (in '_eval_nba') is typically walked *after* readers of
    // its current value (in '_eval_act') within one pass over the repeating-cycle
    // template graph. 'width' is the specific read occurrence's own resolved bit width
    // (its wrapping AstArraySel/AstSel's own dtype width when there is one, else the
    // whole variable's) - needed because the deferred edge is created later, in
    // build(), once the whole walk (and thus every reg commit) is known, by which
    // point the original AstVarRef's own wrapping-select context is gone.
    struct PendingRegRead {
        VarKey key;
        uint32_t width;
        BtrSimTaskVertex* readerp;
    };
    std::vector<PendingRegRead> m_pendingRegReads;
    // Registers written SO FAR in the current phase's walk, in walk order - reset per
    // phase, exactly like m_writeCountThisPhase. A register read that finds a writer
    // here binds SAME-cycle to it instead of joining m_pendingRegReads: the scheduler
    // only ever writes a register directly (no __Vdly shadow) where its serialized
    // statement order is provably NBA-equivalent, so within one phase the lowered
    // text's order IS the value semantics - the same rule m_lastWriter has always
    // implemented for combinational variables. The load-bearing case is a register
    // updated by a CHAIN of partial-field RMW statements (one LHS-concat NBA lowered
    // into several inserts - picorv32.v:880's jal immediate, isolated in
    // tests/immscramble/immscramble.v): statement k's read of the register means statement
    // k-1's result, and sending every such read to m_pendingRegReads (cross-cycle
    // from the FINAL commit) severed the chain - all five field inserts were based
    // on the previous cycle's completed word, whose every consumer read the last
    // statement's output, whose own field is the constant zero bit: decoded_imm_j
    // stayed 0 forever and simple.S's first jal jumped to itself. A read with NO
    // same-phase writer yet (picorv32's cpu-state block reads decoded_imm_j, and the
    // scheduler places that block before the decoder's writes) keeps the pre-edge
    // m_pendingRegReads binding, unchanged.
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_regWriterThisPhase;
    // The entry each m_regWriterThisPhase recording displaced - see
    // recordWriterRangeShadowed()'s own comment for why the previous writer must
    // survive its own displacement (a vertex resolving its OWN base read).
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_regWriterShadowed;

    // Non-register write occurrences of each (varp, wordOffset) key within the *current*
    // phase only - cleared and repopulated (via countPhaseWrites()) once per phase, in
    // build()'s main loop, before that phase's real walk runs. See countPhaseWrites()'s
    // own comment for why this exists and why it is scoped to one phase, not the whole
    // walk (unlike m_pendingRegReads above, which is correctly global: a register read is
    // inherently cross-*cycle*, not cross-*phase*-within-one-cycle, so deferring it to the
    // very end of build() is right; a non-register same-phase forward reference must
    // never be resolved by a *later* phase's write, since phases run in a real, fixed
    // sequence and a later phase's value doesn't exist yet at an earlier phase's point in
    // execution).
    std::unordered_map<VarKey, int, VarKeyHash> m_writeCountThisPhase;
    // Statements already folded into m_writeCountThisPhase as part of a collapsed
    // findResetThenMultiArmOverride() group (see countWritesVisitStmtList()'s own
    // comment) - populated and consumed entirely within one countPhaseWrites() call,
    // cleared at its start. Without this, countWritesVisitStmt()'s own unconditional
    // AstIf recursion would re-count each arm's own (not-yet-deleted, since this whole
    // pre-pass is read-only) statement a second time when it later reaches the chain
    // via ordinary iteration - silently inflating the count back to N and defeating
    // the whole point of collapsing the group to 1.
    std::unordered_set<const AstNode*> m_consumedByResetOverrideCount;
    // A non-register read that found no writer *yet* in m_lastWriter, but whose key has
    // exactly one write occurrence anywhere in the current phase (per
    // m_writeCountThisPhase) - deferred rather than immediately EXTERN-fall-back, since
    // that one writer will unambiguously exist in m_lastWriter once this phase's real
    // walk (which visits every statement in the phase, including ones textually after
    // this read) completes. Resolved in build()'s main loop, once per phase - cleared
    // before each phase's real walk starts.
    struct PendingPhaseRead {
        VarKey key;
        uint32_t width;
        BtrSimTaskVertex* readerp;
        bool isCrossCycle = false;
    };
    std::vector<PendingPhaseRead> m_pendingPhaseReads;

    // --- Dead-write liveness analysis (see computeDeadWrites() for the full rationale,
    // the exact criterion, and why a *liveness* test rather than a value-shape one) ---
    //
    // Statements whose every non-register write targets a variable that provably no
    // reader can observe from that point onward. Both the occurrence count
    // (countWritesInLeaf()) and the m_lastWriter registration (resolveStmt-
    // Dependencies()) are suppressed for these, which must happen together - see
    // computeDeadWrites()'s own comment for why either alone is insufficient.
    std::unordered_set<const AstNode*> m_deadWriteStmts;
    // The combined guard condition in scope for the statement list currently being walked
    // (null at an unguarded/top level), maintained by visitStmtList(). Read by
    // maybeWrapGuardedHold() - see its comment for why a guarded write sometimes has to be
    // rewritten into a hold, and why doing it there covers every kind of write uniformly.
    AstNodeExpr* m_curGuardp = nullptr;
    // The AstIf that m_curGuardp came from, and the phase root currently being walked -
    // together they let maybeWrapGuardedHold() ask "is this variable read anywhere the guard
    // does not cover", which is what actually decides whether a hold is needed.
    AstIf* m_curGuardIfp = nullptr;
    AstCFunc* m_curPhaseRootp = nullptr;
    std::unordered_map<const AstVar*, std::pair<int, int>> m_phaseVarReadSpan;
    std::unordered_map<const AstIf*, std::pair<int, int>> m_phaseIfSpan;
    // The clock epoch the statements currently being walked belong to - see
    // BtrSimTaskVertex::epoch(). Maintained like m_curGuardp/m_curGuardIfp: set by visitStmt()
    // when it meets a trigger-check AstIf, restored on the way out. -1/nullptr outside any such
    // check, which is every statement of a single-edge design.
    int m_curEpoch = -1;
    const AstVar* m_curTriggerVecp = nullptr;
    // Trigger vectors whose bits are verified to be the two edges of one clock - the only ones
    // whose bit indices may be read as epochs. See collectEpochVectors(). Empty for every
    // single-edge design, which is every design in this suite except picosoc.
    std::unordered_set<const AstVar*> m_epochVecs;
    EpochBitMap m_epochBitMap;
    // Every AstCFunc the current phase's walk reaches (see curPhaseScopes()), cached for the
    // whole phase alongside the answers derived from it.
    std::vector<AstCFunc*> m_curPhaseScopes;
    // Per-variable read bookkeeping, populated by the computeDeadWrites() scan only.
    struct VarLiveness {
        int lastReadSeq = -1;  // highest scan sequence number at which varp is read
        int firstReadPhase = -1;  // phase index of its first read
        int lastReadPhase = -1;  // phase index of its last read
        int readCount = 0;
        // Source-line extent of its reads, and the earliest source line of any write to
        // it (including a collapsed reset-then-override group's own statements) - see
        // computeDeadWrites()'s criterion (e) for why RTL line order, not the scan's own
        // walk order, is what decides observability here.
        int minReadLine = INT_MAX;
        int maxReadLine = -1;
        int minWriteLine = INT_MAX;
        int fileno = -1;  // filenameno() of those lines; -1 until first seen
        bool multiFile = false;  // reads/writes span >1 file, so line order is meaningless
    };
    std::unordered_map<const AstVar*, VarLiveness> m_varLiveness;
    // Every non-register write occurrence found by the same scan, with the position and
    // phase it was found at, so computeDeadWrites() can compare each against its own
    // variable's read bookkeeping above once the whole scan has completed.
    struct WriteOcc {
        const AstNode* stmtp;
        const AstVar* varp;
        int seq;
        int phase;
    };
    std::vector<WriteOcc> m_writeOccs;
    // Variables that have a collapsed reset-then-override synthesis group (see
    // findResetThenMultiArmOverride()) within the phase indicated - the required anchor
    // for any dead-write suppression, see computeDeadWrites()'s criterion (d).
    std::set<std::pair<const AstVar*, int>> m_livenessGroupVars;
    int m_livenessSeq = 0;  // monotonic statement counter, spanning every phase in order
    int m_livenessPhase = -1;  // index (into phaseRoots) of the phase currently scanned
    bool m_livenessScanActive = false;  // true only while computeDeadWrites() is running

    // --- Cross-phase deferred resolution (a genuine gap distinct from the same-phase
    // NBA walk-order fix above, found on picorv32.v) -----------------------------
    //
    // m_writeCountThisPhase/m_pendingPhaseReads above only ever look *within* the
    // current phase - correct for a same-phase forward reference, but a non-register
    // read can also have its *sole* writer in a phase that hasn't run *yet* this
    // cycle at all (not merely later in the same phase's own statement list).
    // Confirmed real, not guessed, on picorv32.v: '__VdfgRegularize_h6e95ff9d_0_0' (a
    // plain V3Dfg-CSE'd combinational temporary, 'mem_do_rinst | mem_do_rdata',
    // ordinary '=' assignment, NOT btrsimClockedState()) is read only inside
    // '_eval_phase__ico's own sequent function, but its one and only write lives
    // inside '_eval_phase__nba's - which, per kPhaseOrder (ico, act, nba, obs,
    // react), runs strictly *after* ico within the same cycle.
    //
    // Resolved as a SAME-cycle edge from that later phase's writer. This section
    // originally resolved it cross-cycle, reasoning from Verilator's wall-clock
    // schedule ("ico runs before nba, so the value ico observes is whatever nba last
    // committed on the previous cycle") - and that classification is what made
    // picorv32 re-fetch every instruction: mem_done's ico replica computed from
    // this-epoch mem_state/mem_xfer but last-epoch '_0_0', a mixture no schedule of
    // the reference ever produces. The wall-clock argument tracks WHEN the stale
    // variable is read, but what matters is WHICH EPOCH's value that stale read
    // observes relative to the reader's other inputs, and in the reference they
    // agree: ico's register reads see pre-edge state(n-1), and the stale temp holds
    // f(state(n-1)) - the same epoch. That agreement is exactly why V3Sched can skip
    // replicating a registers-only temp into ico at all. In the ButterSim graph, a
    // register read at cycle n delivers the previous cycle's commit, so the whole
    // cycle-n graph plays one eval at one coherent epoch - the ico replica's register
    // reads and its stale-temp read land on the SAME epoch only if the temp arrives
    // through a same-cycle edge from this cycle's own recompute in the later phase.
    // A cross-cycle edge hands the reader the epoch one behind its sibling inputs.
    // Isolated regression: tests/icophase/icophase.v (its header carries the worked
    // trajectory); on picorv32 this was the last blocker between "fetches the first
    // two instructions" and running simple.S.
    //
    // Fix: a non-register read that finds no writer via m_lastWriter (checked so far)
    // *and* whose key has zero occurrences in the *current* phase (not "more than
    // one" - that stays the existing, unrelated, immediately-EXTERN ambiguous case,
    // untouched) checks m_writeCountWholeBuild (see that member's own comment - it is
    // fully known *upfront*, before any phase's real walk even starts, unlike
    // m_writeCountThisPhase): if it shows exactly one occurrence anywhere in the
    // whole per-cycle template, the sole writer must live in some not-yet-walked
    // phase, so this read is deferred to m_pendingCrossPhaseReads below and re-
    // resolved once every phase has actually been walked (so the writer vertex
    // itself exists). Otherwise (whole-build count is zero - a genuine primary
    // input - or more than one - ambiguous across phases) it resolves to EXTERN
    // *immediately*, at the exact same point in the walk as before this fix existed.
    //
    // That immediate-vs-deferred split is not an optional optimization - an earlier
    // version of this fix deferred *every* zero-same-phase-count read unconditionally
    // and resolved the EXTERN-vs-real-edge decision only at the very end, which
    // regressed several existing designs: deferring even the ordinary, zero-writers-
    // anywhere primary-input case shifts *when* its EXTERN vertex gets created,
    // which shifts its BtrSimTaskVertex::id() relative to every real vertex - and id()
    // ordering is directly load-bearing for fan-tree chunking stability (see
    // computeWholeBuildWriteCounts()'s own comment for the full, confirmed-not-
    // guessed account of that regression). Checking the upfront-known whole-build
    // count *before* deciding whether to defer avoids this entirely: a read that was
    // always going to resolve to EXTERN still does so at the same time as before.
    //
    // Whole-build (every phase's contribution summed) - deliberately separate from
    // m_writeCountThisPhase (reset per-phase, by design: see that member's own
    // comment for why a same-phase check and a whole-build check serve different,
    // non-substitutable purposes) - populated once, in full, by
    // computeWholeBuildWriteCounts() before build()'s own per-phase loop starts, then
    // never modified again; not itself sufficient to prove a resolved edge is cross-
    // cycle (see m_pendingCrossPhaseReads' own comment for why that's guaranteed by
    // construction instead, needing no separate check here).
    std::unordered_map<VarKey, int, VarKeyHash> m_writeCountWholeBuild;
    // A non-register read whose key had zero occurrences in its own phase *and*
    // exactly one across the whole per-cycle template (per m_writeCountWholeBuild,
    // already known in full at the point this gets pushed - see that member's own
    // comment) - deferred here since the one writer's own phase has not been walked
    // yet, so its vertex doesn't exist. Resolved once, at the very end of build()
    // (once every phase has been walked and m_lastWriter holds every phase's own
    // writes): resolves to a SAME-cycle edge from that later phase's writer - see
    // this section's own header comment for the epoch argument, and for the account
    // of how the original always-cross-cycle resolution here made picorv32 re-fetch
    // every instruction (tests/icophase/icophase.v is the isolated regression).
    // The fallback-to-EXTERN branch at resolution time is a pure defensive backstop
    // (a real design where countWritesTraceFunc()'s upfront walk and traceFunc()'s
    // real one somehow disagree on this key's writer), not an expected outcome - a
    // key in this list already passed the exactly-one-whole-build-occurrence check
    // before being deferred at all.
    struct PendingCrossPhaseRead {
        VarKey key;
        uint32_t width;
        BtrSimTaskVertex* readerp;
        bool isCrossCycle = false;
    };
    std::vector<PendingCrossPhaseRead> m_pendingCrossPhaseReads;

    // Lazily-created synthetic "EXTERN " source vertices, one per distinct (variable,
    // element) with no writer anywhere in the modeled per-cycle logic (a primary
    // module input or external stimulus signal driven from runner.cpp via btrsim_io.h
    // outside synthesized per-cycle RTL logic).
    // Reused across repeat reads of the same key, exactly like a real writer would be.
    std::unordered_map<VarKey, BtrSimTaskVertex*, VarKeyHash> m_externOf;

    // Every AstVar read (any element, any granularity) resp. written anywhere in the
    // walk - used only at the end of build() to find variables that are written but
    // never read internally (a dangling primary output port), which need a symmetric
    // synthetic "SINK " vertex - see build()'s final pass. Deliberately tracked at
    // whole-variable granularity, not per-element: none of this project's target
    // designs write an array-typed output port with zero internal readers, so this
    // doesn't need to be more precise than "was this variable read at all."
    std::unordered_set<const AstVar*> m_readVars;
    std::unordered_set<const AstVar*> m_writtenVars;

    // Lazily-created synthetic "BARRIER " vertex, one per dynamic-array variable (see
    // m_dynamicArrayVars above) - the single ordering anchor every access to that
    // variable (read or write, static or dynamic index) goes through. Unlike EXTERN/
    // SINK, created and referenced from *both* directions (writers feed it, readers
    // depend on it), and unlike them must never be pinned to TILE_MAIN or absorbed by
    // Coarsen - see isArrayBarrier()'s own doc comment in V3BtrSimGraph.h.
    std::unordered_map<const AstVar*, BtrSimTaskVertex*> m_barrierOf;

    // Per dynamic-array-variable ordering state for the same-cycle access chain built in
    // resolveStmtDependencies()'s own m_dynamicArrayVars branch.
    //
    // Exists because m_barrierOf's barrier alone is too weak. The barrier orders "all of
    // this cycle's accesses" against "the next cycle's reads" (writers feed it
    // same-cycle, readers depend on it cross-cycle) and says nothing about two accesses
    // *within* one cycle - which is fine for a whole-element write, and wrong for a
    // read-modify-write. Found on picosoc (picorv32/picosoc/picosoc.v's byte-enabled
    // scratchpad RAM; isolated repro tests/arrbytewrite/arrbytewrite.v): V3Delayed lowers
    // four byte-lane NBAs into four *ordered* RMWs of one array word, each shaped
    // 'if (__VdlySet__vN) mem[__VdlyDim0__vN] = (mem[__VdlyDim0__vN] & ~laneMask) | ...',
    // each with its own guard and index temporary, so each becomes its own guarded-write
    // vertex. Every one of them writes the WHOLE 32-bit word, so with no edge between
    // them all four could read the same pre-write word and write back in any order: the
    // last writer's lane survived and the other three reverted. A full-word store (every
    // __VdlySet__ true at one index - i.e. every 'sw' picosoc executes) stored one byte.
    //
    // The ordering actually required is the ordinary may-alias test: two accesses in walk
    // order need an edge iff they can touch the same element AND at least one of them
    // writes. Both halves of that matter, and getting either wrong is expensive:
    //
    //  * Ordering two READS is pure waste. picorv32's register file (picosoc_regs/cpuregs)
    //    has one writer and TWO independent combinational readers (rdata1/rdata2), both on
    //    the critical path, so "chain every access" costs a depth slot on every design with
    //    a regfile.
    //  * Ordering two writes at provably DIFFERENT CONSTANT indices is far worse.
    //    tests/regfile/regfile.v initialises 128 elements from a generate loop, one statement per
    //    element; chaining those took its P from 12 to 139, one depth slot per element, for
    //    an ordering the indices themselves rule out.
    //
    // So each access is keyed by its element index when that index is a compile-time
    // constant (resolveStmtDependencies()'s own resolvedOfRef already computes exactly this,
    // as elemIndex*elemWords) and by "unknown" otherwise, and mayAlias() is the obvious
    // test. An unknown-index WRITE fences everything before it - nothing earlier can be
    // reordered past it and nothing later needs an edge to anything before it - which is
    // what keeps the bookkeeping below a short list rather than the whole phase's history.
    //
    // Per phase, cleared alongside m_lastWriter's siblings in build()'s phase loop: walk
    // order equals Verilator's *scheduled* order only *within* one '_eval_phase__X' body, so
    // a link spanning two phases would assert an intra-cycle order the schedule never
    // promised. The safety argument for adding an edge in walk order at all is the one
    // m_lastWriter already rests on - within a phase, walk order IS a topological order for
    // same-cycle dependencies, so a link in walk order can never oppose an existing edge.
    struct DynArrayOrder {
        // The most recent unknown-index WRITE. Everything after it is ordered relative to
        // it, and nothing after it needs an edge to anything before it.
        BtrSimTaskVertex* lastUnknownWriterp = nullptr;
        // Per-constant-index most recent WRITE since lastUnknownWriterp. A constant-index
        // write fences earlier writes (and, once ordered, earlier reads) at that same
        // constant index so N sequential RMW writes to arr[c] form a linear chain O(N)
        // rather than a tournament clique O(N^2).
        std::unordered_map<int, BtrSimTaskVertex*> lastWriterOfIdx;
        // Unknown-index READs since lastUnknownWriterp, plus per-constant-index cursor
        // recording how many of them have already been ordered before lastWriterOfIdx[idx].
        std::vector<BtrSimTaskVertex*> unknownReadersSinceWrite;
        std::unordered_map<int, size_t> unknownReaderCursorOfIdx;
        // Per-constant-index READs since the most recent write to that index (or since
        // lastUnknownWriterp). Cleared when a new write to that index orders after them.
        std::unordered_map<int, std::vector<BtrSimTaskVertex*>> readersSinceWriteOfIdx;
        // Earliest write in this phase (unknown-index and per-constant-index) so a
        // clocked array's post-commit combinational reader can order itself same-cycle
        // BEFORE the head of each aliasing write chain (and therefore transitively before
        // every subsequent write in the chain).
        BtrSimTaskVertex* firstUnknownWriterp = nullptr;
        std::unordered_map<int, BtrSimTaskVertex*> firstWriterOfIdx;
    };
    std::unordered_map<const AstVar*, DynArrayOrder> m_dynArrayOrderOf;

    // AstVarRef nodes freshly constructed by synthesizeHoldMultiArmOverride() as a
    // chain's own "hold" default (see that function's own comment) - checked by
    // resolveStmtDependencies() so it can recognize *this specific* occurrence and
    // intercept it before the ordinary same-cycle m_lastWriter lookup ever runs
    // (which would otherwise find this same statement's own write and correctly,
    // but wrongly for this case, skip creating any edge for what it assumes is an
    // ordinary same-cycle self-reference). Transient - only ever consulted during
    // this same walk, never persists past build().
    std::unordered_set<const AstVarRef*> m_holdSelfRefs;

    // Gets or creates the EXTERN source vertex for 'key' (see m_externOf above).
    BtrSimTaskVertex& externVertexFor(const VarKey& key) {
        const auto it = m_externOf.find(key);
        if (it != m_externOf.end()) return *it->second;
        std::ostringstream label;
        label << "EXTERN " << key.varp->prettyName();
        if (key.wordOffset >= 0) label << " word" << key.wordOffset;
        UINFO(5, "new " << label.str() << " (no writer found for this key)");
        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, label.str()};
        vtxp->instrCost(1);  // Nonzero so METIS never sees a degenerate vertex weight
        vtxp->isExtern(true);
        vtxp->externVarp(key.varp);
        m_externOf.emplace(key, vtxp);
        return *vtxp;
    }

    // Gets or creates the BARRIER vertex for 'varp' (see m_barrierOf above).
    BtrSimTaskVertex& barrierVertexFor(const AstVar* varp) {
        const auto it = m_barrierOf.find(varp);
        if (it != m_barrierOf.end()) return *it->second;
        std::ostringstream label;
        label << "BARRIER " << varp->prettyName();
        UINFO(5, "new " << label.str());
        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, label.str()};
        vtxp->instrCost(1);  // Nonzero so METIS never sees a degenerate vertex weight
        vtxp->isArrayBarrier(true);
        vtxp->barrierVarp(varp);
        m_barrierOf.emplace(varp, vtxp);
        return *vtxp;
    }

    // Creates an edge carrying [varp, wordOffset, wordCount-derived-from-width] from
    // 'writerp' to 'readerp' - or, if an edge with the same isCrossCycle()-ness
    // already exists between this exact pair, widens that edge instead of creating a
    // second, parallel one.
    //
    // Without this, every word-granular read this pass resolves (one AstVarRef
    // occurrence at a time, in resolveStmtDependencies()/makeCoalescedVertex()/
    // build()'s two deferred-read loops below) became its own separate BtrSimTaskEdge,
    // even when several of them shared the exact same (writerp, readerp) pair - the
    // common shape for any wide (multi-btrsim-word) value crossing a task boundary, e.g.
    // a 7-word register read where a single downstream consumer needs every word from
    // the same commit vertex. Each such edge got its own independent argSlot()/
    // memOffset() allocation in Phase 4 and its own push_args<...>(...) call in Phase
    // 6, even though - since they share one producer and one consumer at one
    // timestamp - they are logically one data movement, not several. Concretely, on
    // tests/dtt/dtt.v: btrsim_task1 (wide_reg's 7-word commit) sent 7 separate cross-cycle
    // edges to btrsim_task2 (its sole reader) instead of one 7-word edge, producing 7
    // separate push_args<&btrsim_task2, ARGn, ...>(...) calls (5 direct + 2 via a
    // memory-spill sync) where one call each, with a combined ARG mask, would do -
    // 'push_args<&btrsim_task2, ARG0|ARG1|...>(ts, w0, w1, ...)' is already exactly how
    // a single wide DTT/fan-tree relay edge (segments().size()>1) has always been
    // emitted (see V3BtrSimDEmitTask.cpp's emitOutgoingEdge()/effectiveSegments() - no
    // codegen change needed for this fix at all, it already handles a multi-segment
    // edge uniformly); the gap was purely that an *ordinary* producer/consumer edge
    // never got the chance to become one.
    //
    // Also, independently, this reduces pressure on the 8-parent/64-child fan-tree caps
    // (V3BtrSimDAllocateArgs.cpp's buildFanInTree()/buildFanOutTree()): today, N parallel
    // edges from the same producer count as N separate "parents" toward that cap
    // (their own parents/children collection lists one entry per *edge*, not per
    // distinct vertex - see buildFanInTree()'s own comment), artificially inflating
    // fan-tree pressure for what is really one producer relationship.
    //
    // The first merge into a given (writerp, readerp, isCrossCycle) pair converts that
    // edge from the "no segments() at all, described by var()/wordOffset()/bitWidth()
    // alone" common case (see BtrSimTaskEdge::segments()'s own comment in V3BtrSimGraph.h)
    // into an explicit 2-entry segments() list - the same representation a fan-in/
    // fan-out relay's own aggregate edge already uses, so every later pass that reads
    // an edge's payload via effectiveSegments() (the only sanctioned way to do so - see
    // its own comment in V3BtrSimDAllocateArgs.cpp/V3BtrSimDEmitTask.cpp) needs no awareness
    // that this particular edge came from a merge rather than a relay. Order within
    // segments() need not be (and is not forced to be) ascending by wordOffset -
    // V3BtrSimDEmitTask.cpp's emitOutgoingEdge()/emitReconstructFromEdge() both derive
    // their argSlot-to-word mapping purely from walking this same edge's own
    // effectiveSegments() in whatever order it holds, on both the sender and receiver
    // side, so any consistent order is correct by construction.
    void addOrMergeDataEdge(BtrSimTaskVertex* writerp, BtrSimTaskVertex* readerp, const AstVar* varp,
                            int wordOffset, uint32_t width, bool isCrossCycle) {
        BtrSimTaskEdge* const existingp = findMergeableEdge(writerp, readerp, isCrossCycle);
        if (!existingp) {
            BtrSimTaskEdge* const edgep
                = new BtrSimTaskEdge{&m_graph, writerp, readerp, width, isCrossCycle};
            edgep->setVar(varp, wordOffset);
            return;
        }
        std::vector<BtrSimVarSegment> segs = existingp->segments();
        if (segs.empty()) {
            if (existingp->var() == varp
                && existingp->wordOffset() + wordsForBits(existingp->bitWidth()) == wordOffset) {
                existingp->bitWidth(existingp->bitWidth() + width);
                return;
            }
            segs.push_back(BtrSimVarSegment{existingp->var(), existingp->wordOffset(),
                                          wordsForBits(existingp->bitWidth())});
        }
        if (!segs.empty() && segs.back().varp == varp
            && segs.back().wordOffset + segs.back().wordCount == wordOffset) {
            segs.back().wordCount += wordsForBits(width);
        } else {
            segs.push_back(BtrSimVarSegment{varp, wordOffset, wordsForBits(width)});
        }
        UINFO(6, "merging edge " << writerp->name() << " -> " << readerp->name() << ": now "
                  << segs.size() << " segments, bitWidth " << existingp->bitWidth() << " -> "
                  << (existingp->bitWidth() + width));
        existingp->setSegments(std::move(segs));
        existingp->bitWidth(existingp->bitWidth() + width);
    }

    // Wires one statement's read/write dependency edges against everything seen so
    // far, and updates the writer maps - against an already-created 'vtxp', which may
    // represent this statement alone (makeLeafVertex() below) or several statements
    // sharing one vertex (makeCoalescedWriteVertex()'s coalesced run - see its own
    // comment for why that needs the exact same per-statement resolution logic
    // applied across multiple statements rather than duplicated/reinvented). Extracted
    // from makeLeafVertex() so both callers share one implementation.
    //
    // 'seenReadKeys' is the read-side dedup set (see its own comment below) - owned by
    // the caller, not this function, specifically so makeCoalescedWriteVertex() can
    // share *one* set across every statement in its run (one shared vertex should
    // only ever gain one edge per distinct source, regardless of how many of its own
    // sub-statements happen to read that source - exactly like a single statement
    // referencing the same variable twice already dedups, just at vertex rather than
    // statement granularity). Real bug found and fixed while first bringing up
    // makeCoalescedWriteVertex() (tests/dtt/dtt.v, immediately after landing the fix):
    // passing a *fresh* set per statement (this function's own original, single-
    // caller shape) let a source read by multiple fragments of the same coalesced run
    // (tests/dtt/dtt.v's 'a'/'b'/'c', each read by several of the 7 wide-word fragments)
    // gain one redundant parallel edge per fragment - pushing the coalesced vertex
    // (now representing the *whole* register commit in one unit) to 12+ direct
    // parents, which cascaded into a genuine internal error (a fan-tree node ended up
    // with an EXTERN vertex as one of its own children - never valid, EXTERN is only
    // ever a source) once the fan-in machinery tried to reduce that inflated count.
    // Called at every point a vertex becomes the definition of 'key' (both the
    // m_lastWriter and the m_regCommitOf side, and both the per-statement and the
    // coalesced-run path), purely to observe and report - it changes no graph state.
    //
    // Why it exists: when one variable is written from several mutually-exclusive
    // branches of an if/else (or of a lowered 'case'), and none of this file's
    // collapse detectors recognizes the shape, Phase 1 falls back to "whichever branch
    // the walk visits last defines the variable, unconditionally" - Architecture
    // Decision correction #3's own long-documented limitation. That fallback is
    // *silent*, which is the actual problem: a design hitting it compiles cleanly, runs,
    // and produces wrong values with nothing to point at. This makes it visible, using
    // the same always-on "- ButterSim Graph: ..." plain-stdout channel as
    // synthesizeHoldMultiArmOverride()'s own diagnostic (and for the same reason - it
    // reports something the developer genuinely needs to know about their design, not
    // something only a compiler developer debugging ButterSim would want).
    // True unless 'stmtp' is an assignment through a bit/part-select LHS - see
    // noteDefinition()'s own 'wholeVar' comment. An AstArraySel LHS deliberately counts
    // as whole: an array element is its own independent value, and two branches writing
    // the same constant-indexed element genuinely do compete.
    // Also false when the statement's own RHS *reads* the variable it writes: that makes
    // it a refinement of the previous definition rather than a replacement of it, so
    // "the last write defines the variable" is exactly correct and nothing is lost.
    // Real case this exists for, confirmed from a tree dump rather than assumed:
    // picorv32.v's '{decoded_imm_j[31:20], decoded_imm_j[10:1], ...} <= $signed(...)'
    // reaches ButterSim as five read-modify-write assignments (V3Expand's masked-insert
    // lowering - each one a plain VarRef LHS, not an AstSel, with a VarRef read of the
    // same variable in its own RHS), which the AstSel test alone therefore misses.
    //
    // A self-read registered in m_holdSelfRefs does NOT count as such a refinement,
    // deliberately: that is a *synthesized* "hold the previous cycle's value" reference
    // this file inserted itself (Capability 5, synthesizeHoldMultiArmOverride(),
    // maybeWrapGuardedHold()), not a read of an earlier definition from this same cycle.
    // Treating it as one hid the single most important case there is - N guarded writes
    // to one register each independently wrapped into their own self-holding task,
    // which is strictly worse than plain last-write-wins because the resulting tasks are
    // disconnected from each other (confirmed on tests/resetlast/resetlast.v: two separate
    // self-looping tasks for one 'out_reg', only one of them feeding the output).
    bool isWholeVarWrite(AstNode* stmtp) const {
        const AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        if (!assignp) return true;  // not an assignment at all - stay conservative
        if (VN_IS(assignp->lhsp(), Sel)) return false;
        const AstVarRef* lhsRefp = VN_CAST(assignp->lhsp(), VarRef);
        int lhsElemIdx = -1;
        if (!lhsRefp) {
            if (const AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel)) {
                lhsRefp = VN_CAST(wselp->fromp(), VarRef);
            } else if (const AstArraySel* const aselp = VN_CAST(assignp->lhsp(), ArraySel)) {
                lhsRefp = VN_CAST(aselp->fromp(), VarRef);
                if (const AstConst* const idxp = VN_CAST(aselp->bitp(), Const)) {
                    lhsElemIdx = idxp->toSInt();
                }
            }
        }
        if (lhsRefp && assignp->rhsp()->exists([&](const AstVarRef* refp) {
                if (refp->varp() != lhsRefp->varp() || !refp->access().isReadOrRW()
                    || m_holdSelfRefs.count(refp)) {
                    return false;
                }
                if (lhsElemIdx >= 0) {
                    const AstArraySel* const raselp = VN_CAST(refp->backp(), ArraySel);
                    const AstConst* const ridxp
                        = raselp ? VN_CAST(raselp->bitp(), Const) : nullptr;
                    return ridxp && ridxp->toSInt() == lhsElemIdx;
                }
                return true;
            })) {
            return false;
        }
        return true;
    }

    // Whether 'stmtp' writes (any part of) 'varp' - the gate for the RMW-base-read
    // chain rule in wireStatementDeps()'s register-read handling: only a statement's
    // read of its OWN target register chains to a same-phase previous writer.
    static bool stmtWritesVar(AstNode* stmtp, const AstVar* varp) {
        return stmtp->exists([&](const AstVarRef* refp) {
            return refp->varp() == varp && refp->access().isWriteOrRW();
        });
    }

    static bool isPurePrimaryOutputTap(AstNode* stmtp, const AstVar* arrayVarp) {
        bool hasPrimaryOutWrite = false;
        const bool hasNonTapRef = stmtp->exists([&](const AstVarRef* refp) {
            const AstVar* const vp = refp->varp();
            if (!vp || vp == arrayVarp) return false;
            if (refp->access().isWriteOrRW()) {
                if (!vp->isPrimaryIO()) return true;
                hasPrimaryOutWrite = true;
                return false;
            }
            return !vp->isPrimaryIO();
        });
        return hasPrimaryOutWrite && !hasNonTapRef;
    }

    // 'wholeVar' is false for a write that only defines part of the variable (a
    // bit/part-select LHS), which is never a *competing* definition even though it
    // updates the same whole-variable alias key: Verilator lowers a concatenated
    // part-select LHS into one assignment per disjoint range, so picorv32.v's own
    // '{decoded_imm_j[31:20], decoded_imm_j[10:1], ...} <= ...' becomes 5 assignments
    // that between them define the variable exactly once. Reporting those as 5
    // last-write-wins definitions was a real false positive in this diagnostic's first
    // version, corrected here. Note the flip side, documented rather than hidden: two
    // *branches* that both write the same part-select range are a genuine displacement
    // this now stays quiet about - no design has hit that yet, and over-reporting a
    // correct design is the worse failure for a diagnostic whose whole purpose is to
    // draw attention.
    void noteDefinition(const VarKey& key, BtrSimTaskVertex* vtxp, FileLine* flp,
                        bool wholeVar = true) {
        if (!wholeVar) return;
        // The liveness scan re-walks everything read-only; counting its definitions too
        // would double-report every variable.
        if (m_livenessScanActive) return;
        const std::string& vname = key.varp->name();
        if (vname.rfind("__VdlySet__", 0) == 0 || vname.rfind("__Vdly_Set__", 0) == 0
            || vname.rfind("__VdlyCommitQueue", 0) == 0) {
            return;
        }
        const auto it = m_definerThisPhase.find(key);
        if (it != m_definerThisPhase.end() && it->second != vtxp) {
            // Only the whole-variable (wordOffset == -1), first word (wordOffset == 0), or
            // per-element offset for an unpacked array is reported, not each subsequent word of
            // a wide scalar: reporting per word would turn one displaced 1024-bit register into
            // 16 identical lines.
            const bool isUnpackArr
                = key.varp->dtypep() && VN_IS(key.varp->dtypep()->skipRefp(), UnpackArrayDType);
            if (key.wordOffset <= 0 || isUnpackArr) {
                const std::string name = key.varp->prettyName();
                auto& info = m_lastWriteWins[name];
                if (info.displacedCount == 0) {
                    info.displacedLoc = it->second->origp() ? it->second->origp()->fileline()->ascii()
                                                            : std::string{"<synthesized>"};
                }
                ++info.displacedCount;
                info.firstLoc = flp ? flp->ascii() : std::string{"<synthesized>"};
            }
        }
        m_definerThisPhase[key] = vtxp;
    }

    // Emitted once, at the end of build(), rather than per displacement: a variable
    // written from 15 branches displaces 14 earlier definitions, and 14 lines about one
    // variable would bury the other variables entirely.
    // Every EXTERN is a promise to the harness: "drive this every cycle or the design will
    // not run". That promise can only be kept for a PRIMARY INPUT, so an EXTERN for anything
    // else is a modelling failure, not a design property - the read simply failed to find its
    // writer. It has been a real bug every single time it has appeared in this backend:
    // picorv32's 'current_pc' and 'mem_la_wstrb', its ENABLE_MUL 'pcpi_int_wr'/'pcpi_int_rd',
    // and spimemio's 'next_fetch'. Each was found by hand, late, after a design that had
    // already compiled cleanly turned out to deadlock; each would have been a one-line report
    // here.
    //
    // Deliberately a loud report rather than a hard error: an undriven signal in someone
    // else's RTL is legitimate (Verilator warns about it itself), and failing the compile would
    // turn a diagnosable modelling gap into an unusable backend. tests/extern_census.sh is
    // the gate - it sweeps every design and returns nonzero if any of them reports one.
    void reportInternalExterns() {
        std::vector<std::string> names;
        for (const auto& pair : m_externOf) {
            const AstVar* const varp = pair.first.varp;
            if (!varp) continue;
            if (varp->isPrimaryIO() && !varp->isWritable()) continue;  // a real input port
            names.push_back(varp->prettyName());
        }
        if (names.empty()) return;
        std::sort(names.begin(), names.end());
        names.erase(std::unique(names.begin(), names.end()), names.end());
        std::cout << "- ButterSim Graph: " << names.size()
                  << " EXTERN(s) are NOT primary inputs - no harness can drive these, so the "
                     "design will stall; each is a read whose writer this pass failed to find:\n";
        for (const std::string& name : names) std::cout << "-   '" << name << "'\n";
    }

    void reportLastWriteWins() {
        if (m_lastWriteWins.empty()) return;
        // Split by whether the same variable was successfully folded in ANOTHER scope.
        //
        // Verilator replicates a combinational block into every region that reads it
        // (V3SchedReplicate), so one 'always @*' variable can appear in two functions: folded
        // correctly in the combinational one, and last-write-wins in the NBA one where the
        // reads sit above the replicated copy. That second copy is DEAD - nothing in its own
        // phase reads it after the writes, and the reads there resolve to the folded copy - so
        // the modeled value is right and there is nothing to fix.
        //
        // Reporting both cases identically is not a cosmetic problem. picorv32's
        // 'mem_rdata_word' (the byte/half/word extractor every lb/lh/lw goes through) was
        // listed here for a long time and read as the one remaining mismodeled variable on the
        // design; it was correct all along, which cost real time to establish - a value trace
        // showing mem_rdata_word == mem_rdata for mem_wordsize==0, plus an isolated repro
        // (tests/combmuxread/combmuxread.v) that exercises every arm and passes.
        std::map<std::string, LastWriteWinsInfo> real, replicated;
        for (const auto& pair : m_lastWriteWins) {
            (m_muxFoldedNames.count(pair.first) ? replicated : real).emplace(pair.first,
                                                                            pair.second);
        }
        const auto emit = [](const std::map<std::string, LastWriteWinsInfo>& group) {
            for (const auto& pair : group) {
                std::cout << "-   '" << pair.first << "': " << (pair.second.displacedCount + 1)
                          << " definitions in one phase; kept " << pair.second.firstLoc
                          << ", first dropped one was " << pair.second.displacedLoc << "\n";
            }
        };
        if (!real.empty()) {
            std::cout << "- ButterSim Graph: " << real.size()
                      << " variable(s) written from several mutually-exclusive branches that no "
                         "collapse detector recognized - each resolved by LAST-WRITE-WINS, so "
                         "only the final branch's value is modeled (see V3BtrSimGraph.cpp's "
                         "Architecture Decision correction #3):\n";
            emit(real);
        }
        if (!replicated.empty()) {
            std::cout << "- ButterSim Graph: " << replicated.size()
                      << " replicated combinational variable(s) also have a LAST-WRITE-WINS copy "
                         "in another phase, whose writes are dead because that phase's reads "
                         "resolve to the correctly folded copy - modeled value is correct, "
                         "listed only so the duplicate is not mistaken for a missing one:\n";
            emit(replicated);
        }
    }

    void resolveStmtDependencies(AstNode* stmtp, BtrSimTaskVertex* vtxp,
                                  std::unordered_set<VarKey, VarKeyHash>& seenReadKeys) {
        // See resolveWordOffsets()'s own comment for what this resolves and why.
        const std::unordered_map<const AstVarRef*, std::pair<int, uint32_t>> resolvedOfRef
            = resolveWordOffsets(stmtp);

        // A write is a register commit if its target has btrsimClockedState() set (by
        // V3Delayed, on the *original* variable - see V3BtrSimGraph.h) - regardless of
        // whether this particular statement is an AstAssignDly or a plain AstAssign.
        // When V3LifePost's shadow-variable squash optimization fires, the surviving
        // AstAssignDly targets the original variable directly. When it doesn't (e.g.
        // here, because the register is read by more than one downstream statement),
        // the surviving AstAssignDly instead targets a same-cycle shadow temporary,
        // and the real commit to the original variable happens via a later plain
        // AstAssign(orig = shadow) - which this check finds just as well, since it
        // doesn't care which statement kind performs the write.
        stmtp->foreach([&](AstVarRef* refp) {
            // A synthesizeHoldMultiArmOverride()-constructed self-reference (see
            // m_holdSelfRefs' own declaration comment) - intercepted here, before
            // the ordinary same-cycle m_lastWriter lookup below, since that lookup
            // would otherwise find this exact statement's own write (registered by
            // this same foreach pass, on whichever AstVarRef occurrence - the LHS -
            // it visits first) and correctly-for-an-ordinary-case-but-wrongly-here
            // skip creating any edge for what it assumes is a same-cycle self-
            // reference. Always resolves to a genuine, unconditional cross-cycle
            // self-loop edge (writerp==readerp==vtxp) - safe and correctly excluded
            // from every later pass's own cross-cycle-sensitive logic (Coarsen's
            // Constraint 0, computeHopDepths()'s/computeCriticalPath()'s own
            // relaxation, and METIS's CSR construction, which already skips any
            // edge whose two endpoints resolve to the same metis/mega-node index -
            // confirmed by direct reading of each, not assumed) purely because
            // isCrossCycle() is true, with no additional special-casing needed
            // anywhere else in the pipeline.
            if (refp->access().isReadOrRW() && m_holdSelfRefs.count(refp)) {
                AstVar* const holdVarp = refp->varp();
                if (!holdVarp->btrsimClockedState()) {
                    const auto resIt = resolvedOfRef.find(refp);
                    const int holdOff = resIt != resolvedOfRef.end() ? resIt->second.first : -1;
                    const uint32_t holdW = resIt != resolvedOfRef.end() ? resIt->second.second
                                                                        : edgeBitWidth(holdVarp);
                    if (seenReadKeys.insert(VarKey{holdVarp, holdOff}).second) {
                        m_readVars.insert(holdVarp);
                        addOrMergeDataEdge(vtxp, vtxp, holdVarp, holdOff >= 0 ? holdOff : 0, holdW,
                                          /*isCrossCycle:*/ true);
                    }
                    return;
                }
                // A REGISTER's hold self-reference deliberately falls through to the
                // ordinary register-read path below instead of hard-coding the self-
                // loop. For a lone guarded write the outcome is identical (the
                // pendingRegReads resolution finds this same vertex as the commit and
                // addOrMergeDataEdge(commitp, readerp, ...) with commitp==readerp IS
                // the cross-cycle self-loop), but for a register updated by a CHAIN
                // of partial-field statements (see m_regWriterThisPhase's own
                // comment; tests/immscramble/immscramble.v) the hardcoded self-loop delivered
                // the vertex's own stale PARTIAL word as a second inbound edge
                // alongside the chain-base edge - both carrying the same variable
                // into the same task local, where whichever the emitter loaded last
                // silently won. The fall-through resolves the hold and the RMW base
                // read as ONE deduped key: chain members bind same-cycle to the
                // previous statement, the chain head cross-cycle to the FINAL commit
                // (the whole previous word, not its own slice of it).
            }
            AstVar* const varp = refp->varp();
            // Dynamic-array variable (see m_dynamicArrayVars's own comment): every
            // access - read or write, static or dynamic index alike - is tracked
            // purely as an ordering edge to/from that array's one barrier vertex,
            // never through the ordinary VarKey-based per-word tracking below (which
            // assumes a compile-time-known word address - the opposite of this
            // variable's own storage model, a single monolithic tile-memory-backed
            // structure Phase 6 will address at a possibly-runtime-computed offset).
            // Edges carry no payload (width 0) - they encode ordering only; the
            // array's actual data moves directly between an accessing task's body and
            // tile memory, a side-channel outside the ordinary push_args/argSlot/
            // memOffset edge model (see V3BtrSimDAllocateArgs.cpp/V3BtrSimDEmitTask.cpp).
            if (m_dynamicArrayVars.count(varp)) {
                BtrSimTaskVertex& barrierp = barrierVertexFor(varp);
                // Recorded here, at creation time, rather than left to be rediscovered
                // from edge topology later - see BtrSimTaskVertex::dynArrayVarp()'s own
                // comment for why: Phase 4's fan-in/fan-out redirection can move a real
                // vertex's edge off the barrier entirely once there are >8 real writers/
                // readers, so "is a barrier my direct neighbor" is not a reliable Phase-6
                // test in general, only for a small (<=8-writer/reader) array.
                if (&barrierp != vtxp) vtxp->dynArrayVarp(varp);
                if (refp->access().isWriteOrRW()) {
                    m_writtenVars.insert(varp);
                    if (varp->btrsimClockedState()) vtxp->isRegCommit(true);
                    if (&barrierp != vtxp && !findMergeableEdge(vtxp, &barrierp, false)) {
                        new BtrSimTaskEdge{&m_graph, vtxp, &barrierp, 0, false};
                    }
                }
                if (refp->access().isReadOrRW()) {
                    m_readVars.insert(varp);
                    const bool crossCycle = varp->btrsimClockedState();
                    if (&barrierp != vtxp && !findMergeableEdge(&barrierp, vtxp, crossCycle)) {
                        new BtrSimTaskEdge{&m_graph, &barrierp, vtxp, 0, crossCycle};
                    }
                }
                // Keep this array's conflicting accesses in Verilator's own statement order
                // within the cycle - see m_dynArrayOrderOf's own comment for the
                // read-modify-write bug the barrier edges above do not cover, and for the
                // two ways an imprecise version of this costs depth. Zero-width and
                // same-cycle: ordering only, exactly like the barrier edges above.
                if (&barrierp != vtxp) {
                    const bool isWrite = refp->access().isWriteOrRW();
                    const bool vertexWritesArr = stmtWritesVar(stmtp, varp);
                    const auto resolvedIdxIt = resolvedOfRef.find(refp);
                    const int idxKey = resolvedIdxIt != resolvedOfRef.end()
                                           ? resolvedIdxIt->second.first
                                           : kDynArrayUnknownIdx;
                    DynArrayOrder& ord = m_dynArrayOrderOf[varp];
                    // 'fromp == top' is the read-modify-write case: one vertex contributes
                    // both a READ and a WRITE ref to the same array, in either visit order,
                    // and must not be made to precede itself.
                    const auto orderPair = [&](BtrSimTaskVertex* fromp, BtrSimTaskVertex* top) {
                        if (!fromp || !top || fromp == top) return;
                        if (findMergeableEdge(fromp, top, false)) return;
                        new BtrSimTaskEdge{&m_graph, fromp, top, 0, false};
                    };
                    if (varp->btrsimClockedState() && !vertexWritesArr
                        && !isPurePrimaryOutputTap(stmtp, varp)) {
                        orderPair(vtxp, ord.firstUnknownWriterp);
                        if (idxKey == kDynArrayUnknownIdx) {
                            for (const auto& kv : ord.firstWriterOfIdx) orderPair(vtxp, kv.second);
                            if (ord.unknownReadersSinceWrite.empty()
                                || ord.unknownReadersSinceWrite.back() != vtxp) {
                                ord.unknownReadersSinceWrite.push_back(vtxp);
                            }
                        } else {
                            const auto it = ord.firstWriterOfIdx.find(idxKey);
                            if (it != ord.firstWriterOfIdx.end()) {
                                orderPair(vtxp, it->second);
                            }
                            auto& rvec = ord.readersSinceWriteOfIdx[idxKey];
                            if (rvec.empty() || rvec.back() != vtxp) rvec.push_back(vtxp);
                        }
                    } else if (!isWrite) {
                        orderPair(ord.lastUnknownWriterp, vtxp);
                        if (idxKey == kDynArrayUnknownIdx) {
                            for (const auto& kv : ord.lastWriterOfIdx) orderPair(kv.second, vtxp);
                            if (ord.lastUnknownWriterp != vtxp
                                && (ord.unknownReadersSinceWrite.empty()
                                    || ord.unknownReadersSinceWrite.back() != vtxp)) {
                                ord.unknownReadersSinceWrite.push_back(vtxp);
                            }
                        } else {
                            const auto wit = ord.lastWriterOfIdx.find(idxKey);
                            if (wit != ord.lastWriterOfIdx.end()) orderPair(wit->second, vtxp);
                            if ((wit == ord.lastWriterOfIdx.end() || wit->second != vtxp)) {
                                auto& rvec = ord.readersSinceWriteOfIdx[idxKey];
                                if (rvec.empty() || rvec.back() != vtxp) rvec.push_back(vtxp);
                            }
                        }
                    } else {
                        orderPair(ord.lastUnknownWriterp, vtxp);
                        if (idxKey == kDynArrayUnknownIdx) {
                            if (!ord.firstUnknownWriterp) ord.firstUnknownWriterp = vtxp;
                            for (const auto& kv : ord.lastWriterOfIdx) orderPair(kv.second, vtxp);
                            if (varp->btrsimClockedState()) {
                                for (BtrSimTaskVertex* rp : ord.unknownReadersSinceWrite) {
                                    orderPair(rp, vtxp);
                                }
                                for (const auto& kv : ord.readersSinceWriteOfIdx) {
                                    for (BtrSimTaskVertex* rp : kv.second) orderPair(rp, vtxp);
                                }
                            }
                            ord.lastUnknownWriterp = vtxp;
                            ord.lastWriterOfIdx.clear();
                            ord.unknownReadersSinceWrite.clear();
                            ord.unknownReaderCursorOfIdx.clear();
                            ord.readersSinceWriteOfIdx.clear();
                        } else {
                            ord.firstWriterOfIdx.emplace(idxKey, vtxp);
                            const auto wit = ord.lastWriterOfIdx.find(idxKey);
                            if (wit != ord.lastWriterOfIdx.end()) {
                                orderPair(wit->second, vtxp);
                            }
                            if (varp->btrsimClockedState()) {
                                size_t& cur = ord.unknownReaderCursorOfIdx[idxKey];
                                for (; cur < ord.unknownReadersSinceWrite.size(); ++cur) {
                                    orderPair(ord.unknownReadersSinceWrite[cur], vtxp);
                                }
                                const auto rit = ord.readersSinceWriteOfIdx.find(idxKey);
                                if (rit != ord.readersSinceWriteOfIdx.end()) {
                                    for (BtrSimTaskVertex* rp : rit->second) orderPair(rp, vtxp);
                                    rit->second.clear();
                                }
                            }
                            ord.lastWriterOfIdx[idxKey] = vtxp;
                        }
                    }
                }
                return;
            }
            const auto resolvedIt = resolvedOfRef.find(refp);
            const int wordOffset = resolvedIt != resolvedOfRef.end() ? resolvedIt->second.first : -1;
            const uint32_t width = resolvedIt != resolvedOfRef.end() ? resolvedIt->second.second
                                                                     : edgeBitWidth(varp);
            const VarKey key{varp, wordOffset};
            const bool isUnpackArr
                = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
            const VarKey defKey{varp, isUnpackArr ? wordOffset : -1};
            const VarKey noteKey{varp, (isUnpackArr || wordOffset >= 0) ? wordOffset : -1};
            if (refp->access().isWriteOrRW()) {
                m_writtenVars.insert(varp);
                if (varp->btrsimClockedState()) {
                    vtxp->isRegCommit(true);
                    // A resolved (>=0) offset may cover more than one word (e.g. a
                    // 192-bit AstSel part-select spans 3) - record every word it
                    // actually covers, not just the first, via recordWriterRange();
                    // it also handles the whole-variable alias itself. A wordOffset<0
                    // write already *is* the whole-variable case - no range needed.
                    noteDefinition(noteKey, vtxp, stmtp->fileline(),
                                   isWholeVarWrite(stmtp));
                    if (wordOffset >= 0) {
                        recordWriterRange(m_regCommitOf, varp, wordOffset, wordsForBits(width), vtxp);
                    } else if (!isUnpackArr && width > 64) {
                        recordWriterRange(m_regCommitOf, varp, 0, wordsForBits(width), vtxp);
                    } else {
                        m_regCommitOf[key] = vtxp;
                    }
                    // Same-phase walk-order tracking, for chained RMW reads - see
                    // m_regWriterThisPhase's own comment.
                    recordWriterRangeShadowed(m_regWriterThisPhase, m_regWriterShadowed,
                                              varp, wordOffset, wordsForBits(width), vtxp);
                } else if (!m_deadWriteStmts.count(stmtp)) {
                    // A dead write (see computeDeadWrites()) is deliberately NOT recorded
                    // as this key's last writer: no reader can observe it, and letting it
                    // overwrite the real (observable) writer would resolve every later
                    // deferred read of this key to a value that never reaches anything.
                    // m_writtenVars above is still updated either way, so SINK creation
                    // and every other "is this variable ever written" question is
                    // completely unaffected by this suppression.
                    noteDefinition(noteKey, vtxp, stmtp->fileline(),
                                   isWholeVarWrite(stmtp));
                    if (wordOffset >= 0) {
                        recordWriterRange(m_lastWriter, varp, wordOffset, wordsForBits(width), vtxp);
                    } else if (!isUnpackArr && width > 64) {
                        recordWriterRange(m_lastWriter, varp, 0, wordsForBits(width), vtxp);
                    } else {
                        m_lastWriter[key] = vtxp;
                    }
                    // Always the whole-variable alias, whatever this write's own offset -
                    // maybeWrapGuardedHold()'s question is "has anything defined this
                    // variable earlier in this cycle", and a part-select write has.
                    m_writtenThisPhase.insert(defKey);
                }
            }
            if (refp->access().isReadOrRW() && seenReadKeys.insert(key).second) {
                m_readVars.insert(varp);
                if (varp->btrsimClockedState()) {
                    // An RMW BASE read - a read of the very register this statement
                    // itself commits - binds same-cycle to the most recent same-phase
                    // writer, in walk order (see m_regWriterThisPhase's own comment;
                    // tests/immscramble/immscramble.v). When that writer is this vertex itself
                    // (whether it is depends only on AST child order), the shadowed
                    // map holds the statement BEFORE it in the chain. Only the
                    // statement's own target register chains: a read of any OTHER
                    // register - including by post-commit combinational replicas,
                    // which in the emitted nba function sit textually after the
                    // commits - keeps the pre-edge cross-cycle binding, which the
                    // one-cycle-shifted enactment already makes value-faithful to
                    // the scheduler's execution order. Chaining those too built a
                    // genuine same-cycle loop (commit -> comb replica -> commit) on
                    // tests/rv32i/rv32i.v's pc/pc_plus4/pc_next feedback, found as a
                    // "Loops detected in graph" internal error, not guessed.
                    BtrSimTaskVertex* chainp = nullptr;
                    const bool writesThisTarget = stmtp->exists([&](const AstVarRef* wrefp) {
                        if (wrefp->varp() != varp || !wrefp->access().isWriteOrRW()) return false;
                        if (!isUnpackArr || wordOffset < 0) return true;
                        const auto wIt = resolvedOfRef.find(wrefp);
                        return wIt != resolvedOfRef.end() && wIt->second.first == wordOffset;
                    });
                    if (writesThisTarget) {
                        chainp = findWriter(m_regWriterThisPhase, varp, wordOffset);
                        if (chainp == vtxp) {
                            chainp = findWriter(m_regWriterShadowed, varp, wordOffset);
                        }
                    }
                    if (chainp && chainp != vtxp) {
                        addOrMergeDataEdge(chainp, vtxp, varp,
                                          wordOffset >= 0 ? wordOffset : 0, width,
                                          /*isCrossCycle:*/ false);
                    } else {
                        m_pendingRegReads.push_back(PendingRegRead{key, width, vtxp});
                    }
                } else {
                    BtrSimTaskVertex* writerp = findWriter(m_lastWriter, varp, wordOffset);
                    if (!writerp) {
                        // Not found *yet* in this phase's incremental walk. Before
                        // falling back to EXTERN, check whether this exact key has
                        // exactly one write occurrence anywhere in the current phase
                        // (m_writeCountThisPhase, populated fresh per phase by
                        // countPhaseWrites() before this real walk runs) - if so, this
                        // is the Phase 1 NBA walk-order case (see countPhaseWrites()'s
                        // own comment): defer resolution to the end of this phase's
                        // walk instead of wiring a bogus EXTERN placeholder for what is
                        // really an ordinary internal signal this phase's own walk will
                        // reach in a moment. More than one write in this phase is a
                        // genuinely ambiguous multi-write case - preserve today's exact
                        // textual-order-sensitive behavior, do not touch, falls to
                        // EXTERN immediately and unconditionally. Exactly *zero* writes
                        // in this phase does not yet mean "genuine primary input" -
                        // see m_pendingCrossPhaseReads' own header comment (found real
                        // on picorv32.v): if m_writeCountWholeBuild (known upfront - see
                        // its own comment) confirms exactly one write anywhere in the
                        // whole per-cycle template, defer to the very end of build()
                        // instead, where that not-yet-walked *later* phase's own writer
                        // vertex will actually exist to resolve it, correctly, as a
                        // cross-cycle edge. A whole-build count of zero (a genuine
                        // primary input) or more than one (ambiguous across phases)
                        // falls to EXTERN immediately, same timing as before this fix.
                        const bool writesThisTarget = stmtp->exists([&](const AstVarRef* wrefp) {
                            if (wrefp->varp() != varp || !wrefp->access().isWriteOrRW()) {
                                return false;
                            }
                            if (!isUnpackArr || wordOffset < 0) return true;
                            const auto wIt = resolvedOfRef.find(wrefp);
                            return wIt != resolvedOfRef.end() && wIt->second.first == wordOffset;
                        });
                        const auto countIt = m_writeCountThisPhase.find(key);
                        if (countIt != m_writeCountThisPhase.end() && countIt->second == 1) {
                            m_pendingPhaseReads.push_back(
                                PendingPhaseRead{key, width, vtxp, writesThisTarget});
                        } else if ((countIt == m_writeCountThisPhase.end()
                                    && m_writeCountWholeBuild[key] >= 1)
                                   || m_muxFoldedNames.count(varp->prettyName())) {
                            m_pendingCrossPhaseReads.push_back(
                                PendingCrossPhaseRead{key, width, vtxp, writesThisTarget});
                        } else {
                            // No writer anywhere in the modeled per-cycle logic: a bare
                            // primary input or external stimulus signal with no internal
                            // RTL writer - wire from a synthetic EXTERN source instead of
                            // leaving an untracked graph input, so downstream partitioning
                            // and argument allocation see a regular incoming edge and
                            // V3EmitBtrSim emits typed btrsim_io::push_inputs() helpers in btrsim_io.h
                            // for runner.cpp (RefSim and Big Core u_big) to drive across
                            // every simulated clock cycle without any testbench backdoors.
                            //
                            writerp = &externVertexFor(key);
                        }
                    }
                    if (writerp && writerp != vtxp) {
                        if (!isUnpackArr && wordOffset < 0 && width > 64 && !writerp->isExtern()) {
                            const int totalWords = wordsForBits(width);
                            for (int dw = 0; dw < totalWords; ++dw) {
                                BtrSimTaskVertex* const wvtxp = findWriter(m_lastWriter, varp, dw);
                                if (wvtxp && wvtxp != vtxp) {
                                    const uint32_t wbits = std::min<uint32_t>(
                                        64U, width - static_cast<uint32_t>(dw) * 64U);
                                    addOrMergeDataEdge(wvtxp, vtxp, varp, dw, wbits,
                                                       /*isCrossCycle:*/ false);
                                }
                            }
                        } else {
                            addOrMergeDataEdge(writerp, vtxp, varp,
                                               wordOffset >= 0 ? wordOffset : 0, width,
                                               /*isCrossCycle:*/ false);
                        }
                    }
                }
            }
        });
    }

    // Create (or reuse) the vertex for one leaf statement, wire its data-dependency
    // edges against everything seen so far, and update the writer maps. Does not
    // recurse into stmtp's children - by the time this is called, stmtp has already
    // been determined to be a real unit of work, not compiler dispatch scaffolding.
    // Restores a guard that visitStmt()'s AstIf handling would otherwise drop, for the one
    // case where dropping it is not merely imprecise but wrong.
    //
    // visitStmt() deliberately recurses into both branches of an AstIf and discards the
    // condition - ButterSim task firing is dataflow-driven, not condition-gated, so a guarded
    // computation normally just runs unconditionally and its result is selected downstream.
    // That is fine as long as SOMETHING defines the variable when the guard is false. When
    // nothing does, real RTL simply keeps whatever the variable already held - so dropping the
    // guard models it as unconditionally rewritten every cycle, a silently wrong value.
    //
    // So rewrite the statement in place into 'varp = guard ? <rhs> : varp'. Where that
    // self-reference RESOLVES is the whole subtlety, and there are two answers (see the
    // decision block inside the function): the previous cycle's value, via m_holdSelfRefs'
    // unconditional cross-cycle self-loop - the same mechanism synthesizeGuardedRegHold() and
    // synthesizeHoldMultiArmOverride() use - or, when an earlier definition already ran in
    // this cycle, that definition's result via an ordinary same-cycle read. The second case is
    // what makes a blocking ACCUMULATOR (picorv32's next_irq_pending, isolated as
    // tests/irqaccum/irqaccum.v) modelable at all.
    //
    // Hooked here, at the single point every write becomes a vertex, rather than at each
    // synthesis site - so it covers a plain guarded write, a collapsed reset-then-override,
    // and a collapsed multi-arm chain identically, and it runs AFTER those collapses, so the
    // value being wrapped is already the complete one rather than a fragment.
    //
    // Registers are excluded: a guarded register write is matchGuardedRegHoldWrite()'s
    // (Capability 5's) job, which runs earlier and has its own deferral logic for competing
    // detectors. Dynamic-array variables are excluded too - they never use this VarKey
    // machinery, tracking order through their own barrier vertex instead.
    // True if varp is read anywhere in the current phase that is NOT inside 'ifp' - i.e.
    // somewhere the guard is not known to hold. Only then does the guard-false case actually
    // become observable, and only then is a hold needed. Cached per (varp, ifp): the scan is
    // O(phase) and a phase can offer many candidates.
    //
    // Every AstCFunc the current phase's walk reaches, computed once per phase (the scan below
    // runs for every hold candidate, and collectMuxScopes() is itself O(phase)).
    void indexGuardReadSpansNode(const AstNode* nodep, int& clock) {
        for (const AstNode* curp = nodep; curp; curp = curp->nextp()) {
            const int tin = ++clock;
            if (const AstVarRef* const refp = VN_CAST(curp, VarRef)) {
                if (refp->access().isReadOrRW() && refp->varp()) {
                    const auto it = m_phaseVarReadSpan.find(refp->varp());
                    if (it == m_phaseVarReadSpan.end()) {
                        m_phaseVarReadSpan.emplace(refp->varp(), std::make_pair(tin, tin));
                    } else {
                        it->second.first = std::min(it->second.first, tin);
                        it->second.second = std::max(it->second.second, tin);
                    }
                }
            }
            if (curp->op1p()) indexGuardReadSpansNode(curp->op1p(), clock);
            if (curp->op2p()) indexGuardReadSpansNode(curp->op2p(), clock);
            if (curp->op3p()) indexGuardReadSpansNode(curp->op3p(), clock);
            if (curp->op4p()) indexGuardReadSpansNode(curp->op4p(), clock);
            if (const AstIf* const ifp = VN_CAST(curp, If)) {
                m_phaseIfSpan[ifp] = std::make_pair(tin, clock);
            }
        }
    }

    const std::vector<AstCFunc*>& curPhaseScopes() {
        if (m_curPhaseScopes.empty() && m_curPhaseRootp) {
            std::unordered_set<AstCFunc*> seen;
            collectMuxScopes(m_curPhaseRootp, m_curPhaseScopes, seen);
            int clock = 0;
            for (AstCFunc* const scopep : m_curPhaseScopes) {
                indexGuardReadSpansNode(scopep->stmtsp(), clock);
            }
        }
        return m_curPhaseScopes;
    }

    bool readOutsideGuard(const AstVar* varp, AstIf* ifp) {
        curPhaseScopes();
        const auto vIt = m_phaseVarReadSpan.find(varp);
        if (vIt == m_phaseVarReadSpan.end()) return false;
        const auto ifIt = m_phaseIfSpan.find(ifp);
        if (ifIt == m_phaseIfSpan.end()) return true;
        const bool found
            = vIt->second.first < ifIt->second.first || vIt->second.second > ifIt->second.second;
        UINFO(7, "readOutsideGuard " << varp->prettyName() << " vs if@"
                  << ifp->fileline()->ascii() << " -> " << (found ? "OUTSIDE" : "covered"));
        return found;
    }

    // Why a candidate was NOT given a hold. Permanent and compile-time-gated (UINFO 5, same
    // level as the success line below), not an add-then-remove trace: every one of the four
    // gates above has cost an instrumented rebuild to answer at least once, and on a design
    // the size of picorv32 "which gate?" is not answerable by reading. Mirrors muxDecline().
    void holdDecline(const AstVar* varp, AstNode* stmtp, const char* why) const {
        UINFO(5, "guarded-hold declined: " << varp->prettyName() << " at "
                  << stmtp->fileline()->ascii() << " - " << why);
    }

    // Records which clock epoch a freshly created vertex's statements belong to. Called at
    // every site that builds a vertex from real RTL statements (never for a synthetic EXTERN/
    // SINK/relay - those belong to the harness boundary, not to a half of the period).
    void stampEpoch(BtrSimTaskVertex* vtxp) const {
        vtxp->epoch(m_curEpoch);
        vtxp->triggerVecp(m_curTriggerVecp);
    }

    void maybeWrapGuardedHold(AstNode* stmtp) {
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        if (!assignp) return;
        AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef);
        if (!refp) return;  // only a whole-variable scalar write; a part-select is not this
        AstVar* const varp = refp->varp();
        if (!m_curGuardp || !m_curGuardIfp) {
            holdDecline(varp, stmtp, "not under any guard this pass tracked");
            return;
        }
        if (varp->btrsimClockedState()) return;
        if (m_dynamicArrayVars.count(varp)) return;
        if (edgeBitWidth(varp) > 64) return;
        // V3Delayed's own staging temporaries (__VdlyVal/__VdlyDim0/...) are excluded: they
        // are not design variables, and their guard is already enforced downstream by the
        // companion __VdlySet-gated commit, so holding them adds cross-cycle edges for no
        // semantic gain. Observed firing on picorv32's cpuregs shadow pair before this check.
        if (isDelayedNbaTemp(varp)) return;
        // The guard-false case has to be OBSERVABLE for a hold to be needed. If every read of
        // this variable sits inside the guard, dropping the guard changes nothing anyone can
        // see, and wrapping anyway would add a pointless cross-cycle self-edge - which is
        // exactly what happened to picorv32's current_pc (all its reads live inside the same
        // cpu_state_fetch guard), inflating its graph from 20 DTTs to 28 with no correctness
        // difference. nestedreset's own scratch, by contrast, is read by 'out_q <= scratch'
        // OUTSIDE the guard, which is precisely why it must hold.
        if (!readOutsideGuard(varp, m_curGuardIfp)) {
            holdDecline(varp, stmtp, "every read of it sits inside this same guard");
            return;
        }
        // --- WHICH value the guard-false case must hold -------------------------------------
        //
        // Two genuinely different answers, and picking the wrong one is a wrong value either
        // way. If an EARLIER definition of this variable already ran in this cycle, that
        // definition's result is what the variable holds at this point in the block, so the
        // hold is a SAME-cycle read of it. Only when nothing has defined it yet this cycle is
        // the held value really the previous cycle's - which is all m_holdSelfRefs can express
        // (it forces an unconditional cross-cycle self-loop, see its own comment).
        //
        // This is the whole reason a blocking ACCUMULATOR was mismodeled. picorv32's
        // next_irq_pending is seeded from a register, read-modify-written under several
        // guards, and finally committed; the reset arm's 'next_irq_pending = 0' has no
        // self-read, so with its guard dropped it looked like an unconditional whole-variable
        // overwrite and last-write-wins discarded the seed and every RMW above it. The emitted
        // code was two disconnected task chains, the first pushing nothing at all.
        const bool haveEarlierDef = m_writtenThisPhase.count(VarKey{varp, -1}) != 0;
        // An RHS that already reads varp is a read-modify-write. UNGUARDED that is an ordinary
        // accumulate and none of this applies - but guarded it is exactly this shape, and
        // dropping the guard accumulates every cycle instead of only when the guard holds.
        // This gate used to decline outright ("either a real accumulate or an existing hold;
        // either way it is not this shape"), which is what let picorv32's timer and buserror
        // bits - 'next_irq_pending[irq_timer] = 1' under 'if (timer - 1 == 0)', which Verilator
        // lowers to the whole-variable RMW 'next_irq_pending = 1 | next_irq_pending' - be set
        // unconditionally on every cycle.
        const bool selfAccumulate
            = assignp->rhsp()->exists([&](const AstVarRef* rp) { return rp->varp() == varp; });
        // Exactly one LOGICAL write in this phase (a collapsed reset+override pair counts as
        // one - see countWritesVisitStmtList()'s own mirroring comment). More than one used to
        // decline unconditionally, on the grounds that some other path may well define the
        // variable when this guard is false and guessing which wins is worse than leaving it
        // alone. That reasoning only holds while the hold has no way to NAME the other path:
        // once there is an earlier definition to bind to, or the statement is its own
        // accumulate base, the guard-false value is not a guess at all. A later definition
        // needs no accommodation either - it legitimately overrides, and if it is itself
        // guarded it gets its own hold when its turn comes.
        const auto countIt = m_writeCountThisPhase.find(VarKey{varp, -1});
        const bool singleWrite = countIt != m_writeCountThisPhase.end() && countIt->second == 1;
        if (!singleWrite && !haveEarlierDef && !selfAccumulate) {
            holdDecline(varp, stmtp,
                        "several writes in this phase, no earlier definition to bind to, and "
                        "not a self-accumulate");
            return;
        }
        FileLine* const fl = stmtp->fileline();
        AstVarRef* const selfRefp = new AstVarRef{fl, varp, VAccess::READ};
        // Registered - and so resolved as a cross-cycle self-loop - ONLY for the original
        // case: nothing defines this variable earlier in the cycle and the RHS does not read
        // it either, so the previous cycle's value is genuinely the only thing it can hold
        // (tests/nestedreset/nestedreset.v's 'scratch'). Otherwise leave it unregistered and let the
        // ordinary same-cycle m_lastWriter lookup bind it, which lands on exactly the same
        // definition the accumulate's own RHS read binds to - AstNodeAssign puts rhsp at op1
        // specifically so it is visited before lhsp ("Iteration is in order, and we want rhsp
        // to be visited first (which is the execution order)", src/V3AstNodeStmt.h), so this
        // statement's own write has not yet displaced m_lastWriter when the read resolves.
        // resolveStmtDependencies()'s seenReadKeys then dedups the two reads into one edge.
        if (!haveEarlierDef && !selfAccumulate) m_holdSelfRefs.insert(selfRefp);
        AstNodeExpr* const oldRhsp = assignp->rhsp()->unlinkFrBack();
        assignp->rhsp(new AstCond{fl, m_curGuardp->cloneTree(false), oldRhsp, selfRefp});
        UINFO(5, "guarded-hold restored: " << varp->prettyName() << " at " << fl->ascii());
    }

    static uint64_t btrsimHashExpr(const AstNode* nodep) {
        if (!nodep) return 0ULL;
        uint64_t h = 14695981039346656037ULL ^ static_cast<uint64_t>(nodep->type());
        h *= 1099511628211ULL;
        if (const AstVarRef* const vrp = VN_CAST(nodep, VarRef)) {
            h ^= static_cast<uint64_t>(reinterpret_cast<uintptr_t>(vrp->varp()));
            h *= 1099511628211ULL;
        } else if (const AstConst* const cp = VN_CAST(nodep, Const)) {
            h ^= static_cast<uint64_t>(cp->num().edataWord(0));
            h *= 1099511628211ULL;
        }
        for (const AstNode* cp = nodep->op1p(); cp; cp = cp->nextp()) {
            h ^= btrsimHashExpr(cp) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        for (const AstNode* cp = nodep->op2p(); cp; cp = cp->nextp()) {
            h ^= btrsimHashExpr(cp) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        for (const AstNode* cp = nodep->op3p(); cp; cp = cp->nextp()) {
            h ^= btrsimHashExpr(cp) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }

    uint32_t btrsimEstimateCondCost(const AstNode* condp,
                                  std::unordered_set<const AstVar*>& seenReadVars,
                                  std::unordered_set<uint64_t>& seenCondHashes) const {
        if (!condp) return 0;
        if (const AstLogAnd* const ap = VN_CAST(condp, LogAnd)) {
            return btrsimEstimateCondCost(ap->lhsp(), seenReadVars, seenCondHashes)
                   + btrsimEstimateCondCost(ap->rhsp(), seenReadVars, seenCondHashes);
        }
        if (const AstLogOr* const op = VN_CAST(condp, LogOr)) {
            return btrsimEstimateCondCost(op->lhsp(), seenReadVars, seenCondHashes)
                   + btrsimEstimateCondCost(op->rhsp(), seenReadVars, seenCondHashes);
        }
        const uint64_t ch = btrsimHashExpr(condp);
        if (!seenCondHashes.insert(ch).second) return 0U;  // W5-1b: GCC CSE reuses condition
        return btrsimEstimateNodeCost(condp, seenReadVars, seenCondHashes);
    }

    uint32_t btrsimEstimateNodeCost(const AstNode* nodep,
                                  std::unordered_set<const AstVar*>& seenReadVars,
                                  std::unordered_set<uint64_t>& seenCondHashes) const {
        if (!nodep) return 0;
        if (const AstNodeSel* const selp = VN_CAST(nodep, NodeSel)) {
            return 1U + btrsimEstimateNodeCost(selp->bitp(), seenReadVars, seenCondHashes);
        }
        if (const AstSel* const selp = VN_CAST(nodep, Sel)) {
            return 1U + btrsimEstimateNodeCost(selp->lsbp(), seenReadVars, seenCondHashes);
        }
        if (const AstConcat* const catp = VN_CAST(nodep, Concat)) {
            return btrsimEstimateNodeCost(catp->lhsp(), seenReadVars, seenCondHashes)
                   + btrsimEstimateNodeCost(catp->rhsp(), seenReadVars, seenCondHashes);
        }
        if (const AstCond* const condp = VN_CAST(nodep, Cond)) {
            const uint32_t cCost = btrsimEstimateCondCost(condp->condp(), seenReadVars, seenCondHashes);
            const uint32_t tCost = btrsimEstimateNodeCost(condp->thenp(), seenReadVars, seenCondHashes);
            const uint32_t eCost = btrsimEstimateNodeCost(condp->elsep(), seenReadVars, seenCondHashes);
            return (cCost > 0 ? 1U : 0U) + cCost + std::max(tCost, eCost);
        }
        if (const AstIf* const ifp = VN_CAST(nodep, If)) {
            const uint32_t cCost = btrsimEstimateCondCost(ifp->condp(), seenReadVars, seenCondHashes);
            uint32_t tCost = 0;
            for (const AstNode* sp = ifp->thensp(); sp; sp = sp->nextp()) {
                tCost += btrsimEstimateNodeCost(sp, seenReadVars, seenCondHashes);
            }
            uint32_t eCost = 0;
            for (const AstNode* sp = ifp->elsesp(); sp; sp = sp->nextp()) {
                eCost += btrsimEstimateNodeCost(sp, seenReadVars, seenCondHashes);
            }
            return 2U + cCost + std::max(tCost, eCost);
        }
        uint32_t selfCost = static_cast<uint32_t>(std::max(0, nodep->instrCount()));
        if (VN_IS(nodep, CCast) || VN_IS(nodep, Const)) {
            selfCost = 0;
        } else if (const AstVarRef* const vrp = VN_CAST(nodep, VarRef)) {
            if (vrp->access().isReadOrRW()) {
                selfCost = seenReadVars.insert(vrp->varp()).second ? 1U : 0U;
            } else {
                selfCost = 0U;
            }
        }
        for (const AstNode* cp = nodep->op1p(); cp; cp = cp->nextp()) {
            selfCost += btrsimEstimateNodeCost(cp, seenReadVars, seenCondHashes);
        }
        for (const AstNode* cp = nodep->op2p(); cp; cp = cp->nextp()) {
            selfCost += btrsimEstimateNodeCost(cp, seenReadVars, seenCondHashes);
        }
        for (const AstNode* cp = nodep->op3p(); cp; cp = cp->nextp()) {
            selfCost += btrsimEstimateNodeCost(cp, seenReadVars, seenCondHashes);
        }
        for (const AstNode* cp = nodep->op4p(); cp; cp = cp->nextp()) {
            selfCost += btrsimEstimateNodeCost(cp, seenReadVars, seenCondHashes);
        }
        return selfCost;
    }

    uint32_t btrsimEstimateVertexCost(const std::vector<AstNode*>& stmts,
                                    const AstNode* guardp = nullptr) const {
        std::unordered_set<const AstVar*> seenReadVars;
        std::unordered_set<uint64_t> seenCondHashes;
        uint32_t cost = btrsimEstimateCondCost(guardp, seenReadVars, seenCondHashes);
        for (const AstNode* const sp : stmts) {
            cost += btrsimEstimateNodeCost(sp, seenReadVars, seenCondHashes);
        }
        return std::max<uint32_t>(1U, cost);
    }

    BtrSimTaskVertex* makeLeafVertex(AstNode* stmtp) {
        const auto it = m_vertexOf.find(stmtp);
        if (it != m_vertexOf.end()) return it->second;

        maybeWrapGuardedHold(stmtp);
        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, stmtp};
        stampEpoch(vtxp);
        m_vertexOf.emplace(stmtp, vtxp);
        vtxp->instrCost(btrsimEstimateVertexCost(vtxp->origs()));
        UINFO(7, "new leaf vertex " << stmtp->fileline()->ascii() << " (" << stmtp->typeName()
                  << ")");

        bool sawIo = false;
        bool sawMain = false;
        stmtp->foreach([&](const AstNode* nodep) {
            if (isIoNode(nodep)) sawIo = true;
            if (needsMainTileNode(nodep)) sawMain = true;
            // Checked on *every* node's own dtype, not just AstVarRef's - a non-
            // synthesizable-typed computation (e.g. real arithmetic) can survive as
            // anonymous sub-expression nodes (AstMulD/AstAddD/a real-valued AstConst)
            // with zero surviving AstVarRef of that dtype, once V3Subst inlines away
            // the named intermediate variable that used to carry it (the same
            // elimination already documented elsewhere in this file for wide-value
            // temporaries - see the word-write-coalescing functions' own comments).
            if (dtypeNeedsMainTile(nodep->dtypep())) sawMain = true;
        });
        stmtp->foreach([&](const AstNodeCCall* callp) {
            if (isDpiCall(callp)) sawIo = true;
        });
        vtxp->isIoTask(sawIo);
        vtxp->needsMainTile(sawMain);

        std::unordered_set<VarKey, VarKeyHash> seenReadKeys;
        resolveStmtDependencies(stmtp, vtxp, seenReadKeys);
        return vtxp;
    }

    // Builds the effective guard for one branch of an AstIf, combining whatever
    // guard (if any) already applies from an enclosing if with this level's own
    // condition (negated for an else-branch). Needed for a dynamic-array write
    // nested more than one 'if' level deep, no-else at every level along the way
    // (tests/cache/cache.v's own 'if (wen) begin if (!hit) begin <writes> end else
    // begin <writes> end end' - the write-miss/write-hit array writes each need
    // 'wen && (!)hit', not just '(!)hit' alone). Confirmed as a real, previously
    // undetected bug via direct evidence, not guessed: 'wen' never appeared as a
    // dependency of anything at all in the generated graph (no EXTERN vertex for
    // it whatsoever) - every write silently became unconditional on wen, since
    // visitStmt()'s own peeling logic only ever combined a guarded write with
    // its own *immediate* enclosing if's condition, discarding every outer
    // level the moment a leftover statement (here, the entire nested if/else)
    // got re-visited via visitStmt() as if it were independent.
    //
    // Always returns a node safe to share unclonded across every vertex peeled
    // under it (mirroring how multiple vertices already share one uncloned
    // ifp->condp() today when there's no outer guard to combine with): a plain
    // condp with no outer guard is returned as-is (no clone at all, identical to
    // today); an outer guard forces a clone of everything embedded into the new,
    // freestanding AstAnd this then returns, since a still-linked node (condp
    // itself) cannot become a second node's child without first being cloned,
    // per this file's own established synthesizeConditionalOverride() precedent.
    // 'negate' uses AstLogNot (Verilog '!', a true logical negation - always exactly
    // 0 or 1 via its own dtypeSetBit(), regardless of condp's own width) rather than
    // AstNot (Verilog '~', bitwise) - found via a real, confirmed bug on
    // tests/cache/cache.v, not guessed: bitwise-NOT on a 1-bit value stored in a wider C++
    // type (e.g. CData/uint8_t for a 1-bit signal) flips every storage bit, not just
    // the meaningful one, so the result is *always* nonzero (hence always "true" in a
    // C++ boolean/ternary context) regardless of the operand's real value - this
    // synthesized else-branch guard for a design's own reset condition (built here
    // specifically because V3Const had already swapped the if/else order, so the
    // original AST has no real '!rst_n'/AstLogNot node left to reuse - the negation
    // has to be synthesized fresh) was therefore always true, permanently re-firing
    // the reset branch every cycle regardless of rst_n's own value and continuously
    // clobbering valid_ram/tag_ram back to their reset state - confirmed via a
    // targeted trace showing the synthesized guard reading exactly 1 at every single
    // firing, including every cycle where rst_n was 1.
    AstNodeExpr* combinedGuard(AstNodeExpr* outerGuardp, AstNodeExpr* condp, bool negate) {
        FileLine* const fl = condp->fileline();
        AstNodeExpr* const innerp = negate ? new AstLogNot{fl, condp->cloneTree(false)}
                                            : (outerGuardp ? condp->cloneTree(false) : condp);
        if (!outerGuardp) return innerp;
        // AstLogAnd (Verilog '&&'), NOT AstAnd ('&'), for exactly the same reason as the
        // AstLogNot above - and likewise found via a real bug, not inspection
        // (tests/bitguard/bitguard.v, isolating picorv32's ENABLE_MUL pcpi_mul unit, M5): a
        // condition V3Const lowered to a masked bit test ('mul_counter[6]' ->
        // '0x40 & counter') carries its truth in bit 6, and bitwise-ANDing it with an
        // already-boolean 0/1 guard gives '1 & 0x40' == 0, a synthesized path condition
        // that is constant FALSE. The mul unit's completion arm never fired,
        // pcpi_mul_ready never asserted, and the core waited on its first MUL forever.
        // AstLogAnd nonzero-tests both sides, whatever their widths.
        return new AstLogAnd{fl, outerGuardp->cloneTree(false), innerp};
    }

    // Walks headp's own sibling list, peeling off one recognized guarded dynamic-
    // array write at a time under the given (already-combined, see
    // combinedGuard()) guardp - either a multi-statement WordSel-run
    // (findGuardedDynArrayWordWriteRunAt()) or a single bare ArraySel write.
    // Shared by visitStmt()'s AstIf handling for *both* a then-branch and an
    // else-branch (when present), each under its own respective guardp, rather
    // than being inlined once for a then-only case as it originally was -
    // needed once a write could legitimately live directly in either branch of
    // a real if/else, not just under a single, else-less guard. Returns
    // whatever didn't match either shape, in original order, for the caller to
    // recurse into via visitStmt() under this same guardp (so a dynamic-array
    // write nested even deeper - e.g. inside a further nested if - still
    // inherits every enclosing level's own condition, not just this one).
    std::vector<AstNode*> peelGuardedDynArrayWrites(AstNode* headp, AstNodeExpr* guardp) {
        std::vector<AstNode*> leftover;
        for (AstNode* stmtp = headp; stmtp;) {
            AstNode* const savedNextp = stmtp->nextp();
            const GuardedWordWriteRun run = findGuardedDynArrayWordWriteRunAt(stmtp);
            if (!run.stmts.empty() && m_dynamicArrayVars.count(run.arrVarp)) {
                makeGuardedWordWriteVertex(guardp, run.stmts);
                stmtp = run.stmts.back()->nextp();
                continue;
            }
            if (AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign)) {
                AstNodeExpr* lhsBasep = assignp->lhsp();
                if (AstWordSel* const wselp = VN_CAST(lhsBasep, WordSel)) lhsBasep = wselp->fromp();
                else if (AstSel* const selp = VN_CAST(lhsBasep, Sel)) lhsBasep = selp->fromp();
                if (AstArraySel* const selp = VN_CAST(lhsBasep, ArraySel)) {
                    if (AstVarRef* const arrRefp = VN_CAST(selp->fromp(), VarRef)) {
                        if (m_dynamicArrayVars.count(arrRefp->varp())) {
                            makeGuardedWriteVertex(guardp, assignp);
                            stmtp = savedNextp;
                            continue;
                        }
                    }
                }
            }
            leftover.push_back(stmtp);
            stmtp = savedNextp;
        }
        return leftover;
    }

    // --- "Guarded register hold" detection ---------------------------------------
    //
    // Detects a write-enable-gated commit to a REAL register (btrsimClockedState()) -
    // e.g. picorv32.v's own 'if (mem_la_read || mem_la_write) mem_addr <=
    // mem_la_addr;' (RTL line 574-577), which can sit nested inside an outer
    // 'else' branch of its own (confirmed: mem_addr's own if lives inside
    // 'if (!resetn||trap) ... else begin if (mem_la_read||mem_la_write) ... end').
    // 'guardp' is the *already fully-combined* guard for this exact statement's
    // own position (folding in every enclosing level via combinedGuard(), exactly
    // like peelGuardedDynArrayWrites()'s own thenGuardp/elseGuardp) - this function
    // itself only ever sees one flat statement list, never an AstIf, so it has no
    // way to compute that combination itself.
    //
    // Neither matchResetThenOverride()/findResetThenMultiArmOverride() (both
    // require a *preceding, sibling-level* reset statement, which this shape
    // doesn't have - mem_addr has none anywhere in this design) nor
    // findHoldMultiArmOverrides() (explicitly excludes btrsimClockedState() - a
    // latch's own 'hold' is a genuinely different concept from a register's, and
    // that detector's own default value comes from having no reset at all, not
    // from "this specific branch doesn't write it") can resolve this - ordinary
    // "recurse into both branches, drop the condition" handling was silently
    // making the write-enable gate unconditional, confirmed via direct generated-
    // code inspection, not guessed: mem_addr's own SINK received the exact same
    // unconditional expression as mem_la_addr's own combinational SINK.
    //
    // Unlike Capability 1's own write-enable-gated *dynamic-array* write
    // (makeGuardedWriteVertex(), which keeps the guard as a real runtime 'if' in
    // the generated task body - safe there because a dynamic array's own storage
    // persists in tile memory regardless of whether this cycle's write actually
    // happens), a plain register's own value is carried forward *only* via this
    // cycle's own push_args call to its reader(s) - a task that conditionally
    // skipped its own push_args when the guard is false would leave any reader
    // waiting on that exact (func, ts) key stuck forever, the first cycle the
    // guard is ever false. This needs Gap 2's own "hold via self-referencing
    // cross-cycle edge" strategy instead (collapsing to one brand-new, fully
    // unconditional ternary at graph-build time - synthesizeHoldMultiArmOverride()'s
    // own approach), just gated on btrsimClockedState() (a real register) rather
    // than isLatched() (a combinational latch), and needing only a single arm
    // (already a complete 2-way decision: 'cond ? newVal : heldVal', not an N-arm
    // chain).
    //
    // Deliberately does not require the containing if to have no else (unlike
    // Capability 1's own single-statement bare-write case): findBothBranchesOverrides()/
    // findMultiArmOverrides() already fully consume a write appearing in *both*
    // branches of a real if/else earlier in this same dispatch, before this
    // function is ever reached - if a register write is still present in one
    // branch by this point, the other branch (whatever it is, if it exists at all)
    // provably does not also write this same variable, so "holds when this
    // branch's own guard is false" is correct regardless of what, if anything,
    // that other branch does.
    //
    // Only a bare AstVarRef LHS is recognized (a word-split wide register is a
    // documented boundary, matching findHoldMultiArmOverrides()'s own
    // rawWordIdx<0-only scope - not yet needed by any confirmed real shape).
    //
    // 'afterp' is the containing AstIf itself (whatever ifp peelGuardedRegHoldWrites()
    // was called on) - needed for hasLaterGuardedOverride()'s own forward scan below,
    // which starts searching from *its* own next sibling, not stmtp's (see that
    // function's own comment for why the two are genuinely different starting
    // points here, unlike findFollowingGuardIf()'s own single-statement case).
    AstNodeAssign* matchGuardedRegHoldWrite(AstNodeExpr* guardp, AstNode* afterp, AstNode* stmtp) {
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        if (!assignp) return nullptr;
        AstVar* varp = nullptr;
        int wordOffset = -1;
        if (AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef)) {
            varp = refp->varp();
        } else if (AstArraySel* const aselp = VN_CAST(assignp->lhsp(), ArraySel)) {
            AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
            AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
            if (!refp || !idxp || m_dynamicArrayVars.count(refp->varp())) return nullptr;
            if (wordsForBits(aselp->width()) != 1) return nullptr;
            varp = refp->varp();
            wordOffset = static_cast<int>(idxp->toSInt());
        } else {
            return nullptr;
        }
        if (!varp->btrsimClockedState()) return nullptr;
        // Safety check (matchResetThenOverride()'s own Safety Check 1, generalized
        // to the full combined guard rather than just this level's own condp() -
        // that's what actually gets evaluated in the synthesized ternary below):
        // the guard must not itself read the variable being held.
        if (guardp->exists([&](const AstVarRef* rp) { return rp->varp() == varp; })) {
            return nullptr;
        }
        if (VN_IS(assignp->rhsp(), Const) && hasLaterGuardedOverride(afterp, varp)) {
            return nullptr;
        }
        BtrSimTaskVertex* const priorp = findWriter(m_regCommitOf, varp, wordOffset);
        if (priorp && !priorp->isSynthetic() && priorp->origs().size() == 1) {
            AstNodeAssign* const priorAssignp = VN_CAST(priorp->origs().front(), NodeAssign);
            if (priorAssignp && VN_IS(priorAssignp->rhsp(), Const)) return nullptr;
        }
        return assignp;
    }

    bool hasLaterGuardedOverride(AstNode* afterp, AstVar* varp) {
        for (AstNode* candp = afterp->nextp(); candp; candp = candp->nextp()) {
            const bool touchesVar
                = candp->exists([&](const AstVarRef* refp) { return refp->varp() == varp; });
            if (!touchesVar) continue;
            return VN_IS(candp, If) && !VN_AS(candp, If)->elsesp();
        }
        return false;
    }

    void synthesizeGuardedRegHold(AstNodeExpr* guardp, AstNodeAssign* stmtp) {
        FileLine* const fl = stmtp->fileline();
        AstVar* varp = nullptr;
        AstNodeExpr* selfExprp = nullptr;
        AstNodeExpr* lhsClonep = nullptr;
        if (AstVarRef* const refp = VN_CAST(stmtp->lhsp(), VarRef)) {
            varp = refp->varp();
            AstVarRef* const selfRefp = new AstVarRef{fl, varp, VAccess::READ};
            m_holdSelfRefs.insert(selfRefp);
            selfExprp = selfRefp;
            lhsClonep = new AstVarRef{fl, varp, VAccess::WRITE};
        } else {
            AstArraySel* const aselp = VN_AS(stmtp->lhsp(), ArraySel);
            varp = VN_AS(aselp->fromp(), VarRef)->varp();
            AstVarRef* const selfRefp = new AstVarRef{fl, varp, VAccess::READ};
            m_holdSelfRefs.insert(selfRefp);
            selfExprp = new AstArraySel{fl, selfRefp, aselp->bitp()->cloneTree(false)};
            lhsClonep = aselp->cloneTree(false);
        }
        UINFO(7, "guarded-register-hold: " << varp->prettyName() << " at " << fl->ascii());

        AstNodeExpr* const condClonep = guardp->cloneTree(false);
        AstNodeExpr* const valClonep = stmtp->rhsp()->cloneTree(false);
        AstNodeExpr* const valuep = new AstCond{fl, condClonep, valClonep, selfExprp};
        AstAssign* const synthp = new AstAssign{fl, lhsClonep, valuep};

        m_deadWriteStmts.erase(stmtp);
        VL_DO_DANGLING(stmtp->unlinkFrBack()->deleteTree(), stmtp);
        makeLeafVertex(synthp);
    }

    // Mirrors peelGuardedDynArrayWrites()'s own structure/calling-convention exactly
    // (guardp already fully combined by the caller) but for
    // matchGuardedRegHoldWrite() above instead - a genuinely different synthesis
    // strategy (an unconditional, self-referencing ternary at graph-build time, not
    // a runtime-guarded task body), so kept as its own, separate peeling pass
    // rather than folded into peelGuardedDynArrayWrites() itself. Return value
    // (statements this pass didn't recognize) is discarded by every call site below
    // - each simply re-reads headp fresh afterward, exactly like
    // visitStmtList()'s own sequential findWordCopyRun()/findWordWriteRun()
    // chaining does, since an unlinkFrBack() during this pass already leaves
    // whatever's left correctly linked for the next pass to walk.
    std::vector<AstNode*> peelGuardedRegHoldWrites(AstIf* ifp, AstNode* headp, AstNodeExpr* guardp) {
        std::vector<AstNode*> leftover;
        for (AstNode* stmtp = headp; stmtp;) {
            AstNode* const savedNextp = stmtp->nextp();
            if (AstNodeAssign* const assignp = matchGuardedRegHoldWrite(guardp, ifp, stmtp)) {
                synthesizeGuardedRegHold(guardp, assignp);
                stmtp = savedNextp;
                continue;
            }
            leftover.push_back(stmtp);
            stmtp = savedNextp;
        }
        return leftover;
    }

    // Builds the vertex for a write-enable-gated dynamic-array write - 'if (condp)
    // stmtp;' with no else, where stmtp is a single dynamic-array write statement (see
    // visitStmt()'s own AstIf handling, which detects this exact shape before it would
    // otherwise fall through to the general "recurse into both branches, drop the
    // condition" path). Mirrors makeLeafVertex() almost exactly - keyed by stmtp (not
    // the enclosing AstIf), same isIoTask()/needsMainTile() scan, same
    // resolveStmtDependencies() call for the write itself - but additionally resolves
    // condp's own dependencies against the *same* vertex (using the *same* seenReadKeys
    // dedup set, so a variable referenced by both the guard and the write value only
    // ever gets one edge - resolveStmtDependencies() is already generic over any
    // AstNode*, not specifically a whole statement, so this needs no new machinery),
    // and records condp on the vertex for V3BtrSimDEmitTask.cpp's emitDynArrayAccessItem()
    // to render as a spliced runtime guard - see BtrSimTaskVertex::writeGuardp()'s own
    // comment for why the condition is stored uncloned, matching origs()'s convention.
    BtrSimTaskVertex* makeGuardedWriteVertex(AstNode* condp, AstNode* stmtp) {
        const auto it = m_vertexOf.find(stmtp);
        if (it != m_vertexOf.end()) return it->second;

        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, stmtp};
        stampEpoch(vtxp);
        m_vertexOf.emplace(stmtp, vtxp);
        vtxp->instrCost(btrsimEstimateVertexCost(vtxp->origs(), condp));
        vtxp->writeGuardp(condp);
        UINFO(7, "new guarded-write vertex " << stmtp->fileline()->ascii() << " (guard "
                  << condp->typeName() << ")");

        bool sawIo = false;
        bool sawMain = false;
        const auto scan = [&](AstNode* nodep) {
            nodep->foreach([&](const AstNode* subp) {
                if (isIoNode(subp)) sawIo = true;
                if (needsMainTileNode(subp)) sawMain = true;
                if (dtypeNeedsMainTile(subp->dtypep())) sawMain = true;
            });
            nodep->foreach([&](const AstNodeCCall* callp) {
                if (isDpiCall(callp)) sawIo = true;
            });
        };
        scan(stmtp);
        scan(condp);
        vtxp->isIoTask(sawIo);
        vtxp->needsMainTile(sawMain);

        std::unordered_set<VarKey, VarKeyHash> seenReadKeys;
        resolveStmtDependencies(stmtp, vtxp, seenReadKeys);
        resolveStmtDependencies(condp, vtxp, seenReadKeys);
        return vtxp;
    }

    // Builds and wires the vertex for a findGuardedDynArrayWordWriteRunAt() match -
    // see that function's own comment for the shape. Mirrors makeGuardedWriteVertex() just
    // above (one shared guard, kept as a separate subtree so the write stays
    // conditional all the way to Phase 6 codegen) combined with
    // makeCoalescedWriteVertex()'s own "several original statements, one shared
    // vertex" handling (needed here since - unlike makeGuardedWriteVertex()'s own
    // single-statement scope - V3Expand's word-split produces N statements for one
    // logical write, all needing the exact same guard).
    BtrSimTaskVertex* makeGuardedWordWriteVertex(AstNode* condp, const std::vector<AstNode*>& stmts) {
        const auto it = m_vertexOf.find(stmts.front());
        if (it != m_vertexOf.end()) return it->second;

        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, stmts};
        stampEpoch(vtxp);
        for (AstNode* const stmtp : stmts) m_vertexOf.emplace(stmtp, vtxp);
        vtxp->instrCost(btrsimEstimateVertexCost(stmts, condp));
        vtxp->writeGuardp(condp);
        UINFO(7, "new guarded word-write-run vertex " << stmts.front()->fileline()->ascii() << " ("
                  << stmts.size() << " statements, guard " << condp->typeName() << ")");

        bool sawIo = false;
        bool sawMain = false;
        const auto scan = [&](AstNode* nodep) {
            nodep->foreach([&](const AstNode* subp) {
                if (isIoNode(subp)) sawIo = true;
                if (needsMainTileNode(subp)) sawMain = true;
                if (dtypeNeedsMainTile(subp->dtypep())) sawMain = true;
            });
            nodep->foreach([&](const AstNodeCCall* callp) {
                if (isDpiCall(callp)) sawIo = true;
            });
        };
        scan(condp);
        for (AstNode* const stmtp : stmts) scan(stmtp);
        vtxp->isIoTask(sawIo);
        vtxp->needsMainTile(sawMain);

        std::unordered_set<VarKey, VarKeyHash> seenReadKeys;
        resolveStmtDependencies(condp, vtxp, seenReadKeys);
        for (AstNode* const stmtp : stmts) resolveStmtDependencies(stmtp, vtxp, seenReadKeys);
        return vtxp;
    }

    // Builds and wires the vertex for a matchResetThenOverride() match - see that
    // function's own comment for the full shape/rationale. Unlike
    // makeGuardedWriteVertex() above (which keeps the guard and the guarded
    // statement as two separate subtrees, since the guarded write must stay
    // conditional all the way to Phase 6 codegen), this synthesizes one brand-new,
    // fully unconditional, self-contained statement - 'varp = cond ? overrideVal :
    // resetVal;' - and hands it to the completely ordinary, unmodified
    // makeLeafVertex() path, exactly as if a human had written that ternary
    // directly. This needs no new cost/isIoTask/needsMainTile/dependency-resolution
    // logic at all: makeLeafVertex()'s own generic stmtp->foreach() walk already
    // covers the cloned condition/values as part of the one unified synthp subtree.
    //
    // Deliberately does not mutate resetStmtp or ifp itself (leaving both physically
    // in place in the original tree, exactly like every other Phase 1 detector in
    // this file - see makeCoalescedWriteVertex()/makeCoalescedVertex()'s own
    // "read-only walk, never rewrite the source AST" convention): resetStmtp is
    // simply never visited again (the caller's own loop cursor skips straight to
    // ifp), which is sufficient since nothing else in this pass re-reads a
    // statement's tree position. Only overrideStmtp is unlinked and deleted, since
    // its own then-branch position *would* otherwise be visited again later (when
    // the caller's loop reaches ifp and recurses into its remaining then-branch
    // statements via the ordinary, unconditional path) - leaving it in place would
    // double-model the override, once correctly here and once incorrectly there.
    void synthesizeConditionalOverride(AstNode* resetStmtp, AstIf* ifp,
                                        AstNodeAssign* overrideStmtp) {
        AstNodeAssign* const resetAssignp = VN_AS(resetStmtp, NodeAssign);
        AstVarRef* const resetRefp = VN_AS(resetAssignp->lhsp(), VarRef);
        // Both the reset's and the override's own RHS are now general
        // (matchResetThenOverride()'s own comments for each) - AstNodeExpr*, not
        // AstConst* - covering the original const-const shape and an arbitrary
        // expression on either side alike.
        AstNodeExpr* const resetValp = resetAssignp->rhsp();
        AstNodeExpr* const overrideValp = overrideStmtp->rhsp();
        FileLine* const fl = resetStmtp->fileline();
        UINFO(7, "reset-then-conditional-override: " << resetRefp->varp()->prettyName()
                  << " at " << fl->ascii());

        // cloneTree() is covariant (ASTGEN_MEMBERS_Ast* generates a per-class override
        // returning the receiver's own type), so these are already AstNodeExpr*
        // directly - no VN_AS needed (AstConst* implicitly upcasts to the
        // AstNodeExpr* AstCond's constructor expects, and overrideValClonep is
        // already AstNodeExpr* for the general case).
        AstNodeExpr* const condClonep = ifp->condp()->cloneTree(false);
        AstNodeExpr* const overrideValClonep = overrideValp->cloneTree(false);
        AstNodeExpr* const resetValClonep = resetValp->cloneTree(false);
        AstCond* const condp = new AstCond{fl, condClonep, overrideValClonep, resetValClonep};
        AstAssign* const synthp = new AstAssign{
                fl, new AstVarRef{fl, resetRefp->varp(), VAccess::WRITE}, condp};

        m_deadWriteStmts.erase(overrideStmtp);
        VL_DO_DANGLING(overrideStmtp->unlinkFrBack()->deleteTree(), overrideStmtp);

        makeLeafVertex(synthp);
    }

    // Builds and wires the vertex for one findBothBranchesOverrides() match -
    // mirrors synthesizeConditionalOverride() just above exactly (one brand-new,
    // fully unconditional, self-contained ternary statement, handed to the
    // completely ordinary makeLeafVertex() path), just sourcing both values
    // directly from a real if/else's own two branches instead of a reset-then-
    // override pair, and unlinking *both* original statements (neither is a
    // "reset left in place" side here - both branches' own statements are fully
    // subsumed by the synthesized ternary).
    void synthesizeBothBranchesOverride(AstIf* ifp, AstNodeAssign* thenStmtp,
                                         AstNodeAssign* elseStmtp) {
        AstVarRef* const thenRefp = VN_AS(thenStmtp->lhsp(), VarRef);
        AstVar* const varp = thenRefp->varp();
        FileLine* const fl = thenStmtp->fileline();
        UINFO(7, "both-branches-override: " << varp->prettyName() << " at " << fl->ascii());

        AstNodeExpr* const condClonep = ifp->condp()->cloneTree(false);
        AstNodeExpr* const thenValClonep = thenStmtp->rhsp()->cloneTree(false);
        AstNodeExpr* const elseValClonep = elseStmtp->rhsp()->cloneTree(false);
        AstCond* const condp = new AstCond{fl, condClonep, thenValClonep, elseValClonep};
        AstAssign* const synthp = new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE}, condp};

        m_deadWriteStmts.erase(thenStmtp);
        m_deadWriteStmts.erase(elseStmtp);
        VL_DO_DANGLING(thenStmtp->unlinkFrBack()->deleteTree(), thenStmtp);
        VL_DO_DANGLING(elseStmtp->unlinkFrBack()->deleteTree(), elseStmtp);

        makeLeafVertex(synthp);
    }

    // Generalizes findBothBranchesOverrides() above from a single, flat if/else pair to
    // an arbitrary-depth if-elseif-elseif-...-else *decision tree* - exactly what a wide
    // case-statement lowers to (V3Case's own lowering, confirmed via --dumpi-tree on
    // tests/cache/cache.v's own write-allocate concatenation-building statements, not
    // guessed). findBothBranchesOverrides() only ever looks at ifp->thensp()/elsesp()
    // directly - it can never see a write sitting one or more 'if' levels deeper, the
    // same class of gap matchResetThenOverride()'s own findFollowingGuardIf() fix
    // addressed for a *sibling*-level reset/override pair, just for a *nested* chain of
    // mutually-exclusive branches instead.
    //
    // Found via a real, confirmed bug on tests/cache/cache.v, not guessed: each arm of
    // 'case (addr_word) 3'd0: data_ram[addr_index] <= {448'b0, data_in}; ...; default:
    // data_ram[addr_index] <= 512'b0; endcase' independently writes a shared, per-word
    // shadow scratch variable (V3Delayed's own '__VdlyVal__data_ram__vN', one per 64-bit
    // btrsim-word - confirmed via --dumpi-tree; NOT the array itself, which Capability 1's
    // own dynamic-array machinery already handles separately for the *outer* wen/hit
    // guard) - each arm's own write is an ordinary bare-VarRef assign, buried under its
    // own nested if, with no sibling relationship to any other arm's write to the same
    // variable at all. Left unhandled, "last writer wins" (Architecture Decision
    // correction #3's own long-documented limitation, now confirmed to generalize past
    // the 2-way case findBothBranchesOverrides() already fixes) permanently discarded
    // every arm but whichever is visited last, silently making the write-allocate path
    // always commit *that one arm's* value regardless of which arm addr_word actually
    // selects - a real correctness bug, not just a dead-vertex/hang symptom (the hang
    // itself traces to a *different*, independent bug - see maybeAddWarEdge()'s own
    // updated comment in V3BtrSimDAllocateArgs.cpp).
    //
    // Scoped deliberately narrowly, matching this whole capability family's own
    // discipline: fires only when every arm reachable by following the chain is
    // "closed" (every 'if' has an else - an open-ended chain has no default value to
    // fall back to), and only for a target word actually confirmed via soleWriterOf()'s
    // own already-proven "exactly once, nothing else touches it" safety check *at every
    // level it's found*. Anything not matching this is left completely untouched (that
    // word simply gets fewer than 3 contributing arms and is skipped), falling through
    // to whatever *already* handles it today - never worse than before this existed.
    //
    // Per-key collection, not a uniform-arm-set walk (confirmed necessary, not a
    // simplification, via direct evidence on tests/cache/cache.v's own data_ram write-
    // allocate case - not guessed): V3Const/V3Life's own optimizer can hoist a
    // native word's value *out* of the if-elseif chain the moment it becomes identical
    // across every remaining (deeper) arm, leaving it as a plain sibling statement
    // alongside the *continuing* nested if, rather than duplicating it into every one
    // of those arms. Confirmed via a temporary, since-removed trace: at one nesting
    // level the branch's own content was literally [[nested AstIf, continuing the
    // chain], [AstAssign, an unconditional write to one specific native word of the
    // *same* target variable, at a *different* word index than anything in the nested
    // arms]] - an original design here required a branch's content to be *either* one
    // bare nested if *or* a flat leaf of assigns, never a mix, so this shape was
    // rejected outright (bailing the whole walk, losing every arm) rather than
    // recognizing the hoisted write as a completely ordinary contribution for its own
    // word - correctly unconditional from this point in the chain onward, since it
    // doesn't depend on which of the remaining nested arms ends up selected. Each
    // word/key therefore gets its *own* independent list of contributing arms,
    // discovered while walking the *same* chain once - a key hoisted out early simply
    // has fewer, earlier-terminating contributions than a key present at every level
    // all the way to the true default; this is not an error, just that key's own
    // real structure.
    struct MultiArmLevelWrite {
        WordKey key;
        AstNodeExpr* pathCondp;  // combined path condition to reach this contribution
        AstNodeAssign* stmtp;
    };

    // A dynamic-array write's own LHS is always an AstArraySel, never a bare VarRef or a
    // WordSel-of-VarRef - the shape check below (mirroring findBothBranchesOverrides()/
    // soleWriterOf()'s own convention) naturally excludes it with no separate
    // m_dynamicArrayVars check needed. Resolves stmtp's own LHS (if it's a NodeAssign) to
    // a WordKey (see WordKey's own file-scope comment for why this is needed alongside
    // VarKey) - a bare VarRef gives
    // rawWordIdx=-1; 'WordSel(VarRef, Const)' gives the constant's own raw value. Returns
    // false (key left unset) for anything else (a dynamic-array ArraySel/Sel-wrapped LHS,
    // a non-constant index, or not an assign at all) - the natural exclusion this whole
    // capability family already relies on for dynamic-array writes (Capability 1 owns
    // that shape), generalized to also exclude a runtime-indexed WordSel (never produced
    // by V3Expand's own always-constant-index splitting, but defensively excluded anyway).
    bool resolveLhsWordKey(AstNode* stmtp, WordKey& key) {
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        if (!assignp) return false;
        if (AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef)) {
            key = {refp->varp(), -1};
            return true;
        }
        if (AstWordSel* const selp = VN_CAST(assignp->lhsp(), WordSel)) {
            AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef);
            AstConst* const idxp = VN_CAST(selp->bitp(), Const);
            if (refp && idxp) {
                key = {refp->varp(), idxp->toSInt()};
                return true;
            }
        }
        return false;
    }
    // Exactly soleWriterOf()'s own "exactly once, nothing else in this list touches it"
    // safety discipline, generalized to one resolved WordKey instead of a whole variable -
    // "touches" means any occurrence (read or write, at any nesting depth stmtp->foreach()
    // reaches) resolving to this *same* key, not merely any reference to key.varp (a
    // different word of the same wide variable is a completely independent target).
    AstNodeAssign* soleWriterOfKey(AstNode* headp, const WordKey& key) {
        AstNodeAssign* foundp = nullptr;
        for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
            // A nested AstIf sibling (collectMultiArmBranch()'s own "at most one"
            // chain continuation) is deliberately excluded here, not walked into for the
            // touchesElsewhere check below - its own deeper contribution to 'key' (if
            // any) is a *separate, equally valid* arm of the same multi-way mux,
            // collected independently by collectMultiArmDecision()'s own recursion
            // into it, not a conflicting "something else touches this key" overlap.
            // Found via a real, confirmed bug on tests/cache/cache.v (data_ram's write-
            // allocate value): without this exclusion, a shallower level's own
            // otherwise-sole write to 'key' (e.g. one case arm's own "clear the words
            // a *different* arm's payload doesn't cover" boilerplate) was discarded
            // outright the moment a nested if's own deeper, legitimate arm for the
            // exact same key was found inside it - even though findMultiArmOverrides()
            // is specifically designed to combine writes to the same key found at
            // multiple levels, not treat a deeper one as disqualifying a shallower
            // one. The discarded statement was never consumed (deleted) by anything -
            // it survived in the tree as a stray, unconditional, always-wrong leaf
            // vertex that could still win the ordinary "last writer registered wins"
            // race in m_lastWriter against the correctly-synthesized multi-arm result.
            if (VN_IS(stmtp, If)) continue;
            WordKey lhsKey{nullptr, 0};
            const bool isLhsMatch = resolveLhsWordKey(stmtp, lhsKey) && lhsKey == key;
            AstNode* const lhsp = VN_CAST(stmtp, NodeAssign) ? VN_AS(stmtp, NodeAssign)->lhsp() : nullptr;
            bool touchesElsewhere = false;
            stmtp->foreach([&](const AstVarRef* refp) {
                if (refp->varp() != key.varp) return;
                if (lhsp && refp->backp() && lhsp->exists([&](const AstVarRef* lp) { return lp == refp; })) {
                    return;  // this occurrence *is* the LHS itself - handled via isLhsMatch above
                }
                touchesElsewhere = true;
            });
            if (isLhsMatch) {
                if (foundp || touchesElsewhere) return nullptr;
                foundp = VN_AS(stmtp, NodeAssign);
                continue;
            }
            if (touchesElsewhere) return nullptr;
        }
        return foundp;
    }

    // Collects every directly-resolvable WordKey write found in 'contentp's own sibling
    // list (regardless of whether that list *also* contains exactly one nested AstIf
    // continuing the chain - see MultiArmLevelWrite's own comment for why that's a real,
    // necessary shape rather than a simplification), appending one MultiArmLevelWrite
    // per resolved key to 'out' (each still individually gated by soleWriterOfKey()'s
    // own safety check against *this* sibling list, exactly as before). If a nested
    // AstIf is present, recurses into it via collectMultiArmDecision() for the deeper
    // arms. More than one nested AstIf among the siblings is a genuine shape mismatch
    // (this family of if-elseif-else lowering never produces that) - bails out.
    bool collectMultiArmBranch(AstNode* contentp, AstNodeExpr* pathCondp,
                                std::vector<MultiArmLevelWrite>& out) {
        AstIf* nestedIfp = nullptr;
        std::unordered_set<WordKey, WordKeyHash> candidates;
        for (AstNode* stmtp = contentp; stmtp; stmtp = stmtp->nextp()) {
            if (AstIf* const ifp2 = VN_CAST(stmtp, If)) {
                if (nestedIfp) return false;  // more than one nested if - not this shape
                nestedIfp = ifp2;
                continue;
            }
            WordKey key{nullptr, 0};
            if (resolveLhsWordKey(stmtp, key)) candidates.insert(key);
        }
        for (const WordKey& key : candidates) {
            AstNodeAssign* const solep = soleWriterOfKey(contentp, key);
            if (!solep) continue;
            out.push_back({key, pathCondp, solep});
        }
        if (nestedIfp) return collectMultiArmDecision(nestedIfp, pathCondp, out);
        return true;
    }

    // pathCondp is the already-combined condition to reach 'ifp' itself (nullptr at the
    // very top, when findMultiArmOverrides() first calls this) - combinedGuard() below
    // folds ifp->condp() into it for each of the two branches, exactly like
    // peelGuardedDynArrayWrites()'s own then/elseGuardp computation does, so a deeply
    // nested arm's own path condition is the full AND of every level's own condition on
    // the way down, not just its own immediate parent's.
    bool collectMultiArmDecision(AstIf* ifp, AstNodeExpr* pathCondp,
                                  std::vector<MultiArmLevelWrite>& out) {
        if (!ifp->elsesp()) return false;  // an open chain has no default - not closed
        AstNodeExpr* const thenPathp = combinedGuard(pathCondp, ifp->condp(), false);
        AstNodeExpr* const elsePathp = combinedGuard(pathCondp, ifp->condp(), true);
        return collectMultiArmBranch(ifp->thensp(), thenPathp, out)
               && collectMultiArmBranch(ifp->elsesp(), elsePathp, out);
    }

    std::vector<MultiArmOverride> findMultiArmOverrides(AstIf* ifp) {
        std::vector<MultiArmLevelWrite> levels;
        if (!collectMultiArmDecision(ifp, nullptr, levels)) return {};
        // Group by key, preserving discovery order (= priority order: outermost/
        // earliest-found arm first) - synthesizeMultiArmOverride() builds its right-
        // nested ternary chain starting from arms.back(), matching normal if-elseif-
        // else priority, so the order here must stay exactly as discovered.
        std::vector<WordKey> keyOrder;
        std::unordered_map<WordKey, std::vector<MultiArmWrite>, WordKeyHash> armsByVar;
        for (const MultiArmLevelWrite& lw : levels) {
            if (armsByVar.find(lw.key) == armsByVar.end()) keyOrder.push_back(lw.key);
            armsByVar[lw.key].push_back({lw.pathCondp, lw.stmtp});
        }
        std::vector<MultiArmOverride> out;
        for (const WordKey& key : keyOrder) {
            std::vector<MultiArmWrite>& arms = armsByVar[key];
            // A single contributing level needs no override at all (nothing else in
            // this chain touches the key - already correctly handled as an ordinary,
            // unconditional single write). Two or more is real: unlike
            // findBothBranchesOverrides() above (whole-AstVar*, non-recursive - it
            // only ever looks at one flat ifp->thensp()/elsesp() pair, confirmed via
            // direct code reading), this walk's own per-key result can legitimately
            // land on exactly 2 contributing levels *within* an otherwise-deeper
            // chain (e.g. one word hoisted out early, leaving only the arm that
            // first set it and the point it was hoisted at) - a shape
            // findBothBranchesOverrides() structurally cannot reach at all, not a
            // duplicate of what it already covers.
            if (arms.size() < 2) continue;
            out.push_back({key, std::move(arms)});
        }
        return out;
    }

    // Builds (but does not wire into any vertex) the synthesized ternary-chain
    // statement for one findMultiArmOverrides() match - the same "one brand-new,
    // fully unconditional, self-contained expression" shape
    // synthesizeBothBranchesOverride() above uses, generalized from a single AstCond
    // (2-way) to a right-nested chain of them (N-way), built bottom-up starting from
    // the last (default) arm's own value - matching normal if-elseif-else priority
    // order, where an earlier arm's condition takes precedence over every later one.
    // The synthesized LHS mirrors whichever shape resolveLhsWordKey() matched - a bare
    // AstVarRef for key.rawWordIdx==-1, or a fresh 'WordSel(VarRef(key.varp),
    // key.rawWordIdx)' otherwise - so this composes uniformly for both an ordinary
    // scalar (v0-v7-style, though those are already correctly single-write per
    // Capability 5) and a wide scalar V3Expand split into native words (v8-style, this
    // detector's own actual motivating case - see WordKey's own comment).
    //
    // The value this arm contributes, as a fresh, standalone expression safe to splice
    // exactly once - either arm.valuep directly (already fresh, built by
    // resolveKeyThroughClosedMux()) or a clone of arm.stmtp's own RHS (the ordinary
    // case, unchanged from before valuep existed).
    AstNodeExpr* armValueExpr(const MultiArmWrite& arm) {
        return arm.valuep ? arm.valuep : arm.stmtp->rhsp()->cloneTree(false);
    }
    // Deletes every real statement this arm depends on - just stmtp in the ordinary
    // case, or stmtp plus every extraConsumedStmtps entry when this arm's value was
    // resolved through a nested closed mux (resolveKeyThroughClosedMux()'s own comment).
    void deleteArmStmts(const MultiArmWrite& arm) {
        for (AstNode* const extrap : arm.extraConsumedStmtps) {
            m_deadWriteStmts.erase(extrap);
            VL_DO_DANGLING(extrap->unlinkFrBack()->deleteTree(), extrap);
        }
        AstNodeAssign* stmtp = arm.stmtp;
        m_deadWriteStmts.erase(stmtp);
        VL_DO_DANGLING(stmtp->unlinkFrBack()->deleteTree(), stmtp);
    }

    // Factored out of synthesizeMultiArmOverride() (below) so
    // synthesizeMultiArmOverridePair() can build TWO such statements before deciding
    // whether they share one vertex or two - see that function's own comment for why.
    AstAssign* buildMultiArmOverrideStmt(const MultiArmOverride& override) {
        const MultiArmWrite& lastArm = override.arms.back();
        FileLine* const fl = lastArm.stmtp->fileline();
        UINFO(7, "multi-arm-override: " << override.key.varp->prettyName() << " word"
                  << override.key.rawWordIdx << " (" << override.arms.size() << " arms) at "
                  << fl->ascii());
        AstNodeExpr* valuep = armValueExpr(lastArm);
        for (int i = static_cast<int>(override.arms.size()) - 2; i >= 0; --i) {
            const MultiArmWrite& arm = override.arms[i];
            AstNodeExpr* const condClonep = arm.pathCondp->cloneTree(false);
            AstNodeExpr* const valClonep = armValueExpr(arm);
            valuep = new AstCond{fl, condClonep, valClonep, valuep};
        }
        AstNodeExpr* const lhsp = override.key.rawWordIdx < 0
            ? static_cast<AstNodeExpr*>(new AstVarRef{fl, override.key.varp, VAccess::WRITE})
            : static_cast<AstNodeExpr*>(new AstWordSel{
                  fl, new AstVarRef{fl, override.key.varp, VAccess::WRITE},
                  new AstConst{fl, AstConst::WidthedValue{}, 32,
                               static_cast<uint32_t>(override.key.rawWordIdx)}});
        AstAssign* const synthp = new AstAssign{fl, lhsp, valuep};
        for (const MultiArmWrite& arm : override.arms) deleteArmStmts(arm);
        return synthp;
    }

    // Builds and wires the vertex for one findMultiArmOverrides() match whose native
    // word has no sibling needing the same treatment (a whole-variable match,
    // key.rawWordIdx==-1, or - a documented, not-yet-exercised boundary - a native
    // word whose btrsim-word sibling is not itself part of any override) - the
    // completely ordinary makeLeafVertex() path, same as before this comment's own
    // pairing logic (synthesizeMultiArmOverridePair(), just below) was added.
    void synthesizeMultiArmOverride(const MultiArmOverride& override) {
        makeLeafVertex(buildMultiArmOverrideStmt(override));
    }

    // Builds and wires ONE shared vertex for TWO findMultiArmOverrides() matches that
    // are the two native-word halves of the same 64-bit btrsim-word (loOverride's
    // rawWordIdx is the even one, hiOverride's the odd one) - found via a real,
    // confirmed corruption bug on tests/cache/cache.v (data_ram's write-allocate value),
    // not guessed: resolveWordOffsets()'s own AstWordSel case (see its comment)
    // deliberately resolves ANY native-word access to its CONTAINING btrsim-word
    // (index/2, width 64) - correct and required for VarKey/m_lastWriter's own
    // btrsim-word-granular tracking to work at all (matching memOffset()/argSlot()'s
    // convention throughout this file), but it means two INDEPENDENT vertices for the
    // two halves of one btrsim-word can never both be found again correctly: a later
    // reader resolving either half's own read still only ever gets ONE producer for
    // the WHOLE btrsim-word (whichever half's vertex happened to be registered last
    // wins the shared VarKey slot), silently pairing one half's real value with the
    // OTHER half's - a genuine, silent data-corruption bug, confirmed via targeted
    // tracing (added, used, then removed) showing btrsim_task87 (tests/cache/cache.v's
    // write-allocate commit) sourcing half its 16 native words from the wrong sibling
    // vertex's own output. Synthesizing both halves as two statements sharing ONE
    // vertex - mirroring makeGuardedWordWriteVertex()'s own "several original
    // statements, one shared vertex" convention - makes "one producer per btrsim-word"
    // true by construction instead of accidentally violated, without needing to touch
    // resolveWordOffsets()'s own (independently correct) btrsim-word rounding at all.
    void synthesizeMultiArmOverridePair(const MultiArmOverride& loOverride,
                                         const MultiArmOverride& hiOverride) {
        AstAssign* const stmt0p = buildMultiArmOverrideStmt(loOverride);
        AstAssign* const stmt1p = buildMultiArmOverrideStmt(hiOverride);
        makeSynthesizedPairVertex(stmt0p, stmt1p);
    }

    // Builds one shared vertex for two brand-new, freshly synthesized statements that
    // were never linked into the AST at all - unlike makeCoalescedWriteVertex()/
    // makeGuardedWordWriteVertex() (which each return 'the next statement to resume
    // visitStmtList()'s own walk from', read off the run's own last real statement's
    // nextp()), there is no such statement here to read a nextp() off, so this simply
    // returns the vertex. Otherwise mirrors makeGuardedWordWriteVertex()'s body
    // exactly, minus the guard - both of synthesizeMultiArmOverridePair()'s statements
    // are always unconditional (any guarding happens later, at the real commit into
    // the target array/variable, which is built as a separate vertex).
    BtrSimTaskVertex* makeSynthesizedPairVertex(AstNode* stmt0p, AstNode* stmt1p) {
        BtrSimTaskVertex* const vtxp
            = new BtrSimTaskVertex{&m_graph, std::vector<AstNode*>{stmt0p, stmt1p}};
        stampEpoch(vtxp);
        m_vertexOf.emplace(stmt0p, vtxp);
        m_vertexOf.emplace(stmt1p, vtxp);
        vtxp->instrCost(btrsimEstimateVertexCost(vtxp->origs()));

        bool sawIo = false;
        bool sawMain = false;
        const auto scan = [&](AstNode* nodep) {
            nodep->foreach([&](const AstNode* subp) {
                if (isIoNode(subp)) sawIo = true;
                if (needsMainTileNode(subp)) sawMain = true;
                if (dtypeNeedsMainTile(subp->dtypep())) sawMain = true;
            });
            nodep->foreach([&](const AstNodeCCall* callp) {
                if (isDpiCall(callp)) sawIo = true;
            });
        };
        scan(stmt0p);
        scan(stmt1p);
        vtxp->isIoTask(sawIo);
        vtxp->needsMainTile(sawMain);

        std::unordered_set<VarKey, VarKeyHash> seenReadKeys;
        resolveStmtDependencies(stmt0p, vtxp, seenReadKeys);
        resolveStmtDependencies(stmt1p, vtxp, seenReadKeys);
        return vtxp;
    }

    // The *complementary* discovery path for the exact same "reset-then-
    // conditional-override" shape synthesizeConditionalOverride() already
    // handles for a sibling-level override - found via a real, confirmed bug on
    // tests/cache/cache.v, not guessed: findFollowingGuardIf() only ever scans a
    // reset statement's own *siblings*, so it can never find an override sitting
    // several 'if' levels below the reset in unrelated, later control flow
    // ('__VdlySet__vN = 1;' three levels under 'if (wen) begin if (hit/miss)
    // begin ... end end', while its own reset - '__VdlySet__vN = 0;' - is a
    // plain top-level statement outside any if at all). Without this, the
    // override's own vertex (reached via ordinary visitStmt() recursion,
    // outerGuardp non-null but never consulted by makeLeafVertex() itself)
    // gets no guard whatsoever - and since the reset is *also* unguarded,
    // "last writer wins" resolves every reader of the flag to the override's
    // constant unconditionally, regardless of outerGuardp - the shadow flag
    // ends up always 1, silently defeating wen/hit gating for the entire
    // write-allocate path this capability exists to protect, not merely
    // failing to compile.
    //
    // Called from visitStmt()'s own fallthrough, right before makeLeafVertex(),
    // only when outerGuardp is non-null (with no outer guard, there is nothing
    // to combine with - the existing sibling-level mechanism above already
    // covers that case correctly on its own). Deliberately structural, not
    // name-based (no '__Vdly*' check) - matching matchResetThenOverride()'s own
    // established convention just above - checking only that this is a plain,
    // non-clocked scalar CONST-valued write whose own variable already has a
    // recorded prior write (m_lastWriter) that is itself the same const-valued
    // shape, exactly mirroring the sibling-level detector's own two-statement
    // match, just discovered from the override's side instead of the reset's.
    // Returns false (no-op) for every shape this doesn't recognize, including
    // every existing design's own ordinary statements - none of which have a
    // prior recorded write with this exact shape - so this is a true no-op
    // wherever the pattern doesn't apply.
    bool trySynthesizeNestedOverride(AstNode* stmtp, AstNodeExpr* outerGuardp) {
        AstNodeAssign* const overrideStmtp = VN_CAST(stmtp, NodeAssign);
        if (!overrideStmtp) return false;
        AstVarRef* const overrideRefp = VN_CAST(overrideStmtp->lhsp(), VarRef);
        AstConst* const overrideValp = VN_CAST(overrideStmtp->rhsp(), Const);
        if (!overrideRefp || !overrideValp) return false;
        AstVar* const varp = overrideRefp->varp();
        // No btrsimClockedState() exclusion - see matchResetThenOverride()'s own
        // comment for why (the same reasoning applies unchanged: this function's own
        // synthesized ternary, handed to the completely ordinary makeLeafVertex(),
        // needs nothing special for a register target). Confirmed real, not
        // guessed, on picorv32.v: mem_do_rdata/mem_do_wdata each reset
        // unconditionally under 'if (!resetn || mem_done) begin ... mem_do_rdata<=0;
        // ... end' then get overridden by an independent, later sibling
        // 'if (set_mem_do_rdata) mem_do_rdata<=1;' that sits *outside* the reset's
        // own begin/end block - matchResetThenOverride()'s own findFollowingGuardIf()
        // lookahead (which only ever scans a reset statement's own *siblings*, i.e.
        // within the same begin/end block) can never reach it; this function is the
        // one that's actually reached, via ordinary recursion into the override's own
        // if, with outerGuardp correctly carrying the override's own condition by
        // then - matchGuardedRegHoldWrite() was incorrectly matching the override
        // statement on its own (synthesizing a self-referencing hold ternary that
        // competes with, and via ordinary "last write wins" silently discards, the
        // reset's own contribution) before this exclusion was removed.
        //
        // Which map to look in depends on varp itself, not on this function's own
        // exclusion (or lack of one): resolveStmtDependencies()'s write-handling files
        // every btrsimClockedState() write into m_regCommitOf, never m_lastWriter - a
        // real, confirmed bug (found by tracing why this never found mem_do_rdata's
        // own reset even though it plainly ran first): a V3Delayed ShadowVar temporary
        // (e.g. mem_do_rinst's own reset/override, both targeting a not-btrsimClockedState()
        // shadow var - see the earlier comment on this function) still resolves via
        // m_lastWriter correctly, but a real committing register variable (mem_do_rdata/
        // mem_do_wdata, targeting the real var directly on both sides) never does.
        BtrSimTaskVertex* const priorp = varp->btrsimClockedState()
                                            ? findWriter(m_regCommitOf, varp, -1)
                                            : findWriter(m_lastWriter, varp, -1);
        if (!priorp || priorp->isSynthetic() || priorp->origs().size() != 1) return false;
        AstNodeAssign* const resetAssignp = VN_CAST(priorp->origs().front(), NodeAssign);
        if (!resetAssignp) return false;
        AstVarRef* const resetRefp = VN_CAST(resetAssignp->lhsp(), VarRef);
        AstConst* const resetValp = VN_CAST(resetAssignp->rhsp(), Const);
        if (!resetRefp || resetRefp->varp() != varp || !resetValp) return false;

        FileLine* const fl = overrideStmtp->fileline();
        UINFO(7, "nested reset-then-conditional-override: " << varp->prettyName() << " at "
                  << fl->ascii());
        AstNodeExpr* const overrideValClonep = overrideValp->cloneTree(false);
        AstNodeExpr* const resetValClonep = resetValp->cloneTree(false);
        AstCond* const condp
            = new AstCond{fl, outerGuardp->cloneTree(false), overrideValClonep, resetValClonep};
        AstAssign* const synthp = new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE}, condp};

        // Deliberately does NOT unlink/delete overrideStmtp (unlike
        // synthesizeConditionalOverride()'s own cleanup of its own overrideStmtp
        // just above) - overrideStmtp here *is* stmtp, the caller's own current
        // iteration variable (visitStmtList()'s loop reads stmtp->nextp() right
        // after this call returns, and peelGuardedDynArrayWrites()'s leftover
        // loop already captured savedNextp before calling visitStmt() at all) -
        // unlinking it out from under either caller would corrupt that
        // iteration. Left in place, unvisited and never turned into a vertex of
        // its own (no m_vertexOf entry is ever created for it), exactly like
        // synthesizeConditionalOverride()'s own resetStmtp is deliberately left
        // in place for the identical reason on the reset side.
        makeLeafVertex(synthp);
        return true;
    }

    // --- "Reset-then-multi-arm-override" detection -------------------------------
    //
    // Generalizes matchResetThenOverride() above from a single no-else override to a
    // chained if-elseif sequence (OPEN - no final else), using resetStmtp's own value
    // as the chain's terminal default, exactly the shape V3Case lowers a (* full_case
    // *)-annotated 'case(1'b1) cond1: X=val1; ...; condN: X=valN; endcase' into when
    // the RTL itself already provides an explicit default value for X immediately
    // before the case (full_case suppresses V3Case's own synthesized default arm, so
    // there is no final else at the AST level at all). Confirmed via direct generated-
    // code inspection on picorv32.v (not guessed): 'alu_out_0='bx; (* parallel_case,
    // full_case *) case(1'b1) instr_beq: alu_out_0=alu_eq; ...; endcase' and the
    // analogous, larger 7-arm 'alu_out' case immediately after it - both lower to
    // exactly this shape, and both are read (by 'alu_out_q<=alu_out;', an ordinary
    // register commit) *before* the chain in the same nba-phase sequent function,
    // triggering the Phase 1 NBA walk-order deferral - which itself declines today
    // because findMultiArmOverrides() (the only existing detector that can see past a
    // single arm) requires every 'if' in the chain to have an else, so it bails
    // immediately on this open shape, leaving each arm to be visited via ordinary
    // "recurse into both branches, drop the condition" handling - registering
    // m_lastWriter[alu_out] as whichever arm the walk happens to visit *last*,
    // regardless of which condition is actually true. Without this fix, a countPhase-
    // Writes()-only fix (deferring the read without also correctly synthesizing the
    // chain) would silently replace a loud EXTERN with a silently-wrong "last-arm-
    // wins" value on every cycle where a *different* arm's condition is the true one
    // - confirmed by reasoning through the existing "last writer wins" fallback this
    // file's own Architecture Decision correction #3 already documents, not guessed.
    //
    // Provably exact, not an approximation: unlike a bare full_case case with no
    // preceding reset (a different, separately-tracked gap - a genuinely open case
    // with no textually-present default relies on trusting the design's own
    // exhaustiveness, an approximation this detector deliberately does NOT make),
    // resetStmtp already IS the real, textually-present fallback value for this exact
    // key, and findFollowingGuardIf()'s own forward-scan (unchanged) already
    // guarantees nothing between the reset and the chain touches this variable - so
    // collapsing the whole thing into one right-nested ternary chain, with the reset's
    // own value as the innermost/default branch, reproduces the original code's real
    // behavior exactly, for every reachable input.
    //
    // Scoped identically to matchResetThenOverride() above (bare-VarRef reset only,
    // btrsimClockedState() excluded, Safety Check 1 - the chain's own conditions must
    // never read the variable being overridden - re-checked at every level, since
    // AstIf::condp() is not itself a sibling statement soleWriterOfKey()'s own per-
    // level "touches elsewhere" scan would otherwise catch it through) - so, like
    // synthesizeMultiArmOverride()'s own simple (non-paired) dispatch, this never
    // needs synthesizeMultiArmOverridePair()'s wide-value native-word pairing.
    //
    // Returns empty (no match) for any shape this doesn't recognize, including a
    // chain that turns out to be CLOSED for this key after all (findMultiArmOverrides()
    // already handles that shape correctly on its own - the two detectors are mutually
    // exclusive by construction: this one only ever succeeds by reaching a genuinely
    // open final link) - the caller falls through to whatever already handles the
    // unmatched shape, never worse than before this existed.
    struct ResetMultiArmOverride {
        AstVar* varp = nullptr;
        std::vector<MultiArmWrite> arms;  // Empty means "no match"
    };

    // True if 'varp' is one of V3Delayed's own NBA-scheme scratch/shadow temporaries -
    // confirmed via direct reading of V3Delayed.cpp's own header comment (every scheme's
    // exact naming pattern: Scheme::ShadowVar/ShadowVarMasked use "__Vdly__"+origName and
    // "__VdlyMask__"+origName; Scheme::FlagShared/FlagUnique/ValueQueueWhole/
    // ValueQueuePartial use "__VdlySet__"/"__VdlyVal__"/"__VdlyDim0__"/"__VdlyDim1__"+
    // origName, "__VdlyCommitQueue__"+origName). Checked against the exact known prefixes
    // (not a loose "starts with __Vdly" substring test) specifically because V3Timing.cpp
    // separately creates unrelated "__Vdlyfork"-prefixed temporaries for fork/timing
    // bookkeeping that a looser check would misclassify.
    //
    // Exists because btrsimClockedState() alone is not reliable here: it is set on the
    // *original* AstVar at the moment V3Delayed visits the not-yet-lowered AstAssignDly,
    // but the scheme-specific rewriting that follows can retarget the actual write
    // statements' own LHS to one of these fresh temporaries, which never receives the
    // flag - so a write statement's own varp can read btrsimClockedState()==false even
    // though its value is really staging data for a register commit. Any variable
    // matching this check is treated exactly like a btrsimClockedState() one below -
    // conservatively assumed possibly-register-backed, never relaxed.
    bool isDelayedNbaTemp(const AstVar* varp) {
        static const std::vector<std::string> tokens
            = {"__Vdly__",     "__VdlyMask__", "__VdlySet__",         "__VdlyVal__",
               "__VdlyDim0__", "__VdlyDim1__", "__VdlyCommitQueue__", "__VdlyLsb",
               "__Vdly_Mask__", "__Vdly_Set__", "__Vdly_Val__",       "__Vdly_Dim0__",
               "__Vdly_Dim1__", "__Vdly_Lsb"};
        const std::string& name = varp->name();
        // Searched ANYWHERE in the name, not just at position 0. V3InlineCFuncs prepends its
        // own scope mangling, so V3Delayed's staging variable for tests/gatedreg/gatedreg.v's 'mem'
        // arrives here as '__Vinline_0__eval_nba___Vinline_0__nba_sequent__TOP__0___VdlyVal__
        // gatedreg.mem__v0' - the token is in the MIDDLE, and a position-0 compare
        // missed every inlined design. That went unnoticed because the one caller that cares
        // (maybeWrapGuardedHold) declined those variables for an unrelated reason anyway,
        // until its write-count gate was relaxed; then they started acquiring pointless
        // cross-cycle self-holds, which is exactly what this predicate exists to prevent.
        // Safe as a substring test: '__V' is Verilator's own reserved prefix, so no user
        // signal can contain one of these tokens.
        for (const std::string& token : tokens) {
            if (name.find(token) != std::string::npos) return true;
        }
        return false;
    }

    // True if 'headp's own sibling list contains an AstIf whose body (recursively, at any
    // depth) references key.varp - i.e. a nested write that soleWriterOfKey() would skip
    // over ('if (VN_IS(stmtp, If)) continue;', deliberately, for its OTHER caller's own
    // "at most one nested If continuing a multi-arm chain" shape) without ever inspecting
    // it. resolveKeyThroughClosedMux() calls soleWriterOfKey() on a branch's own sibling
    // list and trusts its "sole writer" answer directly - but that answer says nothing
    // about whether a *different*, unaccounted-for nested If in the same list also
    // touches key.varp somewhere in its own body. Used to guard against exactly that:
    // when this returns true, the "sole" answer cannot be trusted and the caller must
    // decline rather than silently drop the hidden reference. Found via a real,
    // instrumented-build-confirmed bug (not guessed): a nested-if-inside-one-arm shape
    // (e.g. 'if(condB){out=5;} '-with-no-else, itself inside an outer arm) had its own
    // real override silently vanish from a synthesized ternary with no trace at all.
    bool hasUnresolvedNestedTouch(AstNode* headp, const WordKey& key) {
        for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
            if (!VN_IS(stmtp, If)) continue;
            bool touches = false;
            stmtp->foreach([&](const AstVarRef* refp) {
                if (refp->varp() == key.varp) touches = true;
            });
            if (touches) return true;
        }
        return false;
    }

    // Resolves 'key's own value from ifp, a CLOSED if/else chain (must have elsesp()) -
    // mirroring collectMultiArmDecision()'s own recursive shape, but specialized to one
    // target key (like collectResetChainArms() below) and returning a synthesized VALUE
    // EXPRESSION rather than collecting/consuming anything - purely a query, safe to
    // call speculatively (used by collectResetChainArms()'s own per-level fallback,
    // which must not mutate anything until the *whole* outer chain is known to
    // succeed - any leaked/unused clone on a later failure is the same already-accepted
    // cost collectMultiArmBranch()'s own combinedGuard() calls already pay today).
    //
    // Exists for exactly one confirmed real shape (picorv32.v's own mem_la_wstrb, root-
    // caused via direct --dump-tree/--debugi-V3BtrSimGraph inspection, not guessed): an
    // open/hold chain's own arm can have its value entangled with a *different*
    // variable's inside one shared nested if/else, once Verilator's own scheduler
    // duplicates a single combinational block's statements across multiple eval-phase
    // functions and only the duplicate where *both* variables are still live needs the
    // merge (confirmed: picorv32.v's own case(mem_wordsize) block is scheduled into
    // BOTH _eval_phase__ico, where only mem_rdata_word survives - so its arm-1 case
    // never needed the merge and stayed a plain ternary - AND _eval_phase__nba, where
    // mem_la_wstrb/mem_la_wdata are also live, so THAT copy's arm-1 case does get
    // merged with mem_rdata_word's, since both share the reg_op1[1] condition).
    // findBothBranchesOverrides()/findMultiArmOverrides() already resolve this exact
    // nested if/else correctly for whichever variable(s) it's asked about, but only
    // once the *outer* open chain's own per-level soleWriterOfKey() scan has already
    // given up on it (that scan deliberately skips any nested If, by design, to keep
    // chain-continuation and value-entanglement distinguishable) - this is the "look
    // inside the one nested If anyway, but only far enough to answer *this* key's own
    // question" fallback that closes the gap, without changing soleWriterOfKey()'s own
    // skip behavior at all (still exactly right for genuine chain continuation).
    //
    // On success, appends every real leaf statement this value depends on to
    // consumedStmtps (in no particular order - the caller only needs the full set, to
    // delete once the outer chain's own success is confirmed) and returns a fresh,
    // standalone expression tree. Returns nullptr for any unrecognized shape (a branch
    // with more than one statement, a branch where 'key' isn't found at all, more than
    // one nested If per level, condp() itself reading key.varp) - the caller falls
    // through to today's existing failure (EXTERN), never worse than before this
    // existed.
    // Computes a self-contained value for 'key' as produced by one branch body of the
    // specific shape '{ key = W1; if (C) key = W2; }' - a local reset immediately followed
    // by an OPEN (no else) conditional override of the same key, in that order. Returns
    // 'C ? W2 : W1', or nullptr for any other shape.
    //
    // resolveKeyThroughClosedMux() alone cannot handle this: it derives a branch's value
    // from soleWriterOfKey(), one statement, and its hasUnresolvedNestedTouch() guard then
    // (correctly, for its own purposes) refuses a body whose nested If also touches the
    // key. But such a body does have one well-defined value, because the body supplies its
    // own fall-through default - unlike the arm case in collectResetChainArms(), which
    // leans on the chain's outer reset for that.
    //
    // Deliberately narrow. The direct write must come BEFORE the nested If (a direct write
    // AFTER it would override unconditionally, making the If's own write dead - a different
    // shape, declined rather than guessed at), there must be exactly one nested If touching
    // the key, and the usual safety checks apply (the If's condition must not read the key,
    // and nothing deeper may touch it ambiguously).
    AstNodeExpr* openNestedValueOfKey(AstNode* headp, const WordKey& key,
                                      std::vector<AstNode*>& consumedStmtps) {
        AstNodeAssign* const directp = soleWriterOfKey(headp, key);
        if (!directp) return nullptr;
        AstIf* nestedp = nullptr;
        int nestedTouching = 0;
        bool nestedAfterDirect = false;
        bool seenDirect = false;
        for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
            if (stmtp == directp) {
                seenDirect = true;
                continue;
            }
            if (!VN_IS(stmtp, If)) continue;
            bool touches = false;
            stmtp->foreach([&](const AstVarRef* refp) {
                if (refp->varp() == key.varp) touches = true;
            });
            if (!touches) continue;
            ++nestedTouching;
            nestedp = VN_AS(stmtp, If);
            nestedAfterDirect = seenDirect;
        }
        if (nestedTouching != 1 || !nestedAfterDirect) return nullptr;
        if (nestedp->elsesp()) return nullptr;  // closed: not this shape
        if (nestedp->condp()->exists(
                    [&](const AstVarRef* refp) { return refp->varp() == key.varp; })) {
            return nullptr;
        }
        AstNodeAssign* const innerp = soleWriterOfKey(nestedp->thensp(), key);
        if (!innerp) return nullptr;
        if (hasUnresolvedNestedTouch(nestedp->thensp(), key)) return nullptr;
        FileLine* const fl = innerp->fileline();
        AstNodeExpr* const condClonep = nestedp->condp()->cloneTree(false);
        AstNodeExpr* const innerValClonep = innerp->rhsp()->cloneTree(false);
        AstNodeExpr* const directValClonep = directp->rhsp()->cloneTree(false);
        consumedStmtps.push_back(innerp);
        consumedStmtps.push_back(directp);
        return new AstCond{fl, condClonep, innerValClonep, directValClonep};
    }

    AstNodeExpr* resolveKeyThroughClosedMux(AstIf* ifp, const WordKey& key,
                                             std::vector<AstNode*>& consumedStmtps) {
        if (!ifp->elsesp()) return nullptr;
        if (ifp->condp()->exists(
                    [&](const AstVarRef* refp) { return refp->varp() == key.varp; })) {
            return nullptr;
        }
        AstNodeAssign* const thenSolep = soleWriterOfKey(ifp->thensp(), key);
        // soleWriterOfKey() itself skips over any AstIf sibling without ever inspecting
        // its body (deliberately, for its OTHER caller's own multi-arm-chain shape) - its
        // "sole writer" answer says nothing about whether some OTHER, unaccounted-for
        // nested If in the same list also touches key.varp somewhere inside. Re-check
        // explicitly rather than trust the "sole" answer blindly.
        const bool thenIsSimple
            = thenSolep && !hasUnresolvedNestedTouch(ifp->thensp(), key);
        // Only if the branch is NOT that simple single-write shape, try the one further
        // shape openNestedValueOfKey() recognizes ('{ key = W1; if (C) key = W2; }'). The
        // simple path above is left byte-identical, so every design that already resolved
        // here keeps resolving exactly as before.
        std::vector<AstNode*> thenExtraConsumed;
        AstNodeExpr* const thenValClonep
            = thenIsSimple ? thenSolep->rhsp()->cloneTree(false)
                           : openNestedValueOfKey(ifp->thensp(), key, thenExtraConsumed);
        if (!thenValClonep) return nullptr;
        FileLine* const fl = thenIsSimple ? thenSolep->fileline() : ifp->fileline();
        AstNodeExpr* const condClonep = ifp->condp()->cloneTree(false);

        AstNodeAssign* const elseSolep = soleWriterOfKey(ifp->elsesp(), key);
        AstNodeExpr* elseValuep = nullptr;
        if (elseSolep) {
            if (hasUnresolvedNestedTouch(ifp->elsesp(), key)) return nullptr;  // same as thensp() above
            elseValuep = elseSolep->rhsp()->cloneTree(false);
            consumedStmtps.push_back(elseSolep);
        } else {
            // No direct match in the else branch either - the only other shape this
            // recognizes is exactly one nested If continuing the *same* decision for
            // 'key' one level deeper (mirroring collectMultiArmBranch()'s own "at most
            // one nested If" discipline).
            AstIf* elseIfp = nullptr;
            for (AstNode* stmtp = ifp->elsesp(); stmtp; stmtp = stmtp->nextp()) {
                if (elseIfp || !VN_IS(stmtp, If)) return nullptr;
                elseIfp = VN_AS(stmtp, If);
            }
            if (!elseIfp) return nullptr;
            elseValuep = resolveKeyThroughClosedMux(elseIfp, key, consumedStmtps);
            if (!elseValuep) return nullptr;
        }
        // Same ordering as before: the then-branch's own consumed statement(s) go last, so
        // the caller's consumed.front() still refers to the else side exactly as it did.
        if (thenIsSimple) {
            consumedStmtps.push_back(thenSolep);
        } else {
            consumedStmtps.insert(consumedStmtps.end(), thenExtraConsumed.begin(),
                                  thenExtraConsumed.end());
        }
        return new AstCond{fl, condClonep, thenValClonep, elseValuep};
    }

    // Walks the elsesp()-chasing spine starting at 'ifp', exactly mirroring
    // collectMultiArmDecision()/collectMultiArmBranch()'s own recursive shape (each
    // level's own condition folded into pathCondp via combinedGuard(), at most one
    // nested If continuing the chain per level, soleWriterOfKey()'s own per-level
    // safety discipline) but specialized to one already-known key rather than
    // discovering every resolvable key in the chain, and permitting the chain to end
    // OPEN. Returns true only on a successful match ending in an open final link
    // (arms filled in program/priority order); false for every other outcome
    // (including a chain that resolves CLOSED for 'key', which this deliberately does
    // NOT handle - see this detector family's own header comment).
    bool collectResetChainArms(AstIf* ifp, AstNodeExpr* pathCondp, const WordKey& key,
                                std::vector<MultiArmWrite>& arms) {
        // Per-level decline trace. Which LEVEL of an if/else-if chain refused, and for which
        // reason, is the question that matters when criterion (d)'s anchor goes missing, and
        // the caller's own message can only say "declined". Answered from a trace rather than
        // by hand for the third time.
        const auto chainDecline = [&](const char* why) {
            UINFO(6, "    reset-chain level " << ifp->fileline()->ascii() << " for "
                      << key.varp->prettyName() << ": " << why);
            return false;
        };
        // Safety check 1 (matchResetThenOverride()'s own), re-checked at every level -
        // see this detector family's header comment for why a per-level check (not
        // just at the top) is required.
        if (ifp->condp()->exists(
                    [&](const AstVarRef* refp) { return refp->varp() == key.varp; })) {
            return chainDecline("condition reads the key itself");
        }
        AstNodeExpr* const thenPathp = combinedGuard(pathCondp, ifp->condp(), false);
        AstNodeAssign* thenSolep = soleWriterOfKey(ifp->thensp(), key);
        if (thenSolep) {
            arms.push_back({thenPathp, thenSolep});
        } else {
            // No direct top-level write of 'key' at this level - check for exactly one
            // nested If that might hold its value via its OWN closed mux, entangled
            // with a *different* variable's (resolveKeyThroughClosedMux()'s own header
            // comment - picorv32.v's own mem_la_wstrb, confirmed real not guessed).
            // soleWriterOfKey()'s own null return above doesn't distinguish "hidden
            // inside the one nested If" from "some *other*, non-If sibling touches key
            // ambiguously" (it skips If siblings entirely, for either reason) - re-scan
            // explicitly so a genuine conflict outside the nested If still declines,
            // rather than being silently misread as this shape.
            AstIf* nestedIfp = nullptr;
            bool otherSiblingTouchesKey = false;
            bool ambiguousNesting = false;
            for (AstNode* stmtp = ifp->thensp(); stmtp; stmtp = stmtp->nextp()) {
                if (AstIf* const innerp = VN_CAST(stmtp, If)) {
                    if (nestedIfp) {
                        nestedIfp = nullptr;  // more than one nested If - not this shape
                        ambiguousNesting = true;
                        break;
                    }
                    nestedIfp = innerp;
                    continue;
                }
                stmtp->foreach([&](const AstVarRef* refp) {
                    if (refp->varp() == key.varp) otherSiblingTouchesKey = true;
                });
            }
            // A genuinely transparent arm (no nested If at all, no give-up-on-ambiguity,
            // no other sibling touching key) contributes nothing and is safe to skip -
            // but ONLY for a provably non-register-backed variable (btrsimClockedState()
            // alone is not reliable here - see isDelayedNbaTemp()'s own comment for why
            // both checks are needed). This is the ONLY new behavior this whole fix
            // introduces: every OTHER case (register-backed, OR a non-register case that
            // isn't this exact narrow shape) falls through to the UNCHANGED, pre-existing
            // resolution below unconditionally - critically, "unchanged" here means
            // literally unchanged, including the resolveKeyThroughClosedMux() call and
            // its own push-or-decline, not just the leading decline check (an earlier,
            // reverted version of this fix truncated the register-backed branch to just
            // that leading check, silently dropping a resolvable-or-decline nested mux
            // instead of resolving or declining it - confirmed via an instrumented build
            // to cause a real, silent miscompilation; see tests/buriedarm/buriedarm.v).
            const bool maybeRegisterBacked
                = key.varp->btrsimClockedState() || isDelayedNbaTemp(key.varp);
            if (!maybeRegisterBacked && !nestedIfp && !otherSiblingTouchesKey
                && !ambiguousNesting) {
                // No arm pushed for this level - fall through to the elsesp() check below.
            } else if (nestedIfp && !otherSiblingTouchesKey && !nestedIfp->elsesp()
                       && !nestedIfp->condp()->exists([&](const AstVarRef* refp) {
                              return refp->varp() == key.varp;
                          })
                       && soleWriterOfKey(nestedIfp->thensp(), key)
                       && !hasUnresolvedNestedTouch(nestedIfp->thensp(), key)) {
                // An OPEN nested If (no else) whose then-branch is key's sole writer.
                // resolveKeyThroughClosedMux() refuses this outright - its very first
                // check requires an elsesp() - because it has to return a self-contained
                // value for the whole arm, and an open If has no value to give when its
                // condition is false. In THIS caller that is not a problem: an arm here is
                // a (pathCondition, value) pair in a priority-ordered list whose final
                // default is the reset itself, so "condition false" simply needs to fall
                // through, which it does for free.
                //
                // Correctness rests on one property of the surrounding chain: every arm
                // collected after this one carries this level's own negated condition
                // (combinedGuard(pathCondp, ifp->condp(), /*negate:*/ true) below), so
                // 'ifp->condp() && !nestedIfp->condp()' cannot reach a sibling arm - it can
                // only reach the reset default, which is exactly the original semantics
                // (nothing wrote key on that path). Confirmed against
                // tests/buriedarm/buriedarm.v and tests/regmux_dropwrite/regmux_dropwrite.v, whose
                // reference simulations both agree with this reading.
                arms.push_back({combinedGuard(thenPathp, nestedIfp->condp(), false),
                                soleWriterOfKey(nestedIfp->thensp(), key)});
            } else {
                if (!nestedIfp || otherSiblingTouchesKey) {
                    return chainDecline(otherSiblingTouchesKey
                                            ? "a non-If sibling in the then-branch also "
                                              "touches the key"
                                            : "no write and no single nested If in the "
                                              "then-branch");
                }
                std::vector<AstNode*> consumed;
                AstNodeExpr* const nestedValuep
                    = resolveKeyThroughClosedMux(nestedIfp, key, consumed);
                if (!nestedValuep && !maybeRegisterBacked) {
                    // An OPEN CHAIN NESTED INSIDE AN OPEN CHAIN is still an open chain with
                    // the same default, so recurse into it rather than demanding a
                    // self-contained value. The branch above already handles a nested If with
                    // NO else; this handles the nested if/else-IF case, which
                    // resolveKeyThroughClosedMux() refuses for the same reason (it cannot
                    // produce a value for the paths that write nothing) and which needs no
                    // value at all here - every arm this level collects carries its own
                    // combined path condition, and anything uncovered falls through to the
                    // reset default exactly as the RTL intends.
                    //
                    // picorv32 with ENABLE_IRQ=1 is the design that needs it (picosoc's
                    // configuration; the ENABLE_IRQ=0 tiers never produced this shape):
                    // 'current_pc = reg_next_pc; if (latched_branch) current_pc = ...;
                    //  else if (!(latched_store && !latched_branch)) { if (irq_state[0])
                    //  current_pc = PROGADDR_IRQ; else if (irq_state[1]) <no current_pc
                    //  write>; }'. Declining it left current_pc anchorless for
                    // computeDeadWrites()'s criterion (d), so the trailing
                    // 'current_pc = 'bx;' cleanup won last-write-wins and the core fetched
                    // from address 0 forever.
                    //
                    // Restricted to a provably non-register-backed key, mirroring the
                    // transparent-arm relaxation just below: for anything register-backed the
                    // pre-existing closed-mux requirement stands unchanged.
                    const size_t armsBefore = arms.size();
                    if (!collectResetChainArms(nestedIfp, thenPathp, key, arms)) {
                        return chainDecline("the nested open chain declined");
                    }
                    UINFO(6, "    reset-chain level " << ifp->fileline()->ascii() << " for "
                              << key.varp->prettyName() << ": recursed into a nested open "
                              << "chain, +" << (arms.size() - armsBefore) << " arm(s)");
                    thenSolep = nullptr;  // handled entirely by the recursion
                }
                if (!nestedValuep && thenSolep == nullptr && !maybeRegisterBacked) {
                    // Nothing more for this level - the recursion above appended whatever the
                    // nested chain contributed (possibly nothing, which is a transparent
                    // level).
                } else if (!nestedValuep) {
                    return chainDecline("the nested If does not resolve the key through a "
                                        "closed mux");
                } else {
                    thenSolep = VN_AS(consumed.front(), NodeAssign);
                    arms.push_back({thenPathp, thenSolep, nestedValuep,
                                     std::vector<AstNode*>(consumed.begin() + 1, consumed.end())});
                }
            }
        }

        if (!ifp->elsesp()) return true;  // Open ending - success, reset supplies default

        // Closed link: must be exactly one nested If continuing the chain (an actual
        // flat closing block here means the chain is CLOSED for this key -
        // findMultiArmOverrides() already owns that shape; decline so the two
        // detectors never compete for the same key).
        AstIf* elseIfp = nullptr;
        for (AstNode* stmtp = ifp->elsesp(); stmtp; stmtp = stmtp->nextp()) {
            if (elseIfp) return chainDecline("more than one statement in the else side");
            if (!VN_IS(stmtp, If)) {
                return chainDecline("else side is a flat block, so the chain is CLOSED for "
                                    "this key (findMultiArmOverrides owns that shape)");
            }
            elseIfp = VN_AS(stmtp, If);
        }
        if (!elseIfp) return chainDecline("empty else side");
        AstNodeExpr* const elsePathp = combinedGuard(pathCondp, ifp->condp(), true);
        return collectResetChainArms(elseIfp, elsePathp, key, arms);
    }

    ResetMultiArmOverride findResetThenMultiArmOverride(AstNode* resetStmtp, AstIf* ifp) {
        AstNodeAssign* const resetAssignp = VN_CAST(resetStmtp, NodeAssign);
        if (!resetAssignp || VN_IS(resetAssignp->rhsp(), CReset)) return {};
        AstVarRef* const resetRefp = VN_CAST(resetAssignp->lhsp(), VarRef);
        if (!resetRefp) return {};
        AstVar* const varp = resetRefp->varp();
        std::vector<MultiArmWrite> arms;
        if (!collectResetChainArms(ifp, nullptr, WordKey{varp, -1}, arms)) return {};
        if (varp->btrsimClockedState() || isDelayedNbaTemp(varp)) {
            // UNCHANGED strict gate for anything possibly register-backed. A single-arm,
            // open-ended match is matchResetThenOverride()'s own shape, already checked
            // (and, for this call to even happen, declined) earlier in visitStmtList()'s
            // dispatch order for a Const-RHS reset - requiring >=2 here keeps the two
            // detectors strictly partitioned by arm count, mirroring
            // findMultiArmOverrides()'s own `arms.size() < 2` triviality check.
            if (arms.size() < 2) return {};
        } else {
            // Relaxed: a single real arm is enough for a provably non-register-backed
            // variable (e.g. picorv32.v's own current_pc, only ever blocking-assigned) -
            // this is the whole point of this relaxation. Still declines a reset whose
            // own RHS is the AstCReset placeholder (V3Delayed's own "reset variable at
            // startup" internal marker, confirmed real via --dump-tree on
            // tests/gatedreg/gatedreg.v's __VdlyVal/__VdlyDim0) - that node explicitly refuses
            // code emission and can never be safely cloned into a synthesized ternary,
            // regardless of arm count.
            if (arms.empty()) return {};
            if (VN_IS(resetAssignp->rhsp(), CReset)) return {};
        }
        return {varp, std::move(arms)};
    }

    // Builds and wires the vertex for one findResetThenMultiArmOverride() match -
    // mirrors buildMultiArmOverrideStmt()+synthesizeMultiArmOverride() above exactly
    // (one brand-new, fully unconditional, right-nested ternary-chain statement,
    // handed to the ordinary makeLeafVertex() path), just sourcing the chain's own
    // terminal (default) value from resetStmtp's own RHS instead of requiring the
    // chain's own true default arm.
    void synthesizeResetMultiArmOverride(AstNode* resetStmtp, const ResetMultiArmOverride& ov) {
        AstNodeAssign* const resetAssignp = VN_AS(resetStmtp, NodeAssign);
        FileLine* const fl = ov.arms.back().stmtp->fileline();
        UINFO(7, "reset-then-multi-arm-override: " << ov.varp->prettyName() << " ("
                  << ov.arms.size() << " arms) at " << fl->ascii());

        AstNodeExpr* valuep = resetAssignp->rhsp()->cloneTree(false);
        for (int i = static_cast<int>(ov.arms.size()) - 1; i >= 0; --i) {
            const MultiArmWrite& arm = ov.arms[i];
            AstNodeExpr* const condClonep = arm.pathCondp->cloneTree(false);
            AstNodeExpr* const valClonep = armValueExpr(arm);
            valuep = new AstCond{fl, condClonep, valClonep, valuep};
        }
        AstAssign* const synthp
            = new AstAssign{fl, new AstVarRef{fl, ov.varp, VAccess::WRITE}, valuep};

        for (const MultiArmWrite& arm : ov.arms) deleteArmStmts(arm);
        // resetStmtp itself is left in place, unvisited - exactly matching
        // synthesizeConditionalOverride()'s own resetStmtp handling (see its comment):
        // the caller's own iteration variable in visitStmtList() reads stmtp->nextp()
        // right after this call returns.
        makeLeafVertex(synthp);
    }

    // --- "Hold" multi-arm handling (latched, no textually-present default) ------
    //
    // Generalizes the reset-then-multi-arm-override family above to an open chain
    // with NO reset statement at all - the shape neither findMultiArmOverrides()
    // (requires closed) nor findResetThenMultiArmOverride() (requires a preceding
    // reset) can resolve. Confirmed real on picorv32.v's 'mem_la_wdata'/
    // 'mem_la_wstrb': a bare '(* full_case *) case (mem_wordsize) 0: ...; 1: ...;
    // 2: ...; endcase' with no assignment to either variable anywhere before the
    // case - relying purely on mem_wordsize's own architectural exhaustiveness
    // (never actually 3 in this design), which Verilator itself does NOT special-
    // case for simulation codegen (confirmed via direct inspection of the plain,
    // non-ButterSim generated C++: a bare if-elseif chain with no final else - the real
    // simulated behavior for the unreachable input is "hold whatever value was
    // there before", falling out of a C++ struct member persisting across calls -
    // ButterSim has no representation for that at all today, every non-register read
    // is assumed freshly computed every cycle).
    //
    // Provably exact, not an approximation - gated on AstVar::isLatched(),
    // Verilator's OWN independent structural analysis (V3Active.cpp's
    // LatchDetectGraph: "not assigned in all control paths of a combinational
    // block", computed early and persisted directly on AstVar, the same durable
    // object btrsimClockedState() already lives on - no new plumbing needed).
    // Confirmed via direct --dump-tree inspection at multiple pipeline stages,
    // including the final pre-codegen dump, that isLatched() precisely
    // distinguishes this shape from Gap 1's own already-fixed, genuinely-non-
    // latched case (alu_out_0, which has a real preceding reset and is NOT
    // flagged latched) - isLatched() is Verilator's own ground truth for exactly
    // the question this detector needs answered, not a heuristic reused
    // speculatively. Never fires for a btrsimClockedState() variable (a real
    // register already has its own correct cross-cycle mechanism, m_pendingReg-
    // Reads/m_regCommitOf - this is a different mechanism for a variable that
    // behaves like a latch without being a clocked register).
    //
    // Reuses collectResetChainArms() completely unchanged (it never assumed a
    // reset exists - only its two *callers* differ: this one discovers candidate
    // keys directly from ifp's own top-level content, matching
    // collectMultiArmBranch()'s own candidate-scanning convention, since there is
    // no reset statement to read the target key off of).
    std::vector<MultiArmOverride> findHoldMultiArmOverrides(AstIf* ifp) {
        std::vector<MultiArmOverride> out;
        std::unordered_set<WordKey, WordKeyHash> candidates;
        for (AstNode* stmtp = ifp->thensp(); stmtp; stmtp = stmtp->nextp()) {
            WordKey key{nullptr, 0};
            if (resolveLhsWordKey(stmtp, key)) candidates.insert(key);
        }
        for (const WordKey& key : candidates) {
            if (key.varp->btrsimClockedState() || !key.varp->isLatched()) continue;
            std::vector<MultiArmWrite> arms;
            if (!collectResetChainArms(ifp, nullptr, key, arms)) continue;
            // Mirrors findResetThenMultiArmOverride()'s own '< 2' scope limit -
            // there is no separate single-arm-no-default detector to defer to here,
            // but a single-arm case is a different, unconfirmed-needed gap (the
            // already-documented "Known Phase 1 limitation" for a plain write-
            // enable-gated scalar write) this detector deliberately does not also
            // start solving as a side effect.
            if (arms.size() < 2) continue;
            out.push_back({key, std::move(arms)});
        }
        return out;
    }

    // Builds and wires the vertex for one findHoldMultiArmOverrides() match -
    // mirrors synthesizeResetMultiArmOverride() above exactly, except the chain's
    // terminal (default) value is a *freshly-constructed* self-reference (nothing
    // to clone - there is no reset statement) rather than an existing statement's
    // RHS. That self-reference must resolve as a genuine cross-cycle read of this
    // same vertex's own previous output, not an ordinary same-cycle lookup (which
    // would just find this same statement's own write, moments earlier in the same
    // resolveStmtDependencies() walk, and correctly skip creating any edge at all
    // for what would otherwise be a same-cycle self-reference) - recorded in
    // m_holdSelfRefs so resolveStmtDependencies() can recognize this *specific*
    // AstVarRef and intercept it before the ordinary lookup ever runs.
    //
    // Emits a real, always-visible diagnostic (not gated behind a debug flag,
    // unlike this file's own UINFO() tracing) - matching this project's own
    // established "- ButterSim <Phase>: ..." plain-stdout convention (see e.g.
    // V3BtrSimPartition.cpp's own non-contiguous-partition notice) - per the user's
    // explicit choice to never resolve this silently, since (unlike the reset-
    // based case) this rests on trusting the design's own exhaustiveness rather
    // than a textually-present, provably-correct default.
    void synthesizeHoldMultiArmOverride(const MultiArmOverride& ov) {
        FileLine* const fl = ov.arms.back().stmtp->fileline();
        std::cout << "- ButterSim Graph: '" << ov.key.varp->prettyName() << "' (" << fl->ascii()
                  << ") is latched with no default arm - modeling the uncovered case as "
                     "a held (cross-cycle self-read) value, per its design's own "
                     "architectural exhaustiveness\n";
        UINFO(2, "hold-multi-arm-override: " << ov.key.varp->prettyName() << " ("
                  << ov.arms.size() << " arms) at " << fl->ascii());

        AstVarRef* const selfRefp = new AstVarRef{fl, ov.key.varp, VAccess::READ};
        m_holdSelfRefs.insert(selfRefp);
        AstNodeExpr* valuep = selfRefp;
        for (int i = static_cast<int>(ov.arms.size()) - 1; i >= 0; --i) {
            const MultiArmWrite& arm = ov.arms[i];
            AstNodeExpr* const condClonep = arm.pathCondp->cloneTree(false);
            AstNodeExpr* const valClonep = armValueExpr(arm);
            valuep = new AstCond{fl, condClonep, valClonep, valuep};
        }
        AstAssign* const synthp
            = new AstAssign{fl, new AstVarRef{fl, ov.key.varp, VAccess::WRITE}, valuep};

        for (const MultiArmWrite& arm : ov.arms) deleteArmStmts(arm);
        makeLeafVertex(synthp);
    }

    // Builds one vertex for a whole findWordCopyRun() run - see that function's own
    // comment for why this exists (coalescing V3Expand's word-copy-split fragments
    // back into the one logical copy they represent) - deliberately not reusing
    // makeLeafVertex()'s general foreach-based walk, since the run's shape (exactly
    // one write, one read, both already known) is fully determined by the caller
    // rather than needing rediscovery. Requires the run's word range to be aligned to
    // a whole number of 64-bit btrsim-words (checked by the caller before calling this -
    // V3BtrSimDEmitTask.cpp's readLocalWord()/writeLocalWord() hard-code the 32-bit-to-
    // 64-bit mapping as native words [2*i, 2*i+1] of one shared local, so a half-btrsim-
    // word write would desync that math). Returns the next statement to resume
    // visitStmtList's walk from (the run's own statements are fully consumed here).
    // Builds one vertex for a whole findWordWriteRun() run - see that function's own
    // comment block for why this exists (a register/wire commit whose RHS is a
    // complex, non-copy expression gets the same V3Expand word-split treatment as a
    // plain copy, but with the inlined expression duplicated per fragment rather
    // than a bare WordSel on the right, so findWordCopyRun() never matches it).
    // Unlike makeCoalescedVertex() below, this can't specialize to "exactly one
    // write, one read, both already known" - the RHS is arbitrary and can differ per
    // fragment (tests/dtt/dtt.v's word6 = a+b+c reads *more* operands than word0 = a*b
    // does) - so it just applies the ordinary per-statement walk
    // (resolveStmtDependencies(), shared with makeLeafVertex()) to every statement in
    // the run against one shared vertex, exactly as if the run were still the one
    // original (pre-V3Expand-split) statement it actually was.
    // Returns the next statement to resume visitStmtList()'s walk from (the run's own
    // statements are fully consumed here) - matching makeCoalescedVertex()'s own
    // convention, not returning the vertex itself.
    AstNode* makeCoalescedWriteVertex(const WordWriteRun& run) {
        if (m_vertexOf.count(run.stmts.front())) return run.stmts.back()->nextp();
        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, run.stmts};
        stampEpoch(vtxp);
        for (AstNode* const stmtp : run.stmts) m_vertexOf.emplace(stmtp, vtxp);

        bool sawIo = false;
        bool sawMain = false;
        for (AstNode* const stmtp : run.stmts) {
            stmtp->foreach([&](const AstNode* nodep) {
                if (isIoNode(nodep)) sawIo = true;
                if (needsMainTileNode(nodep)) sawMain = true;
                // See makeLeafVertex()'s matching comment: checked on every node's own
                // dtype, not just AstVarRef's, so an inlined-away real/etc. temporary's
                // surviving anonymous sub-expressions are still caught.
                if (dtypeNeedsMainTile(nodep->dtypep())) sawMain = true;
            });
            stmtp->foreach([&](const AstNodeCCall* callp) {
                if (isDpiCall(callp)) sawIo = true;
            });
        }
        vtxp->instrCost(btrsimEstimateVertexCost(run.stmts));
        vtxp->isIoTask(sawIo);
        vtxp->needsMainTile(sawMain);

        // One shared dedup set across the whole run, deliberately - see
        // resolveStmtDependencies()'s own comment for the real bug this fixes (a
        // source read by multiple fragments of this run must gain only one edge into
        // this shared vertex, not one per fragment).
        std::unordered_set<VarKey, VarKeyHash> seenReadKeys;
        for (AstNode* const stmtp : run.stmts) resolveStmtDependencies(stmtp, vtxp, seenReadKeys);
        return run.stmts.back()->nextp();
    }

    AstNode* makeCoalescedVertex(const WordCopyRun& run) {
        BtrSimTaskVertex* const vtxp = new BtrSimTaskVertex{&m_graph, run.stmts};
        stampEpoch(vtxp);
        for (AstNode* const stmtp : run.stmts) m_vertexOf.emplace(stmtp, vtxp);

        vtxp->instrCost(btrsimEstimateVertexCost(run.stmts));
        // isIoTask() stays false: this run's shape (AstAssign of WordSel-over-VarRef
        // both sides) can never contain a $display/DPI/etc. call.

        const int btrsimWordOffset = run.loWord / 2;
        const int btrsimWordCount = (static_cast<int>(run.stmts.size()) + 1) / 2;

        m_writtenVars.insert(run.lhsVarp);
        noteDefinition(VarKey{run.lhsVarp, btrsimWordOffset}, vtxp, run.stmts.front()->fileline());
        if (run.lhsVarp->btrsimClockedState()) {
            vtxp->isRegCommit(true);
            recordWriterRange(m_regCommitOf, run.lhsVarp, btrsimWordOffset, btrsimWordCount, vtxp);
            recordWriterRangeShadowed(m_regWriterThisPhase, m_regWriterShadowed,
                                      run.lhsVarp, btrsimWordOffset, btrsimWordCount, vtxp);
        } else {
            recordWriterRange(m_lastWriter, run.lhsVarp, btrsimWordOffset, btrsimWordCount, vtxp);
            m_writtenThisPhase.insert(VarKey{run.lhsVarp, -1});  // see its own comment
        }

        m_readVars.insert(run.rhsVarp);
        for (int w = 0; w < btrsimWordCount; ++w) {
            const int dw = btrsimWordOffset + w;
            constexpr uint32_t wordBits = 64;
            const VarKey key{run.rhsVarp, dw};
            if (run.rhsVarp->btrsimClockedState()) {
                m_pendingRegReads.push_back(PendingRegRead{key, wordBits, vtxp});
            } else {
                BtrSimTaskVertex* writerp = findWriter(m_lastWriter, run.rhsVarp, dw);
                if (!writerp) {
                    const auto countIt = m_writeCountThisPhase.find(key);
                    if (countIt != m_writeCountThisPhase.end() && countIt->second == 1) {
                        m_pendingPhaseReads.push_back(PendingPhaseRead{key, wordBits, vtxp});
                    } else if (countIt == m_writeCountThisPhase.end()
                               && m_writeCountWholeBuild[key] == 1) {
                        m_pendingCrossPhaseReads.push_back(
                                PendingCrossPhaseRead{key, wordBits, vtxp});
                    } else {
                        writerp = &externVertexFor(key);
                    }
                }
                if (writerp && writerp != vtxp) {
                    addOrMergeDataEdge(writerp, vtxp, run.rhsVarp, dw, wordBits,
                                      /*isCrossCycle:*/ false);
                }
            }
        }
        return run.stmts.back()->nextp();
    }

    // If 'callp' targets an ordinary internal helper (not a separate entry point, not
    // DPI), transparently inline it by tracing its body in place of creating a vertex
    // for the call itself. Returns false (nothing done) for entry points and DPI
    // calls, which the caller must turn into their own opaque leaf vertex instead.
    bool tryInlineCall(AstNodeCCall* callp) {
        AstCFunc* const funcp = callp->funcp();
        if (funcp->entryPoint() || isDpiCall(callp)) return false;
        // Trigger-scheduling support functions are scaffolding, not RTL dataflow -
        // skip them entirely (no vertex, no recursion into their body) rather than
        // inlining - see isTriggerSchedFunc()'s comment.
        if (isTriggerSchedFunc(funcp)) return true;
        traceFunc(funcp);
        return true;
    }

    // A call used as a statement (the common case for side-effecting calls, e.g. any
    // 'helper();' line) is wrapped in an AstStmtExpr, since AstNodeCCall is itself an
    // expression node (it has a return value, even when unused) rather than a
    // statement. Unwrap that here so every other check can treat a bare call and a
    // '<call-expr>;' statement identically.
    static AstNodeCCall* asCallStmt(AstNode* stmtp) {
        if (AstStmtExpr* const exprStmtp = VN_CAST(stmtp, StmtExpr)) {
            return VN_CAST(exprStmtp->exprp(), NodeCCall);
        }
        return VN_CAST(stmtp, NodeCCall);
    }

    // Recurse into a transparent statement-list-holding wrapper: AstIf's branches,
    // AstLoop/AstCLocalScope/AstJumpBlock/AstNodeBlock's bodies, etc. Verilator's own
    // trigger-check dispatchers (built by V3OrderCFuncEmitter) have the shape
    // 'if (region_triggered) { call_leaf_func(); ... }', but by the time this pass
    // runs (after V3InlineCFuncs), 'call_leaf_func()' may or may not still be a real
    // call - small enough functions get inlined, splicing their statements directly
    // into the wrapper's body - so shape-matching for "every child is a call" is not
    // reliable. Instead, always recurse unconditionally, treating whatever is found
    // (call, or already-inlined leaf statement, or nested wrapper) the same way
    // visitStmt would treat any other top-level statement. Any condition attached to
    // the wrapper (e.g. an AstIf's scheduler trigger check) is dropped rather than
    // turned into a graph dependency, since in the ButterSim execution model task firing
    // is purely dataflow/argument-driven via the hardware Merge Unit and AQ.
    //
    // Procedural multi-branch RTL 'if/else' and 'case' writes to packed variables
    // are folded upstream into explicit AstCond muxes (with seenCondHashes CSE and
    // maybeWrapGuardedHold() self-hold preservation), while guarded dynamic-array
    // writes thread their enclosing condition down through outerGuardp below:
    // outerGuardp threads a combined guard (see combinedGuard()'s own comment)
    // down through recursion so a dynamic-array write nested several 'if' levels
    // below an enclosing write-enable check still inherits it - nullptr (the
    // default, used by every call site outside this file's own recursion) means
    // "no enclosing guard", identical to this parameter not existing at all.
    void visitStmtList(AstNode* headp, AstNodeExpr* outerGuardp = nullptr) {
        // Publish this list's own guard for maybeWrapGuardedHold(), restoring the enclosing
        // one on the way out so nested lists (and the ordinary unguarded top level) each see
        // their own. Saved/restored rather than passed down through every helper because the
        // writes that need it are created in a dozen places - the synthesis functions, the
        // coalescers, and plain leaves - all of which funnel into makeLeafVertex().
        AstNodeExpr* const prevGuardp = m_curGuardp;
        m_curGuardp = outerGuardp;
        visitStmtListBody(headp, outerGuardp);
        m_curGuardp = prevGuardp;
    }

    void visitStmtListBody(AstNode* headp, AstNodeExpr* outerGuardp) {
        for (AstNode* stmtp = headp; stmtp;) {
            const WordCopyRun run = findWordCopyRun(stmtp);
            const WordWriteRun writeRun = findWordWriteRun(stmtp);
            if (!run.stmts.empty() && run.stmts.size() >= writeRun.stmts.size()) {
                const int n = static_cast<int>(run.stmts.size());
                const int varWords = run.lhsVarp->dtypep() ? run.lhsVarp->dtypep()->widthWords() : 0;
                // Requires the run to align to a whole number of 64-bit btrsim-words (or cover
                // the entire odd-word-count wide variable from word 0) - see
                // makeCoalescedVertex()'s comment for why this isn't just alignment hygiene.
                if (run.loWord % 2 == 0 && (n % 2 == 0 || (run.loWord == 0 && n == varWords))
                    && n >= 2) {
                    stmtp = makeCoalescedVertex(run);
                    continue;
                }
            }
            // findWordWriteRun() is strictly more general than findWordCopyRun() above
            // (any RHS, not just a bare WordSel) - checked second, as a fallback, so the
            // more specific/optimized plain-copy case above still gets its own handling
            // unchanged; this only ever fires when that one didn't match at all, or
            // matched but failed the same alignment requirement (in which case this
            // finds the identical run and fails the identical check, falling through
            // exactly as if neither detector existed - never worse than today).
            if (!writeRun.stmts.empty()) {
                const int n = static_cast<int>(writeRun.stmts.size());
                const int varWords
                    = writeRun.lhsVarp->dtypep() ? writeRun.lhsVarp->dtypep()->widthWords() : 0;
                if (writeRun.loWord % 2 == 0
                    && (n % 2 == 0 || (writeRun.loWord == 0 && n == varWords)) && n >= 2) {
                    // Preserve atomic wide-write coalescing: splitting writes to the same
                    // VlWide variable introduces WAW serialization edges across chunks,
                    // inflating critical path without adding parallelism.
                    stmtp = makeCoalescedWriteVertex(writeRun);
                    continue;
                }
            }
            // "Reset-then-conditional-override" shape (matchResetThenOverride()'s own
            // comment) - checked last among this loop's multi-statement lookaheads.
            // The guarding if need not be stmtp's *immediate* next sibling - see
            // findFollowingGuardIf()'s own comment for why (an unrelated variable's
            // own NBA commit can be interleaved in between).
            if (AstIf* const ifp = findFollowingGuardIf(stmtp)) {
                if (AstNodeAssign* const overrideStmtp = matchResetThenOverride(stmtp, ifp)) {
                    synthesizeConditionalOverride(stmtp, ifp, overrideStmtp);
                    // resetStmtp (stmtp) is left in place, unvisited (see
                    // synthesizeConditionalOverride()'s own comment) - but unlike the
                    // strict-adjacency case this replaces, do NOT jump straight to
                    // ifp: any statement(s) between resetStmtp and ifp are, by
                    // findFollowingGuardIf()'s own scan, confirmed unrelated to this
                    // variable and still need their own ordinary processing. Only
                    // resetStmtp itself is skipped; the walk resumes at the very next
                    // statement and will naturally reach ifp later via ordinary
                    // iteration (whose own then-branch, shortened by overrideStmtp's
                    // removal, gets ordinary unconditional-recursion handling then).
                    stmtp = stmtp->nextp();
                    continue;
                }
            }
            // "Reset-then-multi-arm-override" shape (findResetThenMultiArmOverride()'s
            // own comment) - a chained generalization of the single-override case just
            // above, checked next since it needs the *relaxed* (else-permitting) form
            // of findFollowingGuardIf() the single-override case must not use (an if
            // WITH an else is genuinely a different shape there, not a chain to walk
            // into). Mutually exclusive with the single-override check above: this
            // only ever reaches here when that one already declined (ifp had an else,
            // or matchResetThenOverride() itself found more than one statement in
            // ifp's own then-branch).
            if (AstIf* const ifp = findFollowingGuardIf(stmtp, /*requireNoElse:*/ false)) {
                const ResetMultiArmOverride ov = findResetThenMultiArmOverride(stmtp, ifp);
                // Why a reset-then-override group was NOT recognized, at the one place that
                // knows. computeDeadWrites()'s criterion (d) is anchored here, and its failure
                // mode - one variable quietly reverting to an EXTERN, or to a trailing
                // don't-care write - looks nothing like its cause. Diagnosed by hand twice
                // already (picorv32's current_pc, then picosoc's when ENABLE_IRQ added an arm).
                if (ov.arms.empty()) {
                    if (const AstNodeAssign* const rap = VN_CAST(stmtp, NodeAssign)) {
                        if (const AstVarRef* const rrp = VN_CAST(rap->lhsp(), VarRef)) {
                            UINFO(6, "  reset-chain: no group for " << rrp->varp()->prettyName()
                                      << " at " << stmtp->fileline()->ascii()
                                      << " (collectResetChainArms declined)");
                        }
                    }
                }
                if (!ov.arms.empty()) {
                    synthesizeResetMultiArmOverride(stmtp, ov);
                    // Mirrors the single-override case's own comment exactly: only
                    // resetStmtp is skipped here, not the whole chain up to ifp.
                    stmtp = stmtp->nextp();
                    continue;
                }
            }
            visitStmt(stmtp, outerGuardp);
            stmtp = stmtp->nextp();
        }
    }

    void visitStmt(AstNode* stmtp, AstNodeExpr* outerGuardp = nullptr) {
        // Never real dataflow, regardless of what's inside: a bare comment carries no
        // value at all, and a 'return' belongs to whichever named C++ helper function
        // originally contained it (spliced in by V3InlineCFuncs.cpp alongside its
        // own now-meaningless comment marker - isInlinedTriggerSchedScope() above
        // handles the *comment*'s own containing scope, but a non-trigger-related
        // helper's return statement, e.g. _eval_phase__ico's own top-level 'return
        // __VicoExecute;' reporting whether anything in this phase fired, is a
        // sibling of - not inside - any such scope, so needs its own, more general
        // check here) - ButterSim's own per-cycle task functions are always void and
        // communicate exclusively via push_args, so a real RTL return value could
        // never legitimately reach this point. Found via a real crash on the
        // simplest possible test design: a cloned bare 'return expr;' inside a
        // void-returning ButterSim task function does not even compile.
        if (VN_IS(stmtp, Comment) || VN_IS(stmtp, CReturn) || VN_IS(stmtp, Var)) return;
        if (AstNodeCCall* const callp = asCallStmt(stmtp)) {
            if (tryInlineCall(callp)) return;
        } else if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            // Genuine two-input-mux shape (findBothBranchesOverrides()'s own
            // comment) - checked first, before anything else below, so each
            // matched pair is fully consumed (both original statements unlinked,
            // replaced by one synthesized ternary vertex) before
            // peelGuardedDynArrayWrites() ever walks these branches' own
            // (now-shortened) statement lists.
            for (const BranchOverridePair& pair : findBothBranchesOverrides(ifp)) {
                synthesizeBothBranchesOverride(ifp, pair.thenStmtp, pair.elseStmtp);
            }
            // N-way generalization of the pair above (findMultiArmOverrides()'s own
            // comment) - checked next, before peelGuardedDynArrayWrites() walks these
            // branches' own (possibly now-shortened) statement lists, for the same
            // reason: each matched arm's own consumed statement must be gone before
            // anything else re-processes it.
            //
            // Paired up by (varp, btrsim-word index) before synthesizing - see
            // synthesizeMultiArmOverridePair()'s own comment for why two independent
            // vertices for the two native-word halves of one btrsim-word is a real
            // corruption bug, not just a missed optimization. Discovery order (this
            // vector's own order, preserved by findMultiArmOverrides() as priority
            // order within each entry's own arms - unrelated to and not disturbed by
            // this pairing, which only reorders *across* entries) is scanned once,
            // O(n^2) in the number of overrides at this one 'if' (bounded by the
            // widest single value any real design splits into native words - never
            // more than a few dozen), rather than sorted into a hash map, so the
            // fallback loop below stays deterministic without needing its own sort.
            std::vector<MultiArmOverride> overrides = findMultiArmOverrides(ifp);
            std::vector<bool> consumed(overrides.size(), false);
            for (size_t i = 0; i < overrides.size(); ++i) {
                if (consumed[i]) continue;
                const MultiArmOverride& ov = overrides[i];
                if (ov.key.rawWordIdx < 0) {
                    synthesizeMultiArmOverride(ov);
                    continue;
                }
                const int siblingIdx = (ov.key.rawWordIdx % 2 == 0) ? ov.key.rawWordIdx + 1
                                                                     : ov.key.rawWordIdx - 1;
                size_t siblingPos = overrides.size();
                for (size_t j = i + 1; j < overrides.size(); ++j) {
                    if (!consumed[j] && overrides[j].key.varp == ov.key.varp
                        && overrides[j].key.rawWordIdx == siblingIdx) {
                        siblingPos = j;
                        break;
                    }
                }
                if (siblingPos == overrides.size()) {
                    // Documented boundary, not yet exercised by any current design
                    // (every current multi-arm chain needs either both native-word
                    // halves of a btrsim-word or neither): falls through to the
                    // ordinary single-vertex path, which is exactly today's
                    // pre-pairing behavior for this one word - still wrong if this
                    // word's own btrsim-word sibling turns out to be written by some
                    // *other*, non-multi-arm mechanism, but no worse than before this
                    // pairing existed.
                    synthesizeMultiArmOverride(ov);
                } else {
                    consumed[siblingPos] = true;
                    if (ov.key.rawWordIdx < siblingIdx) {
                        synthesizeMultiArmOverridePair(ov, overrides[siblingPos]);
                    } else {
                        synthesizeMultiArmOverridePair(overrides[siblingPos], ov);
                    }
                }
            }
            // "Hold" multi-arm handling (findHoldMultiArmOverrides()'s own comment) -
            // an open chain findMultiArmOverrides() just declined (it returns nothing
            // at all for an open chain, regardless of what any individual key's own
            // sub-structure looks like - see its own early bail), where the target
            // key(s) are latched rather than closed by a preceding reset. Guarded to
            // rawWordIdx<0 (whole-variable) - a latched value split into native words
            // would need the same two-halves pairing synthesizeMultiArmOverridePair()
            // exists for in the closed-chain case, not yet implemented here since no
            // current design needs it; skipping (rather than mis-synthesizing each
            // native word as its own independent whole-variable override) leaves it
            // for whatever already handles the unmatched shape, same as this
            // detector's own documented-boundary precedent elsewhere.
            for (const MultiArmOverride& ov : findHoldMultiArmOverrides(ifp)) {
                if (ov.key.rawWordIdx >= 0) continue;
                synthesizeHoldMultiArmOverride(ov);
            }
            // Write-enable-gated dynamic-array write(s) ('if (cond) { ... }' with or
            // without an else) - checked *before* the general "recurse, drop the
            // condition" handling that used to run unconditionally here, which would
            // otherwise silently model these writes as happening every cycle
            // regardless of 'cond' (a real, confirmed correctness bug for any design
            // gating a register-file write this way). Each branch is walked
            // statement-by-statement (peelGuardedDynArrayWrites()), peeling off one
            // recognized guarded dynamic-array write at a time - either a single bare
            // ArraySel write (a value no wider than 64 bits, needing no word-
            // splitting), or a multi-statement WordSel-run (findGuardedDynArrayWord
            // WriteRunAt()'s own comment - a value wider than 64 bits, split by
            // V3Expand into several native-word writes sharing one guard) - rather
            // than requiring the *entire* branch to match one uniform shape:
            // V3Delayed can share one guard flag across multiple independent arrays'
            // commits when they always fire together (see that function's own comment
            // for the confirmed tests/cache/cache.v example - tag_ram/valid_ram/data_ram
            // all committing under one shared flag), so a branch is not always
            // homogeneous. Each recognized write gets its own guarded vertex, guarded
            // by this level's own condition combined with whatever outerGuardp
            // already applies (combinedGuard()'s own comment - needed because
            // tests/cache/cache.v's own write-miss/write-hit array writes sit two levels
            // below 'if (wen)', under an else-less 'if (!hit) ... else ...' that by
            // itself contains no directly-peelable write at all, only that nested
            // if - a *third*, real, previously-undetected bug found this session:
            // 'wen' never appeared as a dependency of anything, silently making
            // every one of these writes unconditional on it, because the old version
            // of this code only ever combined a guarded write with its own
            // *immediate* enclosing if, discarding every outer level the moment a
            // leftover statement got re-visited via visitStmt() as if independent).
            // Anything left over that matches neither shape falls through to
            // ordinary per-statement handling under the *same* effective guard
            // (recursing, not dropping it - the guard only vanishes once a
            // statement reaches makeLeafVertex() itself, which never reads
            // outerGuardp at all) - the same already-documented, already-accepted
            // limitation as before this capability existed for a non-array
            // statement specifically (Architecture Decision correction #3), just no
            // longer also losing the guard for a *nested* dynamic-array write the
            // way discarding the whole branch on any non-conforming sibling used to.
            //
            // isSchedulingCond() makes a purely Verilator-internal scheduling
            // condition (isSchedulingCond()'s own comment - every '_eval_phase__X'
            // function's own '__VXExecute'/trigger-check wrapping) transparent
            // here: outerGuardp passes through this level unchanged rather than
            // being combined with it, since none of ButterSim's own real per-cycle
            // tasks - nor any hand-written harness driving them - has any way to
            // supply a value for a scheduling-internal signal at all. A real,
            // confirmed bug found this session, not guessed: without this check,
            // tests/gatedreg/gatedreg.v's own generated code ended up depending on
            // __VnbaExecute/__VnbaTriggered as if they were ordinary primary
            // inputs, which no harness could ever satisfy, deadlocking the design.
            const bool schedulingCond = isSchedulingCond(ifp->condp());
            // A trigger check tells us WHICH HALF of the clock period its body runs in. The
            // condition itself stays transparent (nothing can drive __VnbaTriggered), but the
            // epoch it names is recorded for every vertex created inside it - see
            // triggerMaskOf() and BtrSimTaskVertex::epoch(). Saved/restored around the recursion
            // so a nested check cannot leak its epoch to a following sibling.
            const int prevEpoch = m_curEpoch;
            const AstVar* const prevTriggerVecp = m_curTriggerVecp;
            if (schedulingCond) {
                const AstVar* vecp = nullptr;
                int word = 0;
                uint64_t mask = 0;
                if (triggerMaskOf(ifp->condp(), vecp, word, mask, m_epochVecs)) {
                    const int ep = epochOfMask(vecp, word, mask, m_epochBitMap);
                    if (ep >= 0) {
                        m_curEpoch = ep;
                        m_curTriggerVecp = vecp;
                    }
                }
            }
            if (ifp->thensp()) {
                AstNodeExpr* const thenGuardp
                    = schedulingCond ? outerGuardp : combinedGuard(outerGuardp, ifp->condp(), false);
                // Write-enable-gated register hold(s) (matchGuardedRegHoldWrite()'s
                // own comment) - checked before the dynamic-array peeler below, since
                // it targets a disjoint statement shape (a plain AstVarRef LHS, never
                // an AstArraySel/WordSel-over-ArraySel one) and mutates ifp->thensp()
                // in place, exactly like visitStmtList()'s own sequential lookahead
                // chaining - the dynamic-array peeler re-reads ifp->thensp() fresh
                // right after, seeing whatever this pass left behind.
                if (thenGuardp) peelGuardedRegHoldWrites(ifp, ifp->thensp(), thenGuardp);
                // Route the leftover statements through visitStmtList() itself, not a
                // one-at-a-time visitStmt() loop - see this function's own comment
                // above (why the loop existed at all) plus the note below for why the
                // switch is safe. peelGuardedDynArrayWrites()'s return value is
                // deliberately ignored here (its own header comment already documents
                // that a consumed statement's unlinkFrBack() leaves the surviving ones
                // correctly linked - ifp->thensp(), re-read fresh, already *is* the
                // leftover list) - only its side effect (consuming what it recognizes)
                // is needed before visitStmtList() gets its own turn on what's left.
                //
                // Why this matters, not just "cleaner": visitStmtList()'s own
                // lookahead chain (findWordCopyRun()/findWordWriteRun()/
                // matchResetThenOverride()/findResetThenMultiArmOverride(), all via
                // findFollowingGuardIf()) was previously *unreachable* for a reset-
                // then-override pair nested inside an if's own branch (as opposed to
                // being top-level siblings) - visitStmt()'s own one-at-a-time dispatch
                // only ever calls trySynthesizeNestedOverride() (a strictly narrower,
                // single-Const-override-only detector) for such a statement, via its
                // own end-of-function fallthrough. Confirmed real on picorv32.v's
                // 'current_pc' (fully nested inside 'cpu_state_fetch's own if-branch,
                // itself nested inside case(cpu_state)'s own if-elseif lowering): its
                // reset ('current_pc = reg_next_pc;', a VarRef RHS, not Const) and its
                // own case-arm override (a ternary RHS, not Const either) both declined
                // trySynthesizeNestedOverride()'s Const-only check, falling through to
                // ordinary "last write wins" - a real correctness gap this file's own
                // Architecture Decision correction #3 already documents, now avoidable
                // for this specific reachable-chain shape rather than assumed
                // unavoidable. Confirmed safe by direct reasoning, not just "regression
                // suite stayed green": visitStmtList()'s own detectors don't reference
                // outerGuardp at all (they operate purely on AST structure), and
                // whatever they synthesize flows into the completely ordinary
                // makeLeafVertex() path - which, like every other statement reached via
                // this nested dispatch, already drops the enclosing if's own condition
                // (Architecture Decision correction #3's own limitation, unchanged
                // either way) - so this is strictly a *reach* fix (more shapes get a
                // chance at the existing, already-correct detectors), never a new
                // semantic path.
                peelGuardedDynArrayWrites(ifp->thensp(), thenGuardp);
                {
                    // Publish which AstIf thenGuardp came from, so maybeWrapGuardedHold()
                    // can ask whether the guard actually covers every read.
                    AstIf* const prevIfp = m_curGuardIfp;
                    if (thenGuardp) m_curGuardIfp = ifp;
                    visitStmtList(ifp->thensp(), thenGuardp);
                    m_curGuardIfp = prevIfp;
                }
            }
            if (ifp->elsesp()) {
                AstNodeExpr* const elseGuardp
                    = schedulingCond ? outerGuardp : combinedGuard(outerGuardp, ifp->condp(), true);
                if (elseGuardp) peelGuardedRegHoldWrites(ifp, ifp->elsesp(), elseGuardp);
                peelGuardedDynArrayWrites(ifp->elsesp(), elseGuardp);
                {
                    AstIf* const prevIfp = m_curGuardIfp;
                    if (elseGuardp) m_curGuardIfp = ifp;
                    visitStmtList(ifp->elsesp(), elseGuardp);
                    m_curGuardIfp = prevIfp;
                }
            }
            m_curEpoch = prevEpoch;
            m_curTriggerVecp = prevTriggerVecp;
            return;
        } else if (AstLoop* const loopp = VN_CAST(stmtp, Loop)) {
            visitStmtList(loopp->stmtsp(), outerGuardp);
            return;
        } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            // Skip entirely (not even a leaf vertex) if this is a stock-inlined call to
            // trigger-scheduling scaffolding (isInlinedTriggerSchedScope()'s doc
            // comment) - the same category tryInlineCall() below already skips for a
            // call site V3InlineCFuncs.cpp did *not* already splice away.
            if (!isInlinedTriggerSchedScope(scopep)) visitStmtList(scopep->stmtsp(), outerGuardp);
            return;
        } else if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
            visitStmtList(jumpp->stmtsp(), outerGuardp);
            return;
        } else if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
            visitStmtList(blockp->stmtsp(), outerGuardp);
            return;
        }
        // Scheduler scaffolding whose call is a subexpression, not the whole statement
        // (callsTriggerSchedFunc()'s doc comment) or direct writes to scheduling-flag
        // variables (e.g. __VicoTriggered[0] = firstIteration) - skip entirely.
        if (callsTriggerSchedFunc(stmtp) || writesSchedulingFlagVar(stmtp)) return;
        // Checked only when outerGuardp is non-null (see trySynthesizeNestedOverride()'s
        // own comment) - a true no-op whenever there's no outer guard to combine with,
        // which is every design without a multi-level-nested reset-then-override shape.
        if (outerGuardp && trySynthesizeNestedOverride(stmtp, outerGuardp)) return;
        makeLeafVertex(stmtp);
    }

    void traceFunc(AstCFunc* funcp) {
        if (!m_tracedFuncs.insert(funcp).second) return;  // Already traced this leaf function
        visitStmtList(funcp->stmtsp());
    }

    // --- Per-phase write-occurrence counting (Phase 1 NBA walk-order fix) ------
    //
    // build()'s main loop walks each '_eval_phase__X' function exactly once, in one
    // linear pass, so a read of (varp, wordOffset) resolves against whatever's been
    // recorded in m_lastWriter *so far* - correct only if Verilator's own generated
    // statement order within that one phase is already write-before-read. Confirmed
    // false for nba-phase logic specifically (Verilator settles it *iteratively*, via
    // an outer do-while loop in its own generated '_eval()'): a
    // statement can textually read a value before its own writer, within the same
    // generated function, relying on a later call to that function to see the
    // settled value. ButterSim's single un-iterated walk has no equivalent, so such a read
    // fell through to a bogus EXTERN (primary-input) placeholder for what is really
    // an ordinary internal signal.
    //
    // Fix: a read whose exact (varp, wordOffset) key has *exactly one* write
    // occurrence anywhere within the *same phase* has no ambiguity about which
    // writer it binds to, regardless of textual position - unlike a key written
    // multiple times in genuine sequential order within one block ('x=5; y=x; x=10;
    // z=x;' - y must bind to the first write, z to the second), which must keep
    // today's exact textual-order-sensitive resolution untouched. This walker
    // computes that per-phase count *before* the real walk runs, so makeLeafVertex()/
    // makeCoalescedVertex() can defer (rather than immediately EXTERN-fall-back) a
    // read whose count is exactly 1 - see m_writeCountThisPhase's own declaration.
    //
    // Deliberately mirrors visitStmtList()/visitStmt()/traceFunc()'s exact recursion
    // shape (same skip/recurse rules) so it finds the same set of leaf statements -
    // but with its own, function-local dedup set ('counted'), entirely separate from
    // m_tracedFuncs/m_vertexOf, so this throwaway pre-pass can never interfere with
    // the real walk that follows it. Deliberately does *not* special-case
    // findWordCopyRun()-coalesced runs (unlike visitStmtList()): undercounting can't
    // happen this way (the same underlying leaf statements are visited either way),
    // only *overcounting* a coalesced run's fragments as separate writes - which just
    // makes this fix conservatively inapplicable to that (unrelated, already-handled)
    // case, never wrong.
    //
    // The one deliberate exception is findResetThenMultiArmOverride() (see its own
    // header comment): unlike the coalescing detectors above, THIS one is confirmed
    // necessary (picorv32.v's alu_out/alu_out_0) - an overcount here isn't just
    // conservative, it's actively wrong, since it would leave the read stuck at
    // EXTERN even after the chain is correctly synthesized into one statement. See
    // countWritesVisitStmtList()'s own comment for the matching (read-only) mirror.
    int m_countGuardDepth = 0;
    std::unordered_set<VarKey, VarKeyHash> m_hasUnguardedWriteThisPhase;

    void countPhaseWrites(AstCFunc* rootp) {
        std::unordered_set<const AstCFunc*> counted;
        m_consumedByResetOverrideCount.clear();
        m_hasUnguardedWriteThisPhase.clear();
        m_countGuardDepth = 0;
        countWritesTraceFunc(rootp, counted);
    }

    // Populates m_writeCountWholeBuild - called once, before build()'s own per-phase
    // loop starts (i.e. before any real vertex has been created at all).
    //
    // Deliberately computed *upfront*, not accumulated incrementally phase-by-phase
    // as build() walks them (an earlier version of this fix did exactly that, and
    // regressed several existing designs - see this function's own motivating bug,
    // confirmed via direct evidence, not guessed): every read whose key has *zero*
    // occurrences anywhere in the whole per-cycle template (an ordinary primary
    // input - the overwhelming majority of every EXTERN this backend ever creates)
    // must still resolve to EXTERN *immediately*, at the exact same point in the walk
    // as before this fix existed, not deferred to the very end of build(). Deferring
    // it anyway (which an incremental, per-phase-accumulated count cannot avoid,
    // since it can't yet distinguish "zero so far, more to come" from "zero, and
    // that's final" mid-walk) changes creation order for every one of those ordinary
    // EXTERN vertices, which shifts their BtrSimTaskVertex::id() relative to real
    // vertices - and id() ordering is directly load-bearing for fan-tree chunking
    // stability (buildFanInTree()/buildFanOutTree() sort by it - see V3BtrSimAllocate-
    // Args.cpp's own "Phase 4 fan-tree stable-ordering fix"). Confirmed by direct
    // reproduction: an incremental version of this fix silently reshaped
    // tests/stress/stress.v/tests/dtt/dtt.v/tests/rv32i/rv32i.v/tests/regfile/regfile.v's own fan-tree
    // groupings (wrong numeric results and/or a hand-derived harness's hardcoded
    // btrsim_fanN target no longer existing), even though every one of those designs'
    // own EXTERN reads are genuine primary inputs that never needed cross-phase
    // deferral at all - the *timing* of their own EXTERN creation, not their
    // resolution, was the actual regression.
    //
    // Reuses countWritesTraceFunc()/countWritesVisitStmtList()/countWritesVisitStmt()
    // completely unchanged, just called across every phase root in sequence with ONE
    // shared 'counted' dedup set (spanning the whole call, not reset per root) so a
    // helper function reachable from more than one phase root - if that's even
    // possible; not confirmed to happen in practice - contributes its own writes only
    // once, matching this whole mechanism's own "count occurrences of leaf
    // statements" model rather than "count how many times a statement executes".
    // Temporarily borrows m_writeCountThisPhase/m_consumedByResetOverrideCount as
    // scratch space (both already the correct destination type, and both get freshly
    // re-cleared before the first real phase runs anyway, since build()'s own loop
    // does exactly that at the top of every iteration) rather than duplicating the
    // whole counting walk a second time for a second destination map.
    void computeWholeBuildWriteCounts(const std::vector<AstCFunc*>& phaseRoots) {
        m_writeCountThisPhase.clear();
        m_consumedByResetOverrideCount.clear();
        m_hasUnguardedWriteThisPhase.clear();
        m_countGuardDepth = 0;
        std::unordered_set<const AstCFunc*> counted;
        for (AstCFunc* const rootp : phaseRoots) countWritesTraceFunc(rootp, counted);
        m_writeCountWholeBuild = m_writeCountThisPhase;
        m_writeCountThisPhase.clear();
        m_consumedByResetOverrideCount.clear();
        m_hasUnguardedWriteThisPhase.clear();
    }

    void countWritesTraceFunc(AstCFunc* funcp, std::unordered_set<const AstCFunc*>& counted) {
        if (!counted.insert(funcp).second) return;
        countWritesVisitStmtList(funcp->stmtsp(), counted);
    }

    // Mirrors visitStmtList()'s own findResetThenMultiArmOverride() lookahead, read-
    // only (see countPhaseWrites()'s own comment for why an exact mirror of the real
    // walk's grouping is required here, unlike every other coalescing detector).
    // Deliberately does NOT also mirror matchResetThenOverride()'s older, single-arm
    // shape - that one's own overcounting (reset + one override = 2 raw occurrences
    // vs. its true post-synthesis count of 1) is the same pre-existing, always-safe-
    // to-be-conservative-about limitation as the word-copy/word-write coalescers
    // above; no design has needed it deferred yet, so it's left as-is rather than
    // sprouting a second, unconfirmed-necessary special case here.
    //
    // On a match, every arm statement is recorded in m_consumedByResetOverrideCount so
    // countWritesVisitStmt()'s own later, ordinary recursion into ifp's branches (once
    // this loop's later iteration reaches ifp itself - only resetStmtp is skipped
    // here, exactly like the real walk) does not re-count them - see that set's own
    // declaration comment.
    void countWritesVisitStmtList(AstNode* headp, std::unordered_set<const AstCFunc*>& counted) {
        for (AstNode* stmtp = headp; stmtp;) {
            if (m_consumedByResetOverrideCount.count(stmtp)) {
                stmtp = stmtp->nextp();
                continue;
            }
            const WordCopyRun copyRun = findWordCopyRun(stmtp);
            const WordWriteRun writeRun = findWordWriteRun(stmtp);
            if (!copyRun.stmts.empty() && copyRun.stmts.size() >= writeRun.stmts.size()) {
                const int n = static_cast<int>(copyRun.stmts.size());
                const int varWords
                    = copyRun.lhsVarp->dtypep() ? copyRun.lhsVarp->dtypep()->widthWords() : 0;
                if (copyRun.loWord % 2 == 0
                    && (n % 2 == 0 || (copyRun.loWord == 0 && n == varWords)) && n >= 2) {
                    if (!copyRun.lhsVarp->btrsimClockedState()) {
                        const int btrsimWordOffset = copyRun.loWord / 2;
                        const int btrsimWordCount = (n + 1) / 2;
                        for (int w = 0; w < btrsimWordCount; ++w) {
                            ++m_writeCountThisPhase[VarKey{copyRun.lhsVarp, btrsimWordOffset + w}];
                        }
                        if (copyRun.loWord == 0) {
                            ++m_writeCountThisPhase[VarKey{copyRun.lhsVarp, -1}];
                        }
                    }
                    if (m_livenessScanActive) {
                        for (AstNode* const s : copyRun.stmts) recordLivenessInLeaf(s);
                    }
                    stmtp = copyRun.stmts.back()->nextp();
                    continue;
                }
            }
            if (!writeRun.stmts.empty()) {
                const int n = static_cast<int>(writeRun.stmts.size());
                const int varWords
                    = writeRun.lhsVarp->dtypep() ? writeRun.lhsVarp->dtypep()->widthWords() : 0;
                if (writeRun.loWord % 2 == 0
                    && (n % 2 == 0 || (writeRun.loWord == 0 && n == varWords)) && n >= 2) {
                    if (!writeRun.lhsVarp->btrsimClockedState()) {
                        const int elemBtrSimWords = wordsForBits(edgeBitWidth(writeRun.lhsVarp));
                        const int btrsimWordOffset
                            = (writeRun.elem >= 0 ? writeRun.elem * elemBtrSimWords : 0)
                              + writeRun.loWord / 2;
                        const int btrsimWordCount = (n + 1) / 2;
                        for (int w = 0; w < btrsimWordCount; ++w) {
                            ++m_writeCountThisPhase[VarKey{writeRun.lhsVarp, btrsimWordOffset + w}];
                        }
                        if (writeRun.elem < 0 && writeRun.loWord == 0) {
                            ++m_writeCountThisPhase[VarKey{writeRun.lhsVarp, -1}];
                        }
                    }
                    if (m_livenessScanActive) {
                        for (AstNode* const s : writeRun.stmts) recordLivenessInLeaf(s);
                    }
                    stmtp = writeRun.stmts.back()->nextp();
                    continue;
                }
            }
            // Mirror visitStmtList()'s own single-override lookahead first, in its exact
            // dispatch order. This mirroring used to be deliberately omitted as merely
            // "conservative" (an overcount only ever makes the deferral inapplicable, never
            // wrong) - but m_writeCountThisPhase is now also read as "how many LOGICAL
            // writes does this variable have in this phase", by maybeWrapGuardedHold(), and
            // for that question an overcount is not conservative at all: it hides the fact
            // that a reset+override pair is one write, so a variable written exactly once
            // (as one collapsed pair) looks written twice and its guard never gets restored.
            if (AstIf* const ifp = findFollowingGuardIf(stmtp)) {
                if (AstNodeAssign* const overrideStmtp = matchResetThenOverride(stmtp, ifp)) {
                    AstNodeAssign* const resetAssignp = VN_CAST(stmtp, NodeAssign);
                    AstVarRef* const resetRefp
                        = resetAssignp ? VN_CAST(resetAssignp->lhsp(), VarRef) : nullptr;
                    if (resetRefp && !resetRefp->varp()->btrsimClockedState()) {
                        const VarKey key{resetRefp->varp(), -1};
                        if (m_countGuardDepth == 0) m_hasUnguardedWriteThisPhase.insert(key);
                        int& cnt = m_writeCountThisPhase[key];
                        if (cnt == 0 || m_countGuardDepth == 0) ++cnt;
                        // A single-arm collapse is every bit as much a "reset-then-override
                        // group" as the multi-arm one, so it must ALSO anchor
                        // computeDeadWrites()'s criterion (d) and feed its line extents.
                        // Missing this regressed picorv32 immediately: because this branch
                        // continues past the multi-arm branch below (the only place that
                        // used to record the group), current_pc's own group went unrecorded,
                        // criterion (d) lost its anchor, and current_pc reverted to a
                        // spurious EXTERN.
                        if (m_livenessScanActive) {
                            m_livenessGroupVars.emplace(resetRefp->varp(), m_livenessPhase);
                            VarLiveness& live = m_varLiveness[resetRefp->varp()];
                            noteLivenessLine(live, stmtp->fileline(), /*isWrite:*/ true);
                            noteLivenessLine(live, overrideStmtp->fileline(), /*isWrite:*/ true);
                        }
                    }
                    m_consumedByResetOverrideCount.insert(overrideStmtp);
                    stmtp = stmtp->nextp();
                    continue;
                }
            }
            if (AstIf* const ifp = findFollowingGuardIf(stmtp, /*requireNoElse:*/ false)) {
                const ResetMultiArmOverride ov = findResetThenMultiArmOverride(stmtp, ifp);
                // Why a reset-then-override group was NOT recognized, at the one place that
                // knows. computeDeadWrites()'s criterion (d) is anchored here, and its failure
                // mode - one variable quietly reverting to an EXTERN, or to a trailing
                // don't-care write - looks nothing like its cause. Diagnosed by hand twice
                // already (picorv32's current_pc, then picosoc's when ENABLE_IRQ added an arm).
                if (ov.arms.empty()) {
                    if (const AstNodeAssign* const rap = VN_CAST(stmtp, NodeAssign)) {
                        if (const AstVarRef* const rrp = VN_CAST(rap->lhsp(), VarRef)) {
                            UINFO(6, "  reset-chain: no group for " << rrp->varp()->prettyName()
                                      << " at " << stmtp->fileline()->ascii()
                                      << " (collectResetChainArms declined)");
                        }
                    }
                }
                if (!ov.arms.empty()) {
                    const VarKey key{ov.varp, -1};
                    if (m_countGuardDepth == 0) m_hasUnguardedWriteThisPhase.insert(key);
                    int& cnt = m_writeCountThisPhase[key];
                    if (cnt == 0 || m_countGuardDepth == 0) ++cnt;
                    // Anchor for computeDeadWrites()'s criterion (d) - recorded only while
                    // that scan is running, from the one place that authoritatively knows a
                    // group was recognized. The group's own statements never reach
                    // recordLivenessInLeaf() (this loop skips resetStmtp, and each arm is
                    // skipped via m_consumedByResetOverrideCount), so "the suppressed write
                    // is not itself part of the group" holds by construction.
                    if (m_livenessScanActive) {
                        m_livenessGroupVars.emplace(ov.varp, m_livenessPhase);
                        // The group's statements never reach recordLivenessInLeaf(), so
                        // fold their own source lines in here - criterion (e) needs the
                        // earliest line of *every* write to this variable, the reset
                        // itself very much included (it is normally the earliest of all).
                        VarLiveness& live = m_varLiveness[ov.varp];
                        noteLivenessLine(live, stmtp->fileline(), /*isWrite:*/ true);
                        for (const MultiArmWrite& arm : ov.arms) {
                            noteLivenessLine(live, arm.stmtp->fileline(), /*isWrite:*/ true);
                        }
                    }
                    for (const MultiArmWrite& arm : ov.arms) {
                        m_consumedByResetOverrideCount.insert(arm.stmtp);
                        for (AstNode* const extrap : arm.extraConsumedStmtps) {
                            m_consumedByResetOverrideCount.insert(extrap);
                        }
                    }
                    stmtp = stmtp->nextp();
                    continue;
                }
            }
            countWritesVisitStmt(stmtp, counted);
            stmtp = stmtp->nextp();
        }
    }

    void countWritesVisitStmt(AstNode* stmtp, std::unordered_set<const AstCFunc*>& counted) {
        // Already counted once, as part of a collapsed findResetThenMultiArmOverride()
        // group discovered from its own reset statement's position - see
        // countWritesVisitStmtList()'s own comment and m_consumedByResetOverrideCount's
        // declaration. A true no-op whenever that set is empty (every design without
        // this exact shape).
        if (m_consumedByResetOverrideCount.count(stmtp)) return;
        if (VN_IS(stmtp, Comment) || VN_IS(stmtp, CReturn) || VN_IS(stmtp, Var)) return;
        if (AstNodeCCall* const callp = asCallStmt(stmtp)) {
            AstCFunc* const funcp = callp->funcp();
            if (!funcp->entryPoint() && !isDpiCall(callp)) {
                if (!isTriggerSchedFunc(funcp)) countWritesTraceFunc(funcp, counted);
                return;
            }
        } else if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            // Mirrors visitStmt()'s own findHoldMultiArmOverrides() dispatch, read-
            // only - same rationale as this file's own findResetThenMultiArmOverride()
            // mirror above (an uncollapsed raw count would wrongly decline same-phase
            // deferral for a key this detector will, moments later in the real walk,
            // correctly collapse to one). Found real, not guessed, on picorv32.v:
            // mem_la_wdata/mem_la_wstrb are read (via 'mem_wdata<=mem_la_wdata;'/
            // similar) *earlier* in the same nba-phase walk than their own case
            // statement, so without this mirror the hold-synthesis succeeds but the
            // read still resolved to EXTERN anyway - confirmed via direct tracing
            // (the EXTERN and the successful "3 arms" synthesis both appearing in the
            // same phase's own log, EXTERN first). Guarded to rawWordIdx<0 (whole-
            // variable) matching this whole detector family's own current scope - a
            // latched value split into native words is a documented, not-yet-
            // exercised boundary this mirror does not need to handle either, for the
            // same reason visitStmt()'s own dispatch doesn't yet pair native-word
            // halves for the hold case (see findHoldMultiArmOverrides()'s own header).
            //
            // Real double-counting bug found and fixed here, not guessed: this read-
            // only counting walk (unlike the real walk, which mutates - deleting each
            // consumed arm statement upon a successful synthesis) never deletes
            // anything, so it re-visits every arm's own if-node independently as the
            // walk's own ordinary recursion reaches each one in turn (ifp->elsesp()'s
            // own deeper content) - and each one *also* independently satisfies
            // findHoldMultiArmOverrides()'s own candidate scan and chain-walk,
            // re-discovering the *same* logical override starting from a shorter
            // remaining chain (e.g. arm1+arm2, having already counted arm0+arm1+arm2
            // from arm0's own position) - inflating the count past 1 for a key this
            // whole mirror exists specifically to keep at exactly 1. Guarded by
            // checking whether this override's own first arm was already consumed by
            // an earlier, wider discovery (starting further up the same chain) before
            // incrementing at all - confirmed via direct tracing (added, used, then
            // removed) that picorv32.v's own mem_la_wdata was being counted twice
            // (once from arm0's own position with 3 arms, once from arm1's with 2)
            // before this guard existed, leaving its whole-build count at 2 and its
            // own early read (in the same nba-phase walk, textually before the case
            // statement) permanently stuck at EXTERN despite the hold-synthesis
            // itself succeeding moments later.
            for (const BranchOverridePair& pair : findBothBranchesOverrides(ifp)) {
                if (m_consumedByResetOverrideCount.count(pair.thenStmtp)) continue;
                const AstVar* const varp = VN_AS(pair.thenStmtp->lhsp(), VarRef)->varp();
                const VarKey key{varp, -1};
                if (m_countGuardDepth == 0) m_hasUnguardedWriteThisPhase.insert(key);
                int& cnt = m_writeCountThisPhase[key];
                if (cnt == 0 || !m_hasUnguardedWriteThisPhase.count(key)) ++cnt;
                m_consumedByResetOverrideCount.insert(pair.thenStmtp);
                m_consumedByResetOverrideCount.insert(pair.elseStmtp);
            }
            for (const MultiArmOverride& ov : findMultiArmOverrides(ifp)) {
                if (m_consumedByResetOverrideCount.count(ov.arms.front().stmtp)) continue;
                const bool isUnpackArr = ov.key.varp->dtypep()
                                         && VN_IS(ov.key.varp->dtypep()->skipRefp(), UnpackArrayDType);
                const int btrsimWordIdx
                    = ov.key.rawWordIdx < 0
                          ? -1
                          : (isUnpackArr ? ov.key.rawWordIdx : ov.key.rawWordIdx / 2);
                if (btrsimWordIdx >= 0) {
                    if (!isUnpackArr && (ov.key.rawWordIdx % 2) == 0) {
                        ++m_writeCountThisPhase[VarKey{ov.key.varp, btrsimWordIdx}];
                    } else if (isUnpackArr) {
                        ++m_writeCountThisPhase[VarKey{ov.key.varp, btrsimWordIdx}];
                    }
                    if (ov.key.rawWordIdx == 0) {
                        ++m_writeCountThisPhase[VarKey{ov.key.varp, -1}];
                    }
                } else {
                    const VarKey key{ov.key.varp, -1};
                    if (m_countGuardDepth == 0) m_hasUnguardedWriteThisPhase.insert(key);
                    int& cnt = m_writeCountThisPhase[key];
                    if (cnt == 0 || !m_hasUnguardedWriteThisPhase.count(key)) ++cnt;
                }
                for (const MultiArmWrite& arm : ov.arms) {
                    m_consumedByResetOverrideCount.insert(arm.stmtp);
                    for (AstNode* const extrap : arm.extraConsumedStmtps) {
                        m_consumedByResetOverrideCount.insert(extrap);
                    }
                }
            }
            for (const MultiArmOverride& ov : findHoldMultiArmOverrides(ifp)) {
                if (ov.key.rawWordIdx >= 0) continue;
                if (m_consumedByResetOverrideCount.count(ov.arms.front().stmtp)) continue;
                ++m_writeCountThisPhase[VarKey{ov.key.varp, -1}];
                for (const MultiArmWrite& arm : ov.arms) {
                    m_consumedByResetOverrideCount.insert(arm.stmtp);
                    for (AstNode* const extrap : arm.extraConsumedStmtps) {
                        m_consumedByResetOverrideCount.insert(extrap);
                    }
                }
            }
            const bool isSched = isSchedulingCond(ifp->condp());
            if (!isSched) ++m_countGuardDepth;
            countWritesVisitStmtList(ifp->thensp(), counted);
            countWritesVisitStmtList(ifp->elsesp(), counted);
            if (!isSched) --m_countGuardDepth;
            return;
        } else if (AstLoop* const loopp = VN_CAST(stmtp, Loop)) {
            countWritesVisitStmtList(loopp->stmtsp(), counted);
            return;
        } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            if (!isInlinedTriggerSchedScope(scopep)) countWritesVisitStmtList(scopep->stmtsp(), counted);
            return;
        } else if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
            countWritesVisitStmtList(jumpp->stmtsp(), counted);
            return;
        } else if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
            countWritesVisitStmtList(blockp->stmtsp(), counted);
            return;
        }
        if (callsTriggerSchedFunc(stmtp)) return;
        countWritesInLeaf(stmtp);
        // Piggybacked on this same walk (rather than duplicating its recursion shape in a
        // third walker, which is exactly how this file has accumulated divergence bugs
        // before) - active only while computeDeadWrites() is running.
        if (m_livenessScanActive) recordLivenessInLeaf(stmtp);
    }

    // The liveness scan's own leaf action: records, for one leaf statement, every
    // non-register variable it reads (updating that variable's own read bookkeeping) and
    // every one it writes (as a WriteOcc to be judged once the whole scan completes).
    //
    // Deliberately whole-VARIABLE granularity, not per-(varp, wordOffset) key: strictly
    // more conservative than the per-word keys the rest of this machinery uses (a read of
    // *any* word of a variable keeps *every* write to it live), which is the safe
    // direction, and it sidesteps the whole-variable-alias/multi-word-range subtleties
    // that findWriter()/recordWriterRange() have to handle - a dead-write suppression
    // that got those subtleties wrong would silently drop a real dependency.
    // Folds one statement's source position into varp's own liveness record, keeping the
    // read/write line extents criterion (e) needs and noticing if they ever span more than
    // one file (in which case line order says nothing and the criterion declines).
    void noteLivenessLine(VarLiveness& live, FileLine* flp, bool isWrite,
                          const AstVar* varp = nullptr) {
        if (isWrite && varp && varp->fileline()
            && flp->filenameno() == varp->fileline()->filenameno()
            && flp->lineno() <= varp->fileline()->lineno()) {
            return;
        }
        if (live.fileno == -1) {
            live.fileno = flp->filenameno();
        } else if (live.fileno != flp->filenameno()) {
            live.multiFile = true;
        }
        const int line = flp->lineno();
        if (isWrite) {
            live.minWriteLine = std::min(live.minWriteLine, line);
        } else {
            live.minReadLine = std::min(live.minReadLine, line);
            live.maxReadLine = std::max(live.maxReadLine, line);
        }
    }

    void recordLivenessInLeaf(AstNode* stmtp) {
        const int seq = ++m_livenessSeq;
        stmtp->foreach([&](AstVarRef* refp) {
            AstVar* const varp = refp->varp();
            if (varp->btrsimClockedState()) return;
            if (m_dynamicArrayVars.count(varp)) return;
            if (refp->access().isReadOrRW()) {
                VarLiveness& live = m_varLiveness[varp];
                live.lastReadSeq = seq;
                if (live.readCount == 0) live.firstReadPhase = m_livenessPhase;
                live.lastReadPhase = m_livenessPhase;
                ++live.readCount;
                noteLivenessLine(live, refp->fileline(), /*isWrite:*/ false, varp);
            }
            if (refp->access().isWriteOrRW()) {
                m_writeOccs.push_back(WriteOcc{stmtp, varp, seq, m_livenessPhase});
                noteLivenessLine(m_varLiveness[varp], refp->fileline(), /*isWrite:*/ true, varp);
            }
        });
    }

    // Identifies every statement whose writes are provably unobservable, so both the
    // occurrence count and the last-writer registration can skip them (see
    // m_deadWriteStmts). Runs once, before any other pre-pass or real walk.
    //
    // WHY THIS EXISTS. Verilog's own "reset a scratch variable to a don't-care at the end
    // of a block" idiom (picorv32.v:1974's 'current_pc = 'bx;', the motivating case)
    // produces a real, live-looking write that is textually *after* every reader of that
    // variable, and that sits outside the case-statement structure holding the variable's
    // genuine reset+override chain. It breaks the NBA walk-order deferral fix (see
    // countPhaseWrites()) in two mutually-reinforcing ways: it inflates the key's own
    // occurrence count past the "exactly 1" threshold a read needs in order to defer at
    // all, AND - if a read did somehow defer anyway - it overwrites the real writer in
    // m_lastWriter before the deferred read's own end-of-phase resolution reads it back.
    // Suppressing it in both places, together, is what makes the deferral correct;
    // either suppression alone leaves the other half broken.
    //
    // WHY A LIVENESS TEST AND NOT A VALUE-SHAPE ONE. An earlier design tried to recognize
    // this idiom by its literal RHS ("is this an all-X constant"). That cannot work at
    // this point in the pipeline, confirmed empirically via --dump-tree rather than
    // assumed: V3Unknown (Verilator.cpp's early pass list, long before this backend's own
    // insertion point) unconditionally rewrites every four-state constant into a concrete
    // two-state one under any --x-assign policy ('bx becomes 8'h0 under the default), so
    // AstConst::num().isAllX() is guaranteed false by the time ButterSim sees the AST. The
    // property that actually matters was never the RHS's shape anyway - it is that
    // *nothing reads the result*, which is what this scan measures directly.
    //
    // THE CRITERION. A statement is dead only if EVERY non-register variable it writes
    // satisfies all of:
    //   (a) the variable is read at least once somewhere (a never-read variable is left
    //       alone entirely - suppressing it would change nothing about resolution while
    //       needlessly perturbing an already-working path),
    //   (b) every read of it lies in the same phase as this write (a read in a *different*
    //       phase may legitimately consume this write via the cross-phase deferral path,
    //       m_pendingCrossPhaseReads, regardless of walk order), and
    //   (c) every read of it precedes this write in the scan's own global statement order,
    //       and
    //   (d) the variable has a collapsed reset-then-override synthesis group (see
    //       findResetThenMultiArmOverride()) in that same phase, and
    //   (e) in RTL SOURCE-LINE order, every read of it sits strictly between the earliest
    //       write to it and this write (all in one file; if the lines span several files
    //       their order is meaningless and this declines).
    // A statement mixing a dead write with a live one is conservatively treated as live.
    //
    // WHY (e) IS ALSO LOAD-BEARING. (c) uses the scan's own walk order, which for an
    // _eval_phase__* body is Verilator's *scheduled* order, not the RTL's execution order -
    // that mismatch is precisely why the deferral mechanism this fix serves exists at all.
    // So (c) cannot tell "the read happens after the reset, and this trailing write is
    // therefore unobservable" (picorv32's current_pc: reset at :1495, reads at :1526/:1527,
    // cleanup at :1974) from "the read happens BEFORE the reset, so it observes the
    // *previous* edge's trailing value and this write is maximally live"
    // (tests/readbeforewrite/readbeforewrite.v, whose 'out_reg <= scratch;' is the always
    // block's first statement). Both look identical in walk order. Confirmed by running
    // the latter through an ordinary --cc Verilator simulation: out_reg is 0 on every
    // cycle regardless of the inputs, i.e. genuinely the stale cross-edge value - so
    // suppressing that write would make ButterSim model a confidently wrong value where it
    // previously (correctly, if conservatively) fell back to EXTERN.
    // Within one always block, RTL line order IS execution order, which is what (e)
    // recovers. Comparing filelines is only sound because every statement involved here
    // originates from one such block; when that does not hold the lines are unrelated,
    // which the same-file/multiFile guards turn into a decline rather than a wrong answer.
    //
    // WHY (d) IS LOAD-BEARING, not belt-and-braces. (c) alone is NOT a valid deadness
    // proof, confirmed empirically on picorv32.v rather than reasoned about: an
    // _eval_phase__* function body is re-executed in a settle loop (_eval()'s own
    // 'do {...} while (__VnbaPhaseResult)'), so for an ordinary combinational signal a
    // read positioned *earlier* in walk order is precisely the next iteration's read
    // observing this write - the write is maximally live. Gating on (c) alone flagged 12
    // statements on picorv32.v, of which 11 were exactly that shape (mem_la_addr,
    // mem_done, cpuregs_rs1/rs2, mem_rdata_word, mem_rdata_latched_noshuffle, ...), and
    // suppressing them turned each into a spurious EXTERN - the very symptom this whole
    // fix exists to remove, inflicted on 4 more variables.
    // (d) is what separates the two: a group means the variable is authoritatively
    // (re)computed from a default plus conditional overrides at one place in this phase,
    // which is what makes a *later*, plain write to the same scratch variable the
    // "cleanup / don't-care" idiom rather than a live combinational result. It is also
    // exactly self-consistent with what the deferral does anyway - a deferred read of such
    // a variable resolves to the group's own synthesized vertex, so leaving a later
    // cleanup write registered as the key's last writer would contradict the model the
    // rest of this machinery has already committed to.
    void computeDeadWrites(const std::vector<AstCFunc*>& phaseRoots) {
        m_varLiveness.clear();
        m_writeOccs.clear();
        m_livenessGroupVars.clear();
        m_livenessSeq = 0;
        m_livenessScanActive = true;
        // Borrows m_writeCountThisPhase/m_consumedByResetOverrideCount as scratch exactly
        // like computeWholeBuildWriteCounts() does (both are re-cleared before any real
        // use); one shared 'counted' set across every root, for the same reason.
        m_writeCountThisPhase.clear();
        m_consumedByResetOverrideCount.clear();
        std::unordered_set<const AstCFunc*> counted;
        for (size_t i = 0; i < phaseRoots.size(); ++i) {
            m_livenessPhase = static_cast<int>(i);
            countWritesTraceFunc(phaseRoots[i], counted);
        }
        m_livenessScanActive = false;
        m_livenessPhase = -1;
        m_writeCountThisPhase.clear();
        m_consumedByResetOverrideCount.clear();

        // Judge each write occurrence, then AND the verdicts per statement so a statement
        // is only ever declared dead when every one of its own writes is.
        std::unordered_map<const AstNode*, bool> allDead;
        for (const WriteOcc& occ : m_writeOccs) {
            bool dead = false;
            const auto liveIt = m_varLiveness.find(occ.varp);
            if (liveIt != m_varLiveness.end()
                && m_livenessGroupVars.count(std::make_pair(occ.varp, occ.phase))) {
                const VarLiveness& live = liveIt->second;
                dead = live.readCount > 0 && live.firstReadPhase == occ.phase
                       && live.lastReadPhase == occ.phase && live.lastReadSeq < occ.seq
                       // Criterion (e): in RTL source order, every read must sit strictly
                       // BETWEEN the variable's earliest write and this one.
                       && !live.multiFile
                       && occ.stmtp->fileline()->filenameno() == live.fileno
                       && live.minReadLine > live.minWriteLine
                       && live.maxReadLine < occ.stmtp->fileline()->lineno();
            }
            if (liveIt != m_varLiveness.end()
                && m_livenessGroupVars.count(std::make_pair(occ.varp, occ.phase))) {
                // Every criterion's own value for an anchored variable, so a "why is this
                // write not suppressed?" question is answered from a trace rather than by
                // re-deriving the scan by hand.
                const VarLiveness& live = liveIt->second;
                UINFO(6, "  dead-write judge: " << occ.varp->prettyName() << " write seq="
                          << occ.seq << " line=" << occ.stmtp->fileline()->lineno()
                          << " -> dead=" << dead << "  (reads=" << live.readCount
                          << " phases=" << live.firstReadPhase << ".." << live.lastReadPhase
                          << " vs " << occ.phase << ", lastReadSeq=" << live.lastReadSeq
                          << ", multiFile=" << live.multiFile << ", lines: read "
                          << live.minReadLine << ".." << live.maxReadLine << " write from "
                          << live.minWriteLine << ")");
            }
            const auto ins = allDead.emplace(occ.stmtp, dead);
            if (!ins.second) ins.first->second = ins.first->second && dead;
        }
        // Which variables got an anchor at all, and which writes were judged. This trace
        // exists because criterion (d)'s anchor is easy to lose to an unrelated change
        // elsewhere in Phase 1 (it depends on matchResetThenOverride()/
        // findResetThenMultiArmOverride() still recognizing the same group), and the symptom
        // - one variable quietly becoming an EXTERN - looks nothing like the cause.
        for (const auto& pair : m_livenessGroupVars) {
            UINFO(6, "  dead-write anchor: " << pair.first->prettyName()
                      << " phase " << pair.second);
        }
        m_deadWriteStmts.clear();
        for (const auto& pair : allDead) {
            if (pair.second) m_deadWriteStmts.insert(pair.first);
        }
        UINFO(4, "V3BtrSimGraph::computeDeadWrites(): " << m_deadWriteStmts.size()
                  << " unobservable write statement(s) of " << allDead.size() << " scanned");
        for (const WriteOcc& occ : m_writeOccs) {
            if (!m_deadWriteStmts.count(occ.stmtp)) continue;
            const VarLiveness& live = m_varLiveness[occ.varp];
            UINFO(6, "  dead write: " << occ.stmtp->fileline()->ascii() << " "
                      << occ.stmtp->typeName() << " var=" << occ.varp->prettyName()
                      << " writeSeq=" << occ.seq << " phase=" << occ.phase
                      << " reads=" << live.readCount << " lastReadSeq=" << live.lastReadSeq
                      << " readPhases=" << live.firstReadPhase << ".." << live.lastReadPhase);
        }
    }

    // The leaf action: mirrors makeLeafVertex()'s write-side handling only (no vertex
    // creation, no m_lastWriter/m_regCommitOf mutation, no read-side handling at all -
    // reads don't matter for counting). Register writes are out of scope here: a
    // register read never uses m_writeCountThisPhase at all (m_pendingRegReads
    // already defers *every* register read, unconditionally, until the very end of
    // build() - a fully general, already-correct mechanism this fix must not touch).
    void countWritesInLeaf(AstNode* stmtp) {
        // A dead write is not an observable occurrence of this key at all, so it must not
        // inflate the count that decides whether a read can defer - see
        // computeDeadWrites(). Skipped here rather than filtered afterwards so every
        // consumer of these counts (per-phase and whole-build alike) agrees by
        // construction.
        if (m_deadWriteStmts.count(stmtp)) return;
        const std::unordered_map<const AstVarRef*, std::pair<int, uint32_t>> resolvedOfRef
            = resolveWordOffsets(stmtp);
        stmtp->foreach([&](AstVarRef* refp) {
            if (!refp->access().isWriteOrRW()) return;
            AstVar* const varp = refp->varp();
            if (varp->btrsimClockedState()) return;  // Register write - out of scope, see above
            if (const AstWordSel* const wselp = VN_CAST(refp->backp(), WordSel)) {
                if (wselp->fromp() == refp) {
                    if (const AstConst* const bitp = VN_CAST(wselp->bitp(), Const)) {
                        if ((bitp->toSInt() % 2) != 0) return;
                    }
                }
            }
            const auto resolvedIt = resolvedOfRef.find(refp);
            const int wordOffset = resolvedIt != resolvedOfRef.end() ? resolvedIt->second.first : -1;
            const uint32_t width = resolvedIt != resolvedOfRef.end() ? resolvedIt->second.second
                                                                      : edgeBitWidth(varp);
            const bool isUnpackArr
                = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
            const bool isRmwContinuation = stmtp->exists([&](const AstVarRef* rrefp) {
                if (rrefp == refp || rrefp->varp() != varp || !rrefp->access().isReadOrRW()
                    || m_holdSelfRefs.count(rrefp)) {
                    return false;
                }
                const auto rIt = resolvedOfRef.find(rrefp);
                const int rOff = rIt != resolvedOfRef.end() ? rIt->second.first : -1;
                return rOff < 0 || wordOffset < 0 || rOff == wordOffset;
            });
            const auto bumpCount = [&](const VarKey& k) {
                if (m_countGuardDepth == 0) m_hasUnguardedWriteThisPhase.insert(k);
                int& cnt = m_writeCountThisPhase[k];
                const bool isGuardedContinuation
                    = m_countGuardDepth > 0 && cnt > 0
                      && !isUnpackArr && edgeBitWidth(varp) <= 64 && !isDelayedNbaTemp(varp);
                if ((!isRmwContinuation && !isGuardedContinuation) || cnt == 0) ++cnt;
            };
            if (wordOffset >= 0) {
                const int wordCount = wordsForBits(width);
                for (int w = 0; w < wordCount; ++w) bumpCount(VarKey{varp, wordOffset + w});
                if (!isUnpackArr && edgeBitWidth(varp) > 64 && wordOffset == 0) {
                    bumpCount(VarKey{varp, -1});
                }
            } else {
                bumpCount(VarKey{varp, -1});
                if (!isUnpackArr && width > 64) {
                    const int wordCount = wordsForBits(width);
                    for (int w = 0; w < wordCount; ++w) bumpCount(VarKey{varp, w});
                }
            }
        });
    }

    // ==================================================================================
    // Generic sequential-write -> priority-mux normalization
    // ==================================================================================
    //
    // THE PROBLEM this closes. Phase 1 builds one vertex per write statement and resolves
    // a variable's readers against "whichever vertex wrote it last in the walk". For a
    // variable written from several *mutually exclusive* branches of an if/else (or of a
    // lowered 'case'), that is simply wrong - the last branch's value is modeled as if it
    // were unconditional. This file's Architecture Decision correction #3 has documented
    // the gap since Phase 1, and a family of narrow detectors (matchResetThenOverride(),
    // findResetThenMultiArmOverride(), findBothBranchesOverrides(),
    // trySynthesizeNestedOverride(), findHoldMultiArmOverrides()) has been growing to
    // recognize one specific shape at a time. picorv32.v shows why that approach ran out:
    // 59 distinct variables there hit last-write-wins, in at least four different shapes,
    // and the most common one is not exotic at all - it is a guarded write with the
    // 'if (!resetn)' override written LAST rather than first, which is how picorv32's
    // entire instruction decoder is written. With that broken, every 'instr_*' flag reads
    // as a constant 0, nothing ever decodes, and the core traps two cycles after reset.
    //
    // THE FIX is to stop pattern-matching shapes and instead do what the language itself
    // says: symbolically execute the statement list. A variable's value after a block is
    // a priority mux over its writes, later writes winning, defaulting either to an
    // earlier unconditional write or (if there is none) to the value it held before.
    // Every one of the detectors above is a special case of that, so this deliberately
    // runs FIRST - before computeDeadWrites()/countPhaseWrites()/the real walk - and
    // rewrites the AST so those detectors simply never see a multi-write shape again.
    // Whatever it declines still reaches them exactly as before, so a shape it cannot
    // model is never made worse.
    //
    // It is a real AST rewrite (delete N assignments, insert 1), which is safe here for
    // the same reason peelGuardedRegHoldWrites()/peelGuardedDynArrayWrites() already
    // mutate in place: with --btrsim, this AST is consumed only by V3EmitBtrSim, and the
    // ordinary V3EmitC path is bypassed entirely.
    //
    // Eligibility is deliberately narrow, and every condition below is there to keep some
    // existing, already-working path untouched rather than as generic caution:
    //   - scalar (<=64-bit, non-unpacked-array) whole-variable writes only, so the
    //     word-copy/word-write coalescers keep every wide register commit they handle now;
    //   - no write may read the variable it writes, so a read-modify-write chain (which
    //     last-write-wins already models correctly) is left alone;
    //   - the variable may not be read anywhere at or before the mux's insertion point,
    //     since one mux at the end cannot reproduce a mid-block sequential read;
    //   - every write's own outermost condition-free ancestor must be a sibling of the
    //     others', so there is one well-defined statement list to insert the mux into;
    //   - nothing between the first and last write may redefine a non-register variable
    //     that an earlier arm reads, since the arms are being evaluated at the last
    //     write's position rather than at their own.

    struct MuxWrite {
        AstNodeAssign* stmtp = nullptr;
        AstNodeExpr* condp = nullptr;  // owned clone; nullptr == unconditional
        AstNode* topp = nullptr;  // outermost condition-free ancestor statement
        bool selfRead = false;  // RHS reads the variable being written
        // Execution-order position of the OUTERMOST enclosing 'if' whose condition reads a
        // non-register variable, or INT_MAX if no enclosing condition reads one. The arm's
        // path condition is evaluated there, not at the arm's own statement, so that is the
        // point a rewrite of one of its inputs has to be measured against.
        int condRefSeq = INT_MAX;
    };

    // Execution-order positions within one function body, used only by the interleaving
    // check below. Rebuilt per candidate rather than cached per scope, because folding one
    // variable deletes and inserts statements and so invalidates every later position.
    struct MuxOrder {
        std::unordered_map<const AstNode*, int> seqOf;  // statement -> pre-order position
        std::unordered_map<const AstNode*, int> subtreeEnd;  // statement -> last position in it
        // Every position at which a non-register variable is written, per variable, paired
        // with the leaf statement that writes it. Registers and dynamic-array variables are
        // excluded because a read of one is resolved position-independently (see
        // MuxScan::regReadsAreCrossCycle). The statement is what lets muxRewrittenInWindow()
        // ask whether a rewrite is reachable at all from the arm that reads it, rather than
        // only where it sits.
        struct Write {
            int seq;
            AstNode* stmtp;
        };
        std::unordered_map<const AstVar*, std::vector<Write>> writeSeqs;
        std::unordered_map<const AstNode*, int> listIdOf;
        std::unordered_map<const AstNode*, AstNode*> parentOf;
        std::unordered_map<const AstVar*, std::vector<AstNode*>> varStmts;
        std::unordered_map<const AstVar*, std::unordered_set<const AstNode*>> varStmtSet;
        int maxSeq = 0;
        int numLists = 0;
        bool valid = false;

        void clear() {
            seqOf.clear();
            subtreeEnd.clear();
            writeSeqs.clear();
            listIdOf.clear();
            parentOf.clear();
            varStmts.clear();
            varStmtSet.clear();
            maxSeq = 0;
            numLists = 0;
            valid = false;
        }
        void addStmtForVar(const AstVar* varp, AstNode* stmtp) {
            auto& set = varStmtSet[varp];
            auto& vec = varStmts[varp];
            for (AstNode* p = stmtp; p;) {
                if (!set.insert(p).second) break;
                vec.push_back(p);
                const auto it = parentOf.find(p);
                p = (it != parentOf.end()) ? it->second : nullptr;
            }
        }
        void removeLeafStmt(AstNode* stmtp) {
            seqOf.erase(stmtp);
            subtreeEnd.erase(stmtp);
            listIdOf.erase(stmtp);
            parentOf.erase(stmtp);
            stmtp->foreach([&](const AstVarRef* r) {
                const AstVar* const v = r->varp();
                const auto sit = varStmtSet.find(v);
                if (sit != varStmtSet.end()) sit->second.erase(stmtp);
                const auto vit = varStmts.find(v);
                if (vit != varStmts.end()) {
                    auto& vec = vit->second;
                    vec.erase(std::remove(vec.begin(), vec.end(), stmtp), vec.end());
                }
                if (r->access().isWriteOrRW()) {
                    const auto wit = writeSeqs.find(v);
                    if (wit != writeSeqs.end()) {
                        auto& wvec = wit->second;
                        wvec.erase(std::remove_if(wvec.begin(), wvec.end(),
                                                  [&](const Write& e) { return e.stmtp == stmtp; }),
                                   wvec.end());
                    }
                }
            });
        }
        bool sameList(const AstNode* a, const AstNode* b) const {
            if (a == b) return true;
            const auto ia = listIdOf.find(a);
            const auto ib = listIdOf.find(b);
            if (ia != listIdOf.end() && ib != listIdOf.end()) return ia->second == ib->second;
            return siblingListHeadOf(const_cast<AstNode*>(a))
                   == siblingListHeadOf(const_cast<AstNode*>(b));
        }
        bool isLater(AstNode* beforep, AstNode* afterp) const {
            if (beforep == afterp || !sameList(beforep, afterp)) return false;
            const auto ia = seqOf.find(beforep);
            const auto ib = seqOf.find(afterp);
            if (ia != seqOf.end() && ib != seqOf.end()) return ia->second < ib->second;
            return isLaterSibling(beforep, afterp);
        }
        AstNode* getParent(AstNode* nodep) const {
            const auto it = parentOf.find(nodep);
            return (it != parentOf.end()) ? it->second : muxParentOf(nodep);
        }
        void reindexWalk(AstNode* headp) {
            for (AstNode* s = headp; s; s = s->nextp()) {
                maxSeq += 1024;
                seqOf[s] = maxSeq;
                if (AstIf* const ifp = VN_CAST(s, If)) {
                    reindexWalk(ifp->thensp());
                    reindexWalk(ifp->elsesp());
                } else if (AstLoop* const loopp = VN_CAST(s, Loop)) {
                    reindexWalk(loopp->stmtsp());
                } else if (AstCLocalScope* const scopep = VN_CAST(s, CLocalScope)) {
                    reindexWalk(scopep->stmtsp());
                } else if (AstJumpBlock* const jumpp = VN_CAST(s, JumpBlock)) {
                    reindexWalk(jumpp->stmtsp());
                } else if (AstNodeBlock* const blockp = VN_CAST(s, NodeBlock)) {
                    reindexWalk(blockp->stmtsp());
                }
                subtreeEnd[s] = maxSeq;
            }
        }
        void reindexSeqs(AstNode* rootStmtsp) {
            maxSeq = 0;
            reindexWalk(rootStmtsp);
            for (auto& kv : writeSeqs) {
                for (Write& e : kv.second) {
                    const auto it = seqOf.find(e.stmtp);
                    if (it != seqOf.end()) e.seq = it->second;
                }
            }
        }
    };
    struct MuxScan {
        bool ok = true;
        // True when ButterSim models this variable as a register (btrsimClockedState()), which
        // makes every read of it position-independent: resolveStmtDependencies() defers such
        // a read to m_pendingRegReads and resolves it at the very end of build() against
        // m_regCommitOf, i.e. as a CROSS-CYCLE read of the commit vertex, no matter where in
        // the statement list the reader sits. Moving the write therefore cannot change what
        // any reader sees, so the read-position and condition-read restrictions below - both
        // of which exist purely to protect a mid-block sequential read - do not apply.
        //
        // This is not a marginal relaxation. Without it, picorv32 folded 24 of its 60
        // multi-branch variables and declined 17 more solely because the same big NBA
        // function that writes them also reads them - which is what every 'instr_*' decode
        // flag does, and they are exactly the ones that have to be right for the core to
        // execute anything.
        bool regReadsAreCrossCycle = false;
        const MuxOrder* ordp = nullptr;
        std::vector<MuxWrite> writes;
        // Execution-order position of each read of the variable (its containing statement's,
        // or the enclosing 'if's for a read inside a condition), and the statement node.
        std::vector<int> readSeqs;
        std::vector<AstNode*> readStmts;
        // Condition-free ancestor of each write to only PART of the variable (a bit or
        // part-select LHS). Tracked apart from readSeqs because the cross-cycle relaxation
        // above must NOT apply to it: picorv32.v writes 'reg_pc[1:0] <= 0' after the whole-
        // variable arms, and a folded whole-variable mux placed after that partial write
        // would silently discard it. Position matters here whatever the reads do.
        std::vector<AstNode*> partialWriteTops;
        void fail() { ok = false; }
        ~MuxScan() {
            for (MuxWrite& w : writes) {
                if (w.condp) w.condp->deleteTree();
            }
        }
    };

    // First element of 'nodep's own sibling list. backp() points at the parent for a
    // list's first element and at the previous sibling for every other one, so this
    // walks back to the head - the cheapest available "are these two nodes siblings"
    // test, and the reason it is a test at all rather than an assumption: this file has
    // already been bitten once by treating backp() as if it meant parentage
    // (readOutsideGuard()'s own comment).
    static AstNode* siblingListHeadOf(AstNode* nodep) {
        while (nodep->backp() && nodep->backp()->nextp() == nodep) nodep = nodep->backp();
        return nodep;
    }

    // True if 'afterp' comes strictly after 'beforep' in their shared sibling list.
    static bool isLaterSibling(AstNode* beforep, AstNode* afterp) {
        for (AstNode* p = beforep->nextp(); p; p = p->nextp()) {
            if (p == afterp) return true;
        }
        return false;
    }

    // Always clones, unlike combinedGuard(), which returns 'condp' itself when there is
    // no outer guard and no negation - fine for its own callers (which hand the result
    // straight to a synthesizer that clones again) but not here, where the result is
    // stored and later spliced into a new tree.
    static AstNodeExpr* muxAndGuard(AstNodeExpr* outerp, AstNodeExpr* condp, bool negate) {
        FileLine* const fl = condp->fileline();
        AstNodeExpr* innerp = condp->cloneTree(false);
        if (negate) innerp = new AstLogNot{fl, innerp};
        if (!outerp) return innerp;
        // AstLogAnd, not AstAnd - same width-truncation bug as combinedGuard()'s (see its
        // comment; tests/bitguard/bitguard.v): a masked bit-test condition ANDed bitwise with a
        // 0/1 boolean is constant false whenever the mask sits above bit 0.
        return new AstLogAnd{fl, outerp->cloneTree(false), innerp};
    }

    static bool matchMuxTargetLhs(const AstNode* lhsp, const AstVar* varp, int targetWord) {
        if (targetWord < 0) {
            const AstVarRef* const refp = VN_CAST(lhsp, VarRef);
            return refp && refp->varp() == varp;
        }
        if (varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) {
            const AstArraySel* const aselp = VN_CAST(lhsp, ArraySel);
            if (!aselp) return false;
            const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
            const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
            return refp && refp->varp() == varp && idxp && idxp->toSInt() == targetWord;
        }
        const AstWordSel* const wselp = VN_CAST(lhsp, WordSel);
        if (!wselp) return false;
        const AstVarRef* const refp = VN_CAST(wselp->fromp(), VarRef);
        const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
        return refp && refp->varp() == varp && idxp && idxp->toSInt() == targetWord;
    }

    static bool exprReadsMuxTarget(AstNode* rootp, const AstVar* varp, int targetWord) {
        if (!rootp) return false;
        return rootp->exists([&](const AstVarRef* refp) {
            if (refp->varp() != varp || !refp->access().isReadOrRW()) return false;
            if (targetWord < 0) return true;
            if (const AstWordSel* const wselp = VN_CAST(refp->backp(), WordSel)) {
                if (wselp->fromp() == refp) {
                    if (const AstConst* const idxp = VN_CAST(wselp->bitp(), Const)) {
                        return idxp->toSInt() == targetWord;
                    }
                }
            }
            if (const AstArraySel* const aselp = VN_CAST(refp->backp(), ArraySel)) {
                if (aselp->fromp() == refp) {
                    if (const AstConst* const idxp = VN_CAST(aselp->bitp(), Const)) {
                        return idxp->toSInt() == targetWord;
                    }
                }
            }
            return true;
        });
    }

    static uint64_t fullMaskForWidth(int w) {
        return (w <= 0 || w >= 64) ? ~0ULL : ((1ULL << w) - 1ULL);
    }

    static std::unordered_map<const AstNodeExpr*, uint64_t>& nonZeroBitsCache() {
        static std::unordered_map<const AstNodeExpr*, uint64_t> s_cache;
        return s_cache;
    }

    static uint64_t maxNonZeroBits(const AstNodeExpr* exprp) {
        if (!exprp || exprp->width() > 64) return ~0ULL;
        auto& cache = nonZeroBitsCache();
        const auto it = cache.find(exprp);
        if (it != cache.end()) return it->second;
        const uint64_t full = fullMaskForWidth(exprp->width());
        uint64_t res = full;
        if (const AstConst* const cp = VN_CAST(exprp, Const)) {
            res = cp->toUQuad() & full;
        } else if (const AstCCast* const castp = VN_CAST(exprp, CCast)) {
            res = maxNonZeroBits(castp->lhsp()) & full;
        } else if (const AstAnd* const andp = VN_CAST(exprp, And)) {
            res = maxNonZeroBits(andp->lhsp()) & maxNonZeroBits(andp->rhsp()) & full;
        } else if (const AstOr* const orp = VN_CAST(exprp, Or)) {
            res = (maxNonZeroBits(orp->lhsp()) | maxNonZeroBits(orp->rhsp())) & full;
        } else if (const AstXor* const xorp = VN_CAST(exprp, Xor)) {
            res = (maxNonZeroBits(xorp->lhsp()) | maxNonZeroBits(xorp->rhsp())) & full;
        } else if (const AstCond* const condp = VN_CAST(exprp, Cond)) {
            res = (maxNonZeroBits(condp->thenp()) | maxNonZeroBits(condp->elsep())) & full;
        } else if (const AstShiftL* const shlp = VN_CAST(exprp, ShiftL)) {
            if (const AstConst* const cp = VN_CAST(shlp->rhsp(), Const)) {
                const uint32_t sh = cp->toUInt();
                res = (sh >= 64U) ? 0ULL : ((maxNonZeroBits(shlp->lhsp()) << sh) & full);
            }
        } else if (const AstShiftR* const shrp = VN_CAST(exprp, ShiftR)) {
            if (const AstConst* const cp = VN_CAST(shrp->rhsp(), Const)) {
                const uint32_t sh = cp->toUInt();
                res = (sh >= 64U) ? 0ULL : ((maxNonZeroBits(shrp->lhsp()) >> sh) & full);
            }
        }
        cache[exprp] = res;
        return res;
    }

    static uint64_t neededMaskOf(const AstNode* nodep, const AstNode* rootp) {
        if (!nodep || nodep->width() > 64) return ~0ULL;
        const uint64_t full = fullMaskForWidth(nodep->width());
        if (nodep == rootp || !nodep->backp()) return full;
        const AstNode* const parentp = nodep->backp();
        if (const AstCCast* const castp = VN_CAST(parentp, CCast)) {
            return neededMaskOf(castp, rootp) & full;
        }
        if (const AstAnd* const andp = VN_CAST(parentp, And)) {
            uint64_t m = neededMaskOf(andp, rootp) & full;
            const AstNodeExpr* const otherp
                = (andp->lhsp() == nodep) ? andp->rhsp() : andp->lhsp();
            if (const AstConst* const cp = VN_CAST(otherp, Const)) {
                if (cp->width() <= 64) m &= cp->toUQuad();
            }
            return m;
        }
        if (VN_IS(parentp, Or) || VN_IS(parentp, Xor)) {
            return neededMaskOf(parentp, rootp) & full;
        }
        if (const AstCond* const condp = VN_CAST(parentp, Cond)) {
            if (condp->thenp() == nodep || condp->elsep() == nodep) {
                return neededMaskOf(condp, rootp) & full;
            }
            return full;
        }
        if (const AstShiftL* const shlp = VN_CAST(parentp, ShiftL)) {
            if (shlp->lhsp() == nodep) {
                if (const AstConst* const cp = VN_CAST(shlp->rhsp(), Const)) {
                    const uint32_t sh = cp->toUInt();
                    return (sh >= 64U) ? 0ULL : ((neededMaskOf(shlp, rootp) >> sh) & full);
                }
            }
            return full;
        }
        if (const AstShiftR* const shrp = VN_CAST(parentp, ShiftR)) {
            if (shrp->lhsp() == nodep) {
                if (const AstConst* const cp = VN_CAST(shrp->rhsp(), Const)) {
                    const uint32_t sh = cp->toUInt();
                    return (sh >= 64U) ? 0ULL : ((neededMaskOf(shrp, rootp) << sh) & full);
                }
            }
            return full;
        }
        return full;
    }

    static AstNodeExpr* makeZeroForExpr(AstNodeExpr* exprp) {
        AstConst* const zp = new AstConst{exprp->fileline(), AstConst::WidthedValue{},
                                          std::max(1, exprp->width()), 0};
        zp->dtypeFrom(exprp);
        return zp;
    }

    static AstNodeExpr* cloneProjected(AstNodeExpr* exprp, uint64_t neededMask) {
        if (!exprp || exprp->width() > 64) return exprp->cloneTree(false);
        const uint64_t full = fullMaskForWidth(exprp->width());
        neededMask &= full;
        if (neededMask == 0ULL) return makeZeroForExpr(exprp);
        if ((maxNonZeroBits(exprp) & neededMask) == 0ULL) return makeZeroForExpr(exprp);
        if (AstCCast* const castp = VN_CAST(exprp, CCast)) {
            AstNodeExpr* const subp = cloneProjected(castp->lhsp(), neededMask);
            if (VN_IS(subp, Const) && VN_AS(subp, Const)->isZero()) {
                VL_DO_DANGLING(subp->deleteTree(), subp);
                nonZeroBitsCache().clear();
                return makeZeroForExpr(exprp);
            }
            AstCCast* const res = new AstCCast{castp->fileline(), subp, castp};
            res->dtypeFrom(exprp);
            return res;
        }
        if (AstAnd* const andp = VN_CAST(exprp, And)) {
            AstConst* cp = VN_CAST(andp->lhsp(), Const);
            AstNodeExpr* otherp = andp->rhsp();
            if (!cp) {
                cp = VN_CAST(andp->rhsp(), Const);
                otherp = andp->lhsp();
            }
            if (cp && cp->width() <= 64) {
                const uint64_t cmask = cp->toUQuad() & full;
                const uint64_t effMask = neededMask & cmask;
                if (effMask == 0ULL) return makeZeroForExpr(exprp);
                AstNodeExpr* const subp = cloneProjected(otherp, effMask);
                if (VN_IS(subp, Const) && VN_AS(subp, Const)->isZero()) {
                    VL_DO_DANGLING(subp->deleteTree(), subp);
                    nonZeroBitsCache().clear();
                    return makeZeroForExpr(exprp);
                }
                if ((maxNonZeroBits(subp) & ~effMask) == 0ULL) {
                    subp->dtypeFrom(exprp);
                    return subp;
                }
                V3Number maskNum{andp, std::max(1, exprp->width())};
                maskNum.setQuad(effMask);
                AstConst* const maskConstp = new AstConst{andp->fileline(), maskNum};
                maskConstp->dtypeFrom(exprp);
                AstAnd* const res = new AstAnd{andp->fileline(), maskConstp, subp};
                res->dtypeFrom(exprp);
                return res;
            }
        }
        if (AstOr* const orp = VN_CAST(exprp, Or)) {
            const uint64_t lbits = maxNonZeroBits(orp->lhsp()) & neededMask;
            const uint64_t rbits = maxNonZeroBits(orp->rhsp()) & neededMask;
            if (lbits == 0ULL && rbits == 0ULL) return makeZeroForExpr(exprp);
            if (lbits == 0ULL) {
                AstNodeExpr* const rproj = cloneProjected(orp->rhsp(), rbits);
                rproj->dtypeFrom(exprp);
                return rproj;
            }
            if (rbits == 0ULL) {
                AstNodeExpr* const lproj = cloneProjected(orp->lhsp(), lbits);
                lproj->dtypeFrom(exprp);
                return lproj;
            }
            AstOr* const res = new AstOr{orp->fileline(), cloneProjected(orp->lhsp(), lbits),
                                         cloneProjected(orp->rhsp(), rbits)};
            res->dtypeFrom(exprp);
            return res;
        }
        if (AstCond* const condp = VN_CAST(exprp, Cond)) {
            AstNodeExpr* const thenp = cloneProjected(condp->thenp(), neededMask);
            AstNodeExpr* const elsep = cloneProjected(condp->elsep(), neededMask);
            if (thenp->sameTree(elsep)) {
                VL_DO_DANGLING(elsep->deleteTree(), elsep);
                nonZeroBitsCache().clear();
                thenp->dtypeFrom(exprp);
                return thenp;
            }
            AstCond* const res
                = new AstCond{condp->fileline(), condp->condp()->cloneTree(false), thenp, elsep};
            res->dtypeFrom(exprp);
            return res;
        }
        if (AstShiftL* const shlp = VN_CAST(exprp, ShiftL)) {
            if (const AstConst* const cp = VN_CAST(shlp->rhsp(), Const)) {
                const uint32_t sh = cp->toUInt();
                if (sh >= 64U || (neededMask >> sh) == 0ULL) return makeZeroForExpr(exprp);
                AstNodeExpr* const subp = cloneProjected(shlp->lhsp(), neededMask >> sh);
                if (VN_IS(subp, Const) && VN_AS(subp, Const)->isZero()) {
                    VL_DO_DANGLING(subp->deleteTree(), subp);
                    nonZeroBitsCache().clear();
                    return makeZeroForExpr(exprp);
                }
                AstShiftL* const res
                    = new AstShiftL{shlp->fileline(), subp, shlp->rhsp()->cloneTree(false)};
                res->dtypeFrom(exprp);
                return res;
            }
        }
        if (AstShiftR* const shrp = VN_CAST(exprp, ShiftR)) {
            if (const AstConst* const cp = VN_CAST(shrp->rhsp(), Const)) {
                const uint32_t sh = cp->toUInt();
                const uint64_t lfull = fullMaskForWidth(shrp->lhsp()->width());
                if (sh >= 64U || ((neededMask << sh) & lfull) == 0ULL) return makeZeroForExpr(exprp);
                AstNodeExpr* const subp = cloneProjected(shrp->lhsp(), (neededMask << sh) & lfull);
                if (VN_IS(subp, Const) && VN_AS(subp, Const)->isZero()) {
                    VL_DO_DANGLING(subp->deleteTree(), subp);
                    nonZeroBitsCache().clear();
                    return makeZeroForExpr(exprp);
                }
                AstShiftR* const res
                    = new AstShiftR{shrp->fileline(), subp, shrp->rhsp()->cloneTree(false)};
                res->dtypeFrom(exprp);
                return res;
            }
        }
        return exprp->cloneTree(false);
    }

    static void replaceMuxTargetReads(AstNodeExpr*& rootExprp, const AstVar* varp, int targetWord,
                                      AstNodeExpr* valp) {
        std::vector<AstNode*> matches;
        const bool isUnpackArr
            = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
        rootExprp->foreach([&](AstNode* nodep) {
            if (targetWord < 0) {
                if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
                    if (refp->varp() == varp && refp->access().isReadOrRW()) {
                        matches.push_back(refp);
                    }
                }
            } else if (isUnpackArr) {
                if (AstArraySel* const aselp = VN_CAST(nodep, ArraySel)) {
                    const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
                    const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
                    if (refp && refp->varp() == varp && refp->access().isReadOrRW() && idxp
                        && idxp->toSInt() == targetWord) {
                        matches.push_back(aselp);
                    }
                }
            } else {
                if (AstWordSel* const wselp = VN_CAST(nodep, WordSel)) {
                    const AstVarRef* const refp = VN_CAST(wselp->fromp(), VarRef);
                    const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
                    if (refp && refp->varp() == varp && refp->access().isReadOrRW() && idxp
                        && idxp->toSInt() == targetWord) {
                        matches.push_back(wselp);
                    }
                }
            }
        });
        for (AstNode* const matchp : matches) {
            const bool isRoot = (matchp == rootExprp);
            const uint64_t neededMask = neededMaskOf(matchp, rootExprp);
            nonZeroBitsCache().clear();
            AstNodeExpr* const clonep = cloneProjected(valp, neededMask);
            if (isRoot && !matchp->backp()) {
                VL_DO_DANGLING(matchp->deleteTree(), matchp);
            } else {
                matchp->replaceWith(clonep);
                VL_DO_DANGLING(matchp->deleteTree(), matchp);
            }
            if (isRoot) rootExprp = clonep;
        }
        if (!matches.empty() && rootExprp && rootExprp->width() <= 64) {
            nonZeroBitsCache().clear();
            AstNodeExpr* const simp = cloneProjected(rootExprp, ~0ULL);
            if (!rootExprp->backp()) {
                VL_DO_DANGLING(rootExprp->deleteTree(), rootExprp);
                rootExprp = simp;
            } else {
                rootExprp->replaceWith(simp);
                VL_DO_DANGLING(rootExprp->deleteTree(), rootExprp);
                rootExprp = simp;
            }
        }
        nonZeroBitsCache().clear();
    }

    static AstNodeExpr* skipCCasts(AstNodeExpr* exprp) {
        while (AstCCast* const cp = VN_CAST(exprp, CCast)) exprp = cp->lhsp();
        return exprp;
    }

    static bool matchSliceRmwTargetAnd(AstNodeExpr* exprp, const AstVar* varp,
                                       int targetWord, uint64_t fullMask, uint64_t& keepMaskOut) {
        AstAnd* const andp = VN_CAST(skipCCasts(exprp), And);
        if (!andp) return false;
        AstNodeExpr* const lp = skipCCasts(andp->lhsp());
        AstNodeExpr* const rp = skipCCasts(andp->rhsp());
        if (const AstConst* const cp = VN_CAST(lp, Const)) {
            if (cp->width() <= 64 && matchMuxTargetLhs(rp, varp, targetWord)) {
                keepMaskOut = cp->toUQuad() & fullMask;
                return true;
            }
        }
        if (const AstConst* const cp = VN_CAST(rp, Const)) {
            if (cp->width() <= 64 && matchMuxTargetLhs(lp, varp, targetWord)) {
                keepMaskOut = cp->toUQuad() & fullMask;
                return true;
            }
        }
        return false;
    }

    static int countAstNodesBounded(const AstNode* nodep, int limit) {
        if (!nodep || limit <= 0) return 0;
        int count = 0;
        for (const AstNode* p = nodep; p; p = p->nextp()) {
            ++count;
            if (count >= limit) return count;
            count += countAstNodesBounded(p->op1p(), limit - count);
            if (count >= limit) return count;
            count += countAstNodesBounded(p->op2p(), limit - count);
            if (count >= limit) return count;
            count += countAstNodesBounded(p->op3p(), limit - count);
            if (count >= limit) return count;
            count += countAstNodesBounded(p->op4p(), limit - count);
            if (count >= limit) return count;
        }
        return count;
    }

    static bool tryMatchSliceRmw(AstNodeExpr* rawRhsp, const AstVar* varp, int targetWord,
                                 uint64_t fullMask, uint64_t& keepMaskOut,
                                 AstNodeExpr*& sliceRhspOut) {
        nonZeroBitsCache().clear();
        if (matchSliceRmwTargetAnd(rawRhsp, varp, targetWord, fullMask, keepMaskOut)) {
            sliceRhspOut = nullptr;
            return true;
        }
        AstOr* const orp = VN_CAST(skipCCasts(rawRhsp), Or);
        if (!orp) return false;
        if (matchSliceRmwTargetAnd(orp->lhsp(), varp, targetWord, fullMask, keepMaskOut)
            && (maxNonZeroBits(orp->rhsp()) & keepMaskOut) == 0ULL) {
            sliceRhspOut = orp->rhsp();
            return true;
        }
        if (matchSliceRmwTargetAnd(orp->rhsp(), varp, targetWord, fullMask, keepMaskOut)
            && (maxNonZeroBits(orp->lhsp()) & keepMaskOut) == 0ULL) {
            sliceRhspOut = orp->lhsp();
            return true;
        }
        return false;
    }

    static AstNodeExpr* projectAndMask(AstNodeExpr* exprp, uint64_t mask) {
        nonZeroBitsCache().clear();
        AstNodeExpr* const projp = cloneProjected(exprp, mask);
        const uint64_t full = fullMaskForWidth(projp->width());
        mask &= full;
        nonZeroBitsCache().clear();
        if ((maxNonZeroBits(projp) & ~mask) == 0ULL) return projp;
        V3Number maskNum{projp, std::max(1, projp->width())};
        maskNum.setQuad(mask);
        AstConst* const maskConstp = new AstConst{projp->fileline(), maskNum};
        maskConstp->dtypeFrom(projp);
        AstAnd* const andp = new AstAnd{projp->fileline(), maskConstp, projp};
        andp->dtypeFrom(projp);
        return andp;
    }

    static AstNodeExpr* pruneToMaskInPlace(AstNodeExpr* exprp, uint64_t keepMask) {
        AstNodeExpr* const res = projectAndMask(exprp, keepMask);
        VL_DO_DANGLING(exprp->deleteTree(), exprp);
        nonZeroBitsCache().clear();
        return res;
    }

    void muxScanStmtList(AstNode* headp, const AstVar* varp, AstNodeExpr* guardp,
                         AstNode* inheritedTopp, int condRefSeq, MuxScan& scan,
                         int targetWord = -1) {
        if (!headp || !scan.ok) return;
        if (scan.ordp && scan.ordp->valid) {
            const auto listIt = scan.ordp->listIdOf.find(headp);
            if (listIt != scan.ordp->listIdOf.end()) {
                const auto varIt = scan.ordp->varStmts.find(varp);
                if (varIt == scan.ordp->varStmts.end()) return;
                const int targetListId = listIt->second;
                std::vector<AstNode*> listStmts;
                for (AstNode* const s : varIt->second) {
                    const auto sListIt = scan.ordp->listIdOf.find(s);
                    if (sListIt != scan.ordp->listIdOf.end() && sListIt->second == targetListId) {
                        listStmts.push_back(s);
                    }
                }
                if (listStmts.size() > 1) {
                    std::sort(listStmts.begin(), listStmts.end(),
                              [&](const AstNode* a, const AstNode* b) {
                                  return scan.ordp->seqOf.at(a) < scan.ordp->seqOf.at(b);
                              });
                }
                for (AstNode* const stmtp : listStmts) {
                    if (!scan.ok) break;
                    muxScanStmt(stmtp, varp, guardp, inheritedTopp ? inheritedTopp : stmtp,
                                /*topLevel:*/ inheritedTopp == nullptr, condRefSeq, scan,
                                targetWord);
                }
                return;
            }
        }
        for (AstNode* stmtp = headp; stmtp && scan.ok; stmtp = stmtp->nextp()) {
            muxScanStmt(stmtp, varp, guardp, inheritedTopp ? inheritedTopp : stmtp,
                        /*topLevel:*/ inheritedTopp == nullptr, condRefSeq, scan, targetWord);
        }
    }

    void muxScanStmt(AstNode* stmtp, const AstVar* varp, AstNodeExpr* guardp, AstNode* topp,
                     bool topLevel, int condRefSeq, MuxScan& scan, int targetWord = -1) {
        if (!scan.ok) return;
        if (scan.ordp && scan.ordp->valid) {
            const auto vit = scan.ordp->varStmtSet.find(varp);
            if (vit == scan.ordp->varStmtSet.end() || !vit->second.count(stmtp)) return;
        } else if (!stmtp->exists([&](const AstVarRef* refp) { return refp->varp() == varp; })) {
            return;
        }
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            // A purely Verilator-internal scheduling condition stays transparent, exactly
            // as visitStmt() makes it - no harness can supply a value for
            // __VnbaExecute/__VnbaTriggered, so folding one into an arm's condition would
            // produce a guard nothing could ever satisfy.
            const bool sched = isSchedulingCond(ifp->condp());
            if (!scan.regReadsAreCrossCycle
                && exprReadsMuxTarget(ifp->condp(), varp, targetWord)) {
                // The variable steers a decision. Recorded as an ordinary read so the
                // position check below decides, rather than declining outright: a guard that
                // reads the variable AFTER every write to it is completely fine, and that is
                // how picorv32's own 'set_mem_do_rinst'/'set_mem_do_rdata'/
                // 'set_mem_do_wdata' flags are consumed ('if (set_mem_do_rinst)
                // mem_do_rinst <= 1;', the last statements of the block). Declining on sight
                // left all three on the last-write-wins path for no reason.
                // The read happens where the 'if' is, not where its body is.
                const auto seqIt = scan.ordp->seqOf.find(ifp);
                scan.readSeqs.push_back(seqIt != scan.ordp->seqOf.end() ? seqIt->second : 0);
                scan.readStmts.push_back(ifp);
            }
            AstNode* const innerTopp = topLevel && sched ? nullptr : topp;
            // Where this level's condition is evaluated, if it reads anything that could be
            // rewritten later. Only the OUTERMOST such level matters (hence std::min): the
            // whole conjunction is hoisted to the insertion point together, so the earliest
            // contributing evaluation point is the one to measure against.
            int innerCondRef = condRefSeq;
            if (!sched) {
                bool readsNonReg = false;
                ifp->condp()->foreach([&](const AstVarRef* refp) {
                    if (!refp->access().isReadOrRW()) return;
                    if (refp->varp()->btrsimClockedState()) return;
                    if (m_dynamicArrayVars.count(refp->varp())) return;
                    readsNonReg = true;
                });
                if (readsNonReg) {
                    const auto it = scan.ordp->seqOf.find(ifp);
                    if (it != scan.ordp->seqOf.end()) {
                        innerCondRef = std::min(innerCondRef, it->second);
                    }
                }
            }
            if (ifp->thensp()) {
                AstNodeExpr* const thenGuardp
                    = sched ? guardp : muxAndGuard(guardp, ifp->condp(), false);
                muxScanStmtList(ifp->thensp(), varp, thenGuardp, innerTopp, innerCondRef, scan,
                                targetWord);
                if (!sched && thenGuardp) VL_DO_DANGLING(thenGuardp->deleteTree(), thenGuardp);
            }
            if (ifp->elsesp()) {
                AstNodeExpr* const elseGuardp
                    = sched ? guardp : muxAndGuard(guardp, ifp->condp(), true);
                muxScanStmtList(ifp->elsesp(), varp, elseGuardp, innerTopp, innerCondRef, scan,
                                targetWord);
                if (!sched && elseGuardp) VL_DO_DANGLING(elseGuardp->deleteTree(), elseGuardp);
            }
            return;
        }
        if (VN_IS(stmtp, Loop)) {
            // A write inside a loop can execute more than once, with a different value
            // each time; the subtree was already confirmed above to mention the variable.
            scan.fail();
            return;
        }
        if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            if (!isInlinedTriggerSchedScope(scopep)) {
                muxScanStmtList(scopep->stmtsp(), varp, guardp, topLevel ? nullptr : topp,
                                condRefSeq, scan, targetWord);
            }
            return;
        }
        if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
            muxScanStmtList(jumpp->stmtsp(), varp, guardp, topLevel ? nullptr : topp,
                            condRefSeq, scan, targetWord);
            return;
        }
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        AstVarRef* const lhsRefp = assignp ? VN_CAST(assignp->lhsp(), VarRef) : nullptr;
        const bool writesKey = assignp && matchMuxTargetLhs(assignp->lhsp(), varp, targetWord);
        if (writesKey) {
            MuxWrite w;
            w.stmtp = assignp;
            w.condp = guardp ? guardp->cloneTree(false) : nullptr;
            w.topp = topp;
            // Whether this arm's value depends on the variable's own value. Legal to fold
            // only for a non-blocking write or an initialized blocking RMW - see foldSequentialMux().
            w.selfRead = exprReadsMuxTarget(assignp->rhsp(), varp, targetWord);
            w.condRefSeq = condRefSeq;
            scan.writes.push_back(w);
            return;
        }
        // In per-word / per-element mode (targetWord >= 0), a write to a DIFFERENT word or element
        // of 'varp' is not a competing partial write on 'targetWord'; only check whether its RHS reads 'targetWord'.
        if (targetWord >= 0 && assignp) {
            const AstVarRef* wrefp = nullptr;
            const AstConst* idxp = nullptr;
            if (const AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel)) {
                wrefp = VN_CAST(wselp->fromp(), VarRef);
                idxp = VN_CAST(wselp->bitp(), Const);
            } else if (const AstArraySel* const aselp = VN_CAST(assignp->lhsp(), ArraySel)) {
                wrefp = VN_CAST(aselp->fromp(), VarRef);
                idxp = VN_CAST(aselp->bitp(), Const);
            }
            if (wrefp && wrefp->varp() == varp && idxp && idxp->toSInt() != targetWord) {
                if (exprReadsMuxTarget(assignp->rhsp(), varp, targetWord)) {
                    const auto it = scan.ordp->seqOf.find(stmtp);
                    scan.readSeqs.push_back(it != scan.ordp->seqOf.end() ? it->second : 0);
                    scan.readStmts.push_back(stmtp);
                }
                return;
            }
        }
        // A write through a shape this pass does not model - a bit/part-select LHS - is
        // recorded as such; anything else mentioning the variable is a read of it.
        if (lhsRefp && lhsRefp->varp() == varp) {
            scan.partialWriteTops.push_back(topp);
        } else if (assignp && VN_IS(assignp->lhsp(), Sel)
                   && VN_IS(VN_AS(assignp->lhsp(), Sel)->fromp(), VarRef)
                   && VN_AS(VN_AS(assignp->lhsp(), Sel)->fromp(), VarRef)->varp() == varp) {
            scan.partialWriteTops.push_back(topp);
        } else if (exprReadsMuxTarget(stmtp, varp, targetWord)) {
            const auto it = scan.ordp->seqOf.find(stmtp);
            scan.readSeqs.push_back(it != scan.ordp->seqOf.end() ? it->second : 0);
            scan.readStmts.push_back(stmtp);
        }
    }

    // Pre-order (execution-order) numbering of every statement in one function body,
    // recording where each non-register variable is written. 'subtreeEnd' is the last
    // position inside a statement, which is what "just after this statement" means for the
    // mux's own insertion point.
    void muxOrderWalk(AstNode* headp, MuxOrder& ord, AstNode* parentp = nullptr) {
        if (!headp) return;
        const int listId = ++ord.numLists;
        for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
            ord.maxSeq += 1024;
            const int seq = ord.maxSeq;
            ord.seqOf[stmtp] = seq;
            ord.listIdOf[stmtp] = listId;
            ord.parentOf[stmtp] = parentp;
            if (AstIf* const ifp = VN_CAST(stmtp, If)) {
                ifp->condp()->foreach([&](const AstVarRef* refp) {
                    ord.addStmtForVar(refp->varp(), ifp);
                });
                muxOrderWalk(ifp->thensp(), ord, ifp);
                muxOrderWalk(ifp->elsesp(), ord, ifp);
            } else if (AstLoop* const loopp = VN_CAST(stmtp, Loop)) {
                loopp->foreach([&](const AstVarRef* refp) {
                    ord.addStmtForVar(refp->varp(), loopp);
                });
                muxOrderWalk(loopp->stmtsp(), ord, loopp);
            } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
                muxOrderWalk(scopep->stmtsp(), ord, scopep);
            } else if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
                muxOrderWalk(jumpp->stmtsp(), ord, jumpp);
            } else if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
                muxOrderWalk(blockp->stmtsp(), ord, blockp);
            } else {
                stmtp->foreach([&](const AstVarRef* refp) {
                    const AstVar* const wvarp = refp->varp();
                    ord.addStmtForVar(wvarp, stmtp);
                    if (!refp->access().isWriteOrRW()) return;
                    if (wvarp->btrsimClockedState() || m_dynamicArrayVars.count(wvarp)) return;
                    ord.writeSeqs[wvarp].push_back({seq, stmtp});
                });
            }
            ord.subtreeEnd[stmtp] = ord.maxSeq;
        }
        if (!parentp) ord.valid = true;
    }

    // Parent of 'nodep' in the AST. backp() points at the parent only for the FIRST element
    // of a statement list and at the previous sibling for every other one, so the walk has to
    // go to the list head first - the same correction siblingListHeadOf() exists for, and the
    // same trap this file has already been bitten by once (readOutsideGuard()'s comment).
    static AstNode* muxParentOf(AstNode* nodep) {
        AstNode* const headp = siblingListHeadOf(nodep);
        return headp->backp();
    }

    // Can these two statements both execute in one pass through the enclosing block?
    //
    // False exactly when some enclosing AstIf has one of them under its 'then' branch and the
    // other under its 'else' branch - a purely structural test, no reasoning about condition
    // values, so it cannot be fooled by an expression it does not understand. That is enough
    // for the shape that matters: Verilator lowers a 'case'/'casez' over mutually exclusive
    // patterns into exactly such an if/else-if chain, and each arm becomes the 'else' subtree
    // of the arm before it.
    //
    // Deliberately conservative in the other direction - two arms of a 'case' that Verilator
    // lowered to something other than an if/else chain, or two branches made exclusive only by
    // their conditions' arithmetic, both answer "true" (may coexist) and simply keep whatever
    // restriction the caller was applying.
    static bool mutuallyExclusiveStmts(AstNode* ap, AstNode* bp,
                                       const MuxOrder* ordp = nullptr) {
        if (ap == bp) return false;
        const auto inBranch = [&](AstNode* np, const AstIf* ifp, bool& isThenOut) -> bool {
            if (ordp && ordp->valid) {
                if (ifp->thensp() && ordp->sameList(np, ifp->thensp())) {
                    isThenOut = true;
                    return true;
                }
                if (ifp->elsesp() && ordp->sameList(np, ifp->elsesp())) {
                    isThenOut = false;
                    return true;
                }
                return false;
            }
            const AstNode* const headp = siblingListHeadOf(np);
            if (headp == ifp->thensp()) {
                isThenOut = true;
                return true;
            }
            if (headp == ifp->elsesp()) {
                isThenOut = false;
                return true;
            }
            return false;
        };
        std::unordered_map<const AstNode*, bool> aBranch;
        for (AstNode* np = ap; np;) {
            AstNode* const parentp = ordp ? ordp->getParent(np) : muxParentOf(np);
            if (!parentp) break;
            if (const AstIf* const ifp = VN_CAST(parentp, If)) {
                bool isThen = false;
                if (inBranch(np, ifp, isThen)) aBranch[ifp] = isThen;
            }
            np = parentp;
        }
        if (aBranch.empty()) return false;
        for (AstNode* np = bp; np;) {
            AstNode* const parentp = ordp ? ordp->getParent(np) : muxParentOf(np);
            if (!parentp) break;
            if (const AstIf* const ifp = VN_CAST(parentp, If)) {
                const auto it = aBranch.find(ifp);
                if (it != aBranch.end()) {
                    bool isThen = false;
                    if (inBranch(np, ifp, isThen) && isThen != it->second) return true;
                }
            }
            np = parentp;
        }
        return false;
    }

    // Is any non-register variable that 'exprp' reads rewritten strictly after 'refSeq' and
    // at or before 'insertionSeq'? That window is exactly "between where this expression is
    // evaluated today and where the folded mux will evaluate it".
    //
    // This replaced a coarser check that asked the same question at whole-top-level-statement
    // granularity, which is why it exists: picorv32's 'reg_next_pc' reads 'current_pc' in
    // four of its arms, and 'current_pc' is written three times in the SAME enclosing
    // if/else - but all three writes precede every arm that reads it (picorv32.v:1495/1500/
    // 1507 vs arms at 1527/1552/1560/1569), so there is no hazard at all. The coarse check
    // could not see that and declined the PC chain, which is the one variable a CPU cannot
    // afford to have wrong.
    const AstVar* muxRewrittenInWindow(const MuxScan& scan, AstNode* exprp, int refSeq,
                                       int insertionSeq, AstNode* readerStmtp = nullptr,
                                       const AstVar* selfVarp = nullptr) {
        const AstVar* foundp = nullptr;
        exprp->foreach([&](const AstVarRef* refp) {
            if (foundp) return;
            if (!refp->access().isReadOrRW()) return;
            const AstVar* const rvarp = refp->varp();
            if (rvarp == selfVarp) return;
            if (rvarp->btrsimClockedState() || m_dynamicArrayVars.count(rvarp)) return;
            const auto it = scan.ordp->writeSeqs.find(rvarp);
            if (it == scan.ordp->writeSeqs.end()) return;
            for (const MuxOrder::Write& w : it->second) {
                if (w.seq <= refSeq || w.seq > insertionSeq) continue;
                // A rewrite the reading arm can never coexist with is not a hazard. Both
                // sitting in different branches of one if/else chain is exactly that, and it
                // is the common case in real RTL: a 'casez' over mutually exclusive patterns
                // where each arm computes a shared temporary and then reduces it. spimemio_xfer
                // is the design that needs it - every arm assigns 'next_count' and then reads
                // it back in 'next_fetch = (next_count == 0)', so arm k's read is "rewritten"
                // by arms k+1.. which cannot have run when arm k's guard held.
                if (readerStmtp && mutuallyExclusiveStmts(readerStmtp, w.stmtp, scan.ordp)) continue;
                foundp = rvarp;
                return;
            }
        });
        return foundp;
    }

    // Whether every value and every path condition the folded mux would evaluate reads
    // only clocked-state registers (or nothing at all - constants). When that holds, the
    // variable's phase-final value is f(this phase's register commits), so the stale value
    // an EARLIER read in the same phase observes (Verilator's one-eval-stale carry: the
    // C++ variable still holds what the END of the previous eval computed from the
    // registers as committed then = the current pre-edge state) is bit-identical to what
    // the folded mux's own task computes the same cycle, whose register reads resolve
    // cross-cycle to exactly those pre-edge values. Read position is then irrelevant, and
    // the early read may bind same-cycle to the fold. Anything else in an arm - a primary
    // input, another comb temp, a dynamic-array element - breaks the identity: the stale
    // value then carries the PREVIOUS cycle's input mixed with this cycle's registers,
    // which no single ButterSim edge reproduces (tests/readbeforewrite/readbeforewrite.v's variable is the
    // proven counterexample; tests/stalecomb/stalecomb.v is the qualifying one, isolating
    // picorv32's ENABLE_MUL/ENABLE_DIV 'pcpi_int_wr'/'pcpi_int_rd' selector, whose arms
    // read only the PCPI units' output registers).
    // 'offenderp' receives the first read that is NOT a function of clocked state, so the
    // decline message can name it. Without that the message says only "an arm reads
    // non-register state", which on picorv32's own current_pc (four arms, a dozen reads
    // between them) is not a diagnosis - it took a separate instrumented build to find which
    // read was responsible, twice.
    bool muxArmsReadOnlyClockedState(const MuxScan& scan, AstNode* bodyHeadp,
                                      const AstVar* selfVarp = nullptr,
                                      const AstVar** offenderp = nullptr) {
        bool hasUncondBefore = false;
        for (const MuxWrite& w : scan.writes) {
            if (!w.condp && w.selfRead && selfVarp && !selfVarp->btrsimClockedState()
                && (VN_IS(w.stmtp->rhsp(), And) || VN_IS(w.stmtp->rhsp(), Or))) {
                hasUncondBefore = true;
            }
            AstNode* const checks[] = {w.stmtp->rhsp(), w.condp};
            for (AstNode* const checkp : checks) {
                if (!checkp) continue;
                const AstVar* badp = nullptr;
                checkp->foreach([&](const AstVarRef* refp) {
                    if (badp || !refp->access().isReadOrRW()) return;
                    if (selfVarp && refp->varp() == selfVarp && hasUncondBefore
                        && checkp == w.stmtp->rhsp()) {
                        return;
                    }
                    int refWord = -1;
                    if (const AstWordSel* const wsp = VN_CAST(refp->backp(), WordSel)) {
                        if (wsp->fromp() == refp) {
                            if (const AstConst* const cp = VN_CAST(wsp->bitp(), Const)) {
                                refWord = cp->toSInt();
                            }
                        }
                    } else if (const AstArraySel* const asp = VN_CAST(refp->backp(), ArraySel)) {
                        if (asp->fromp() == refp) {
                            if (const AstConst* const cp = VN_CAST(asp->bitp(), Const)) {
                                refWord = cp->toSInt();
                            }
                        }
                    }
                    if (!muxValueIsPureClockedFunction(bodyHeadp, refp->varp(), 0, refWord)) {
                        badp = refp->varp();
                    }
                });
                if (badp) {
                    if (offenderp) *offenderp = badp;
                    return false;
                }
            }
            if (!w.condp && !w.selfRead) hasUncondBefore = true;
        }
        return true;
    }

    bool muxValueIsPureClockedFunction(AstNode* bodyHeadp, const AstVar* varp, int depth,
                                       int reqWord = -1) {
        if (varp->btrsimClockedState()) return true;
        if (m_dynamicArrayVars.count(varp)) return false;
        const bool isUnpacked
            = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
        if (isUnpacked && reqWord < 0) return false;
        const int scanWord
            = (reqWord >= 0) ? reqWord : ((edgeBitWidth(varp) > 64) ? 0 : -1);
        const auto memoKey = std::make_pair(varp, scanWord);
        const auto memoIt = m_muxPureMemo.find(memoKey);
        if (memoIt != m_muxPureMemo.end()) return memoIt->second;
        static const int kMaxDepth = 8;
        if (depth >= kMaxDepth) return false;
        if (m_muxPureOrdp && !m_muxPureOrdp->writeSeqs.count(varp)) {
            m_muxPureMemo[memoKey] = false;
            return false;
        }
        if (!m_muxPureVisiting.insert(memoKey).second) return false;  // self-referential
        MuxScan sub;
        sub.ordp = m_muxPureOrdp;
        sub.regReadsAreCrossCycle = false;
        muxScanStmtList(bodyHeadp, varp, nullptr, nullptr, INT_MAX, sub, scanWord);
        bool pure = sub.ok && !sub.writes.empty();
        bool hasUncondBefore = false;
        for (const MuxWrite& w : sub.writes) {
            if (!pure) break;
            if (!w.condp && w.selfRead && !varp->btrsimClockedState()
                && (VN_IS(w.stmtp->rhsp(), And) || VN_IS(w.stmtp->rhsp(), Or))) {
                hasUncondBefore = true;
            }
            AstNode* const checks[] = {w.stmtp->rhsp(), w.condp};
            for (AstNode* const checkp : checks) {
                if (!checkp || !pure) continue;
                checkp->foreach([&](const AstVarRef* refp) {
                    if (!pure || !refp->access().isReadOrRW()) return;
                    if (refp->varp() == varp && hasUncondBefore && checkp == w.stmtp->rhsp()) {
                        return;
                    }
                    int subWord = -1;
                    if (const AstWordSel* const wsp = VN_CAST(refp->backp(), WordSel)) {
                        if (wsp->fromp() == refp) {
                            if (const AstConst* const cp = VN_CAST(wsp->bitp(), Const)) {
                                subWord = cp->toSInt();
                            }
                        }
                    } else if (const AstArraySel* const asp = VN_CAST(refp->backp(), ArraySel)) {
                        if (asp->fromp() == refp) {
                            if (const AstConst* const cp = VN_CAST(asp->bitp(), Const)) {
                                subWord = cp->toSInt();
                            }
                        }
                    }
                    const std::string& rname = refp->varp()->name();
                    const int nextDepth
                        = (refp->varp() == varp
                           || rname.find("__Vtemp_muxstep_") != std::string::npos
                           || rname.find("__btrsim_ssa_") != std::string::npos)
                              ? depth
                              : (depth + 1);
                    if (!muxValueIsPureClockedFunction(bodyHeadp, refp->varp(), nextDepth,
                                                       subWord)) {
                        pure = false;
                    }
                });
            }
            if (!w.condp && !w.selfRead) hasUncondBefore = true;
        }
        m_muxPureVisiting.erase(memoKey);
        m_muxPureMemo[memoKey] = pure;
        return pure;
    }
    // Scoped to one foldSequentialMux() call: folding a variable rewrites the body, so an
    // answer derived from the old one must not survive into the next candidate.
    std::map<std::pair<const AstVar*, int>, bool> m_muxPureMemo;
    std::set<std::pair<const AstVar*, int>> m_muxPureVisiting;
    const MuxOrder* m_muxPureOrdp = nullptr;

    // Emitted for the same reason synthesizeHoldMultiArmOverride() emits its own: when no
    // unconditional write covers the uncovered paths, the modeled value falls back to the
    // variable's previous one, which is only correct if the design's own arms really are
    // exhaustive (or really do intend a hold). That rests on the design, not on anything
    // provable here, so it is never resolved silently.
    void muxReportHold(const AstVar* varp, FileLine* flp, size_t arms) {
        std::cout << "- ButterSim Graph: '" << varp->prettyName() << "' (" << flp->ascii()
                  << ") is written from " << arms
                  << " conditional branches with no unconditional default - modeling the "
                     "uncovered case as a held (cross-cycle self-read) value, per its "
                     "design's own architectural exhaustiveness\n";
    }

    // Every decline path routes through here rather than a bare 'return false', so
    // '--debugi-V3BtrSimGraph 5' answers "why is this variable still last-write-wins?"
    // directly. That question came up on the very first design this pass was tried on
    // (tests/statemux/statemux.v's own state register silently stopped folding after an unrelated
    // eligibility gate was added), and reading it off a trace beat re-deriving it by hand.
    bool muxDecline(const AstVar* varp, const std::string& why) {
        UINFO(5, "sequential-mux: declined " << varp->prettyName() << " in " << m_muxScopeName
                  << " - " << why);
        return false;
    }
    std::string m_muxScopeName;  // function currently being folded, for muxDecline()
    MuxOrder m_muxScopeOrd;
    AstCFunc* m_muxScopeRootp = nullptr;

    // Returns true if 'varp's writes in this phase were folded into one mux statement.
    bool foldSequentialMux(AstCFunc* rootp, AstVar* varp, int targetWord = -1,
                           AstNode* sinkTargetTopp = nullptr, AstNode* sinkAfterStmtp = nullptr,
                           AstNode** outNewStmtpp = nullptr, AstNode** outLastToppp = nullptr) {
        m_muxScopeName = rootp->name();
        MuxOrder& ord = m_muxScopeOrd;
        if (m_muxScopeRootp != rootp || !ord.valid) {
            ord.clear();
            m_muxScopeRootp = rootp;
            muxOrderWalk(rootp->stmtsp(), ord);
            m_muxPureMemo.clear();
        }
        m_muxPureVisiting.clear();
        nonZeroBitsCache().clear();
        m_muxPureOrdp = &ord;
        MuxScan scan;
        scan.ordp = &ord;
        scan.regReadsAreCrossCycle = varp->btrsimClockedState();
        muxScanStmtList(rootp->stmtsp(), varp, nullptr, nullptr, INT_MAX, scan, targetWord);
        if (!scan.ok) return muxDecline(varp, "unmodelable statement shape");
        if (scan.writes.size() < 2) {
            const bool singleWideSink
                = scan.writes.size() == 1 && targetWord >= 0 && sinkTargetTopp
                  && !scan.writes.front().selfRead;
            const bool singleGuardedReg
                = scan.writes.size() == 1 && varp->btrsimClockedState()
                  && scan.writes.front().condp != nullptr;
            if (!singleWideSink && !singleGuardedReg) {
                return false;  // nothing to fold - not a decline
            }
        }

        const auto isTempOrFuncScratchVar = [](const AstVar* vp) {
            return vp && (vp->name().find("__Vfunc_") != std::string::npos
                          || vp->name().find("__Vtemp_") != std::string::npos);
        };
        const bool combScalarZeroInit = !varp->btrsimClockedState();
        bool hasUncondBefore = scan.regReadsAreCrossCycle || varp->isFuncLocal()
                               || isTempOrFuncScratchVar(varp);
        for (const MuxWrite& w : scan.writes) {
            if (w.selfRead && !(scan.regReadsAreCrossCycle && VN_IS(w.stmtp, AssignDly))) {
                if (!hasUncondBefore) {
                    if (combScalarZeroInit && !w.condp
                        && (VN_IS(w.stmtp->rhsp(), And) || VN_IS(w.stmtp->rhsp(), Or))) {
                        hasUncondBefore = true;
                        continue;
                    }
                    return muxDecline(varp, "blocking write whose value reads the variable itself");
                }
            }
            if (!w.condp && !w.selfRead) hasUncondBefore = true;
        }

        // One shared statement list for every arm's outermost condition-free ancestor.
        AstNode* const firstTopp = scan.writes.front().topp;
        for (const MuxWrite& w : scan.writes) {
            if (!ord.sameList(w.topp, firstTopp)) {
                return muxDecline(varp, "arms live in different statement lists");
            }
        }
        if (sinkTargetTopp && !ord.sameList(sinkTargetTopp, firstTopp)) {
            return muxDecline(varp, "sink target lives in a different statement list");
        }
        AstNode* const rawLastTopp = scan.writes.back().topp;
        AstNode* const lastTopp
            = (sinkTargetTopp && ord.isLater(rawLastTopp, sinkTargetTopp)) ? sinkTargetTopp
                                                                           : rawLastTopp;
        // The scan visits statements in execution order, so the last write's ancestor must
        // be at or after the first's. A violation would mean the walk and the sibling
        // chain disagree, which no design should produce - decline rather than trust it.
        if (firstTopp != lastTopp && !ord.isLater(firstTopp, lastTopp)) {
            return muxDecline(varp, "arm order disagrees with the sibling chain");
        }

        // A partial write must sit strictly after the insertion point, always - see
        // MuxScan::partialWriteTops. Deliberately stricter than the read rule below: a
        // part-select write BEFORE the arms is not safe either, because with no unconditional
        // arm the mux's fall-through is the variable's PREVIOUS-cycle value rather than the
        // partially-written one. No design has needed that case, so it stays declined.
        for (AstNode* partTopp : scan.partialWriteTops) {
            if (partTopp == lastTopp || !ord.sameList(partTopp, firstTopp)
                || !ord.isLater(lastTopp, partTopp)) {
                return muxDecline(varp, "part-select write at or before the insertion point");
            }
        }

        // Nothing an arm reads may be rewritten between where that arm evaluates it today
        // and where the folded mux will evaluate it - see muxRewrittenInWindow().
        const auto endIt = ord.subtreeEnd.find(lastTopp);
        const int insertionSeq = endIt != ord.subtreeEnd.end() ? endIt->second : ord.maxSeq;

        // Every read must sit strictly after the insertion point - unless every read of this
        // variable is cross-cycle anyway (MuxScan::regReadsAreCrossCycle), or the arms read
        // only clocked-state registers (muxArmsReadOnlyClockedState above, whose comment
        // carries the epoch identity that makes read position irrelevant in that case;
        // tests/stalecomb/stalecomb.v is the isolated regression, picorv32's ENABLE_MUL/ENABLE_DIV
        // 'pcpi_int_wr'/'pcpi_int_rd' the design that needed it - declining those left two
        // arm writes in the phase, and a same-phase read with more than one writer falls to
        // EXTERN, turning two INTERNAL signals into phantom primary inputs).
        //
        // Otherwise a read BEFORE the first arm is deliberately NOT excused as a
        // "same-phase forward reference" that m_pendingPhaseReads would resolve. That was
        // tried, and tests/readbeforewrite/readbeforewrite.v - a design built for exactly this question,
        // with values from a real reference simulation - rejected it: for a BLOCKING
        // variable whose arms read anything besides registers (its own read inputs), a read
        // at the top of an always block genuinely observes the value left at the end of the
        // PREVIOUS cycle - last cycle's INPUTS mixed in - not the value the same block
        // computes later. Wiring it to the folded writer makes it same-cycle and wrong.
        //
        // The one design that wants the opposite is picorv32's 'mem_rdata_word': its three
        // reads in '_nba_sequent__TOP__0' all precede the inlined 'always @*' block writing
        // it there, and they do want the settled combinational value, because the reads and
        // the writes come from DIFFERENT processes (V3Gate replicated the combinational block
        // into this function for a later consumer). Its arms read 'mem_rdata' - an EXTERN
        // input - so the registers-only relaxation above does not (and must not) cover it;
        // it is left to the existing detectors, which fold it in the '_stl' scope and resolve
        // the nba reads cross-phase. It is the leading suspect if 'lb'/'lh'/'lw' misbehave.
        std::vector<size_t> inlineReadIdxs;
        if (!scan.regReadsAreCrossCycle) {
            const auto firstIt = ord.seqOf.find(scan.writes.front().stmtp);
            const int firstWriteSeq = firstIt != ord.seqOf.end() ? firstIt->second : 0;
            // Classify every read occurring at or before insertionSeq: reads that execute
            // strictly after firstWriteSeq and before a non-mutually-exclusive later write
            // observe an intermediate mid-sequence value and must either inline an
            // unconditional initial write or decline mux folding; earlier reads set earlyRead.
            bool earlyRead = false;
            for (size_t ri = 0; ri < scan.readSeqs.size(); ++ri) {
                const int readSeq = scan.readSeqs[ri];
                if (readSeq > insertionSeq) continue;
                AstNode* const readStmtp = scan.readStmts[ri];
                // Check whether any non-exclusive write after readSeq overwrites this read.
                bool overwrittenAfter = false;
                if (readSeq > firstWriteSeq && readStmtp) {
                    if (sinkTargetTopp && readSeq <= insertionSeq) {
                        overwrittenAfter = true;
                    }
                    for (const MuxWrite& w : scan.writes) {
                        const auto wIt = ord.seqOf.find(w.stmtp);
                        if (wIt != ord.seqOf.end() && wIt->second > readSeq
                            && !mutuallyExclusiveStmts(readStmtp, w.stmtp, &ord)) {
                            overwrittenAfter = true;
                            // Non-exclusive later write overwrites the value seen here.
                        }
                    }
                }
                if (overwrittenAfter) {
                    bool hasUncondBeforeRead = false;
                    for (const MuxWrite& w : scan.writes) {
                        const auto wIt = ord.seqOf.find(w.stmtp);
                        if (wIt != ord.seqOf.end() && wIt->second < readSeq && !w.condp
                            && (!w.selfRead || combScalarZeroInit)) {
                            hasUncondBeforeRead = true;
                            break;
                        }
                    }
                    if (hasUncondBeforeRead
                        && !VN_IS(scan.writes.front().stmtp, AssignDly)
                        && (VN_IS(readStmtp, NodeAssign) || VN_IS(readStmtp, If))) {
                        inlineReadIdxs.push_back(ri);
                    } else {
                        return muxDecline(
                            varp, "variable is read between writes and later overwritten");
                    }
                } else {
                    earlyRead = true;
                }
            }
            const AstVar* offenderp = nullptr;
            if (earlyRead
                && !muxArmsReadOnlyClockedState(scan, rootp->stmtsp(), varp, &offenderp)) {
                return muxDecline(varp,
                                  "variable is read at or before the insertion point and an "
                                  "arm reads '"
                                      + (offenderp ? offenderp->prettyName() : "?")
                                      + "', which is not a function of clocked state");
            }
        }
        for (const MuxWrite& w : scan.writes) {
            const auto seqIt = ord.seqOf.find(w.stmtp);
            if (seqIt == ord.seqOf.end()) {
                return muxDecline(varp, "an arm was not reached by the order walk");
            }
            // The value is evaluated at the arm itself; the path condition, at the outermost
            // enclosing 'if' that reads anything rewritable.
            if (const AstVar* const clobberp = muxRewrittenInWindow(
                    scan, w.stmtp->rhsp(), seqIt->second, insertionSeq, w.stmtp, varp)) {
                return muxDecline(varp, "an arm's value reads '" + clobberp->prettyName()
                                            + "', which is rewritten before the mux's position");
            }
            if (w.condp) {
                for (AstNode* np = w.stmtp; np; np = ord.getParent(np)) {
                    const AstIf* const encIfp = VN_CAST(np, If);
                    if (!encIfp || isSchedulingCond(encIfp->condp())) continue;
                    const auto ifSeqIt = ord.seqOf.find(encIfp);
                    if (ifSeqIt == ord.seqOf.end()) continue;
                    if (const AstVar* const clobberp = muxRewrittenInWindow(
                            scan, encIfp->condp(), ifSeqIt->second, insertionSeq, w.stmtp, varp)) {
                        return muxDecline(varp, "an arm's guard reads '" + clobberp->prettyName()
                                                    + "', which is rewritten before the mux's "
                                                      "position");
                    }
                }
            }
        }

        // --- Build the priority mux, arms in execution order, later winning. ---------
        const bool isUnpackArr
            = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
        AstNodeExpr* valp = nullptr;
        bool sawUnconditional = false;
        size_t inlineCursor = 0;
        std::vector<std::pair<AstNode*, AstNodeExpr*>> pendingInlines;
        const int firstTopSeq
            = ord.seqOf.find(firstTopp) != ord.seqOf.end() ? ord.seqOf.find(firstTopp)->second : 0;
        std::vector<AstNodeAssign*> beforeFirstStepAssigns;
        std::vector<AstNodeAssign*> beforeNewStepAssigns;
        std::vector<AstVar*> stepVars;
        bool usedBeforeNewStep = false;
        const auto materializeValStep = [&](FileLine* fl, AstNodeDType* dtp, bool beforeFirst) {
            static int s_muxStepSeq = 0;
            AstVar* const stepVarp = new AstVar{
                fl, VVarType::MODULETEMP,
                varp->name() + "__Vtemp_muxstep_" + std::to_string(++s_muxStepSeq), dtp};
            v3Global.rootp()->topModulep()->addStmtsp(stepVarp);
            stepVars.push_back(stepVarp);
            AstAssign* const stepAssignp
                = new AstAssign{fl, new AstVarRef{fl, stepVarp, VAccess::WRITE}, valp};
            if (beforeFirst) {
                beforeFirstStepAssigns.push_back(stepAssignp);
            } else {
                beforeNewStepAssigns.push_back(stepAssignp);
                usedBeforeNewStep = true;
            }
            valp = new AstVarRef{fl, stepVarp, VAccess::READ};
        };
        const auto freePendingInlines = [&]() {
            for (auto& p : pendingInlines) VL_DO_DANGLING(p.second->deleteTree(), p.second);
            for (AstNodeAssign* sa : beforeFirstStepAssigns) VL_DO_DANGLING(sa->deleteTree(), sa);
            for (AstNodeAssign* sa : beforeNewStepAssigns) VL_DO_DANGLING(sa->deleteTree(), sa);
            for (AstVar* sv : stepVars) VL_DO_DANGLING(sv->unlinkFrBack()->deleteTree(), sv);
        };
        const auto canMaterializeStep = [&]() {
            if (targetWord < 0 || isUnpackArr || scan.regReadsAreCrossCycle) return true;
            return !valp->exists([&](const AstVarRef* r) { return r->varp() == varp; });
        };
        for (const MuxWrite& w : scan.writes) {
            const int wSeq = ord.seqOf.find(w.stmtp)->second;
            if (valp && canMaterializeStep()
                && (sawUnconditional || scan.regReadsAreCrossCycle) && !usedBeforeNewStep
                && inlineCursor < inlineReadIdxs.size()
                && scan.readSeqs[inlineReadIdxs[inlineCursor]] < wSeq
                && countAstNodesBounded(valp, 16) >= 16
                && !muxRewrittenInWindow(scan, valp, firstTopSeq - 1, insertionSeq, nullptr, varp)) {
                materializeValStep(w.stmtp->fileline(), w.stmtp->lhsp()->dtypep(), true);
            }
            while (inlineCursor < inlineReadIdxs.size()
                   && scan.readSeqs[inlineReadIdxs[inlineCursor]] < wSeq) {
                AstNode* const rstmtp = scan.readStmts[inlineReadIdxs[inlineCursor++]];
                pendingInlines.push_back({rstmtp, valp->cloneTree(false)});
            }
            const bool isClockedDly = scan.regReadsAreCrossCycle && VN_IS(w.stmtp, AssignDly);
            const int wWidth = std::max(1, w.stmtp->lhsp()->width());
            const uint64_t fullMask = fullMaskForWidth(wWidth);
            uint64_t keepMask = 0ULL;
            AstNodeExpr* sliceRhsp = nullptr;
            if (w.selfRead && !isClockedDly && wWidth <= 64
                && (valp != nullptr || scan.regReadsAreCrossCycle || varp->isFuncLocal()
                    || isTempOrFuncScratchVar(varp))
                && tryMatchSliceRmw(w.stmtp->rhsp(), varp, targetWord, fullMask, keepMask,
                                    sliceRhsp)
                && (!sliceRhsp || !exprReadsMuxTarget(sliceRhsp, varp, targetWord))) {
                if (!valp) {
                    if (scan.regReadsAreCrossCycle
                        && !(varp->isFuncLocal() || isTempOrFuncScratchVar(varp))) {
                        AstVarRef* const selfp
                            = new AstVarRef{w.stmtp->fileline(), varp, VAccess::READ};
                        if (targetWord >= 0) {
                            valp = isUnpackArr
                                       ? static_cast<AstNodeExpr*>(new AstArraySel{
                                             w.stmtp->fileline(), selfp,
                                             new AstConst{w.stmtp->fileline(),
                                                          static_cast<uint32_t>(targetWord)}})
                                       : static_cast<AstNodeExpr*>(new AstWordSel{
                                             w.stmtp->fileline(), selfp,
                                             new AstConst{w.stmtp->fileline(),
                                                          static_cast<uint32_t>(targetWord)}});
                        } else {
                            valp = selfp;
                        }
                    } else {
                        valp = makeZeroForExpr(w.stmtp->lhsp());
                        sawUnconditional = true;
                    }
                }
                const uint64_t sliceMask = (~keepMask) & fullMask;
                AstNodeExpr* sliceClonep
                    = sliceRhsp ? sliceRhsp->cloneTree(false) : makeZeroForExpr(w.stmtp->lhsp());
                if (exprReadsMuxTarget(sliceClonep, varp, targetWord)) {
                    replaceMuxTargetReads(sliceClonep, varp, targetWord, valp);
                }
                AstNodeExpr* muxedSlicep = sliceClonep;
                if (w.condp) {
                    AstNodeExpr* condClonep = w.condp->cloneTree(false);
                    if (exprReadsMuxTarget(condClonep, varp, targetWord)) {
                        replaceMuxTargetReads(condClonep, varp, targetWord, valp);
                    }
                    AstNodeExpr* const oldSlicep = projectAndMask(valp, sliceMask);
                    muxedSlicep
                        = new AstCond{w.stmtp->fileline(), condClonep, sliceClonep, oldSlicep};
                    muxedSlicep->dtypeFrom(w.stmtp->lhsp());
                } else {
                    sawUnconditional = true;
                }
                AstNodeExpr* keptValp = pruneToMaskInPlace(valp, keepMask);
                if (VN_IS(keptValp, Const) && VN_AS(keptValp, Const)->isZero()) {
                    VL_DO_DANGLING(keptValp->deleteTree(), keptValp);
                    valp = muxedSlicep;
                } else if (VN_IS(muxedSlicep, Const) && VN_AS(muxedSlicep, Const)->isZero()) {
                    VL_DO_DANGLING(muxedSlicep->deleteTree(), muxedSlicep);
                    valp = keptValp;
                } else {
                    valp = new AstOr{w.stmtp->fileline(), keptValp, muxedSlicep};
                    valp->dtypeFrom(w.stmtp->lhsp());
                }
                nonZeroBitsCache().clear();
                continue;
            }
            if (valp && canMaterializeStep()
                && (sawUnconditional || scan.regReadsAreCrossCycle)
                && !isClockedDly
                && (w.selfRead || (w.condp && exprReadsMuxTarget(w.condp, varp, targetWord)))
                && countAstNodesBounded(valp, 32) >= 32) {
                if (!usedBeforeNewStep
                    && !muxRewrittenInWindow(scan, valp, firstTopSeq - 1, insertionSeq, nullptr,
                                             varp)) {
                    materializeValStep(w.stmtp->fileline(), w.stmtp->lhsp()->dtypep(), true);
                } else if (inlineCursor == inlineReadIdxs.size()) {
                    materializeValStep(w.stmtp->fileline(), w.stmtp->lhsp()->dtypep(), false);
                } else if (countAstNodesBounded(valp, 256) >= 256) {
                    VL_DO_DANGLING(valp->deleteTree(), valp);
                    freePendingInlines();
                    return muxDecline(varp, "inlined accumulator value exceeds AST size bound");
                }
            }
            AstNodeExpr* rhsp
                = (VN_IS(w.stmtp->rhsp(), CReset) && scan.writes.size() >= 3)
                      ? new AstConst{w.stmtp->fileline(),
                                     V3Number{w.stmtp, w.stmtp->lhsp()->width(), 0}}
                      : w.stmtp->rhsp()->cloneTree(false);
            if (w.selfRead && !isClockedDly) {
                if (valp != nullptr) {
                    replaceMuxTargetReads(rhsp, varp, targetWord, valp);
                } else if ((combScalarZeroInit && !w.condp) || varp->isFuncLocal()
                           || isTempOrFuncScratchVar(varp)) {
                    AstConst zeroConst{w.stmtp->fileline(), AstConst::WidthedValue{},
                                       w.stmtp->lhsp()->width(), 0};
                    replaceMuxTargetReads(rhsp, varp, targetWord, &zeroConst);
                }
            }
            if (!w.condp) {
                if (valp) VL_DO_DANGLING(valp->deleteTree(), valp);
                valp = rhsp;
                sawUnconditional = true;
                continue;
            }
            AstNodeExpr* condClonep = w.condp->cloneTree(false);
            if (!isClockedDly
                && exprReadsMuxTarget(condClonep, varp, targetWord)) {
                if (valp != nullptr) {
                    replaceMuxTargetReads(condClonep, varp, targetWord, valp);
                } else if (varp->isFuncLocal() || isTempOrFuncScratchVar(varp)) {
                    AstConst zeroConst{w.stmtp->fileline(), AstConst::WidthedValue{},
                                       w.stmtp->lhsp()->width(), 0};
                    replaceMuxTargetReads(condClonep, varp, targetWord, &zeroConst);
                }
            }
            AstNodeExpr* elsep = valp;
            if (!elsep) {
                if (varp->isFuncLocal() || isTempOrFuncScratchVar(varp)) {
                    elsep = new AstConst{w.stmtp->fileline(),
                                         V3Number{w.stmtp, w.stmtp->lhsp()->width(), 0}};
                    sawUnconditional = true;
                } else {
                    AstVarRef* const selfp
                        = new AstVarRef{w.stmtp->fileline(), varp, VAccess::READ};
                    if (targetWord >= 0) {
                        elsep = isUnpackArr
                                    ? static_cast<AstNodeExpr*>(new AstArraySel{
                                          w.stmtp->fileline(), selfp,
                                          new AstConst{w.stmtp->fileline(),
                                                       static_cast<uint32_t>(targetWord)}})
                                    : static_cast<AstNodeExpr*>(new AstWordSel{
                                          w.stmtp->fileline(), selfp,
                                          new AstConst{w.stmtp->fileline(),
                                                       static_cast<uint32_t>(targetWord)}});
                    } else {
                        elsep = selfp;
                    }
                }
            }
            valp = new AstCond{w.stmtp->fileline(), condClonep, rhsp, elsep};
        }
        while (inlineCursor < inlineReadIdxs.size() && valp) {
            AstNode* const rstmtp = scan.readStmts[inlineReadIdxs[inlineCursor++]];
            pendingInlines.push_back({rstmtp, valp->cloneTree(false)});
        }
        UASSERT_OBJ(valp, varp, "ButterSim backend: sequential mux folded to no value at all");
        bool hasCReset = valp->exists([](const AstCReset*) { return true; });
        for (AstNodeAssign* sa : beforeFirstStepAssigns) {
            if (sa->exists([](const AstCReset*) { return true; })) hasCReset = true;
        }
        for (AstNodeAssign* sa : beforeNewStepAssigns) {
            if (sa->exists([](const AstCReset*) { return true; })) hasCReset = true;
        }
        if (hasCReset) {
            VL_DO_DANGLING(valp->deleteTree(), valp);
            freePendingInlines();
            return muxDecline(varp, "an arm's value is V3Delayed's AstCReset placeholder");
        }
        if (!sawUnconditional || scan.regReadsAreCrossCycle) {
            const auto addSelfHoldRefs = [&](AstNode* np) {
                np->foreach([&](const AstVarRef* r) {
                    if (r->varp() == varp && r->access().isReadOrRW()) m_holdSelfRefs.insert(r);
                });
            };
            addSelfHoldRefs(valp);
            for (AstNodeAssign* const sa : beforeFirstStepAssigns) addSelfHoldRefs(sa);
            for (AstNodeAssign* const sa : beforeNewStepAssigns) addSelfHoldRefs(sa);
        }
        if (!sawUnconditional && targetWord <= 0) {
            muxReportHold(varp, scan.writes.front().stmtp->fileline(), scan.writes.size());
        }
        m_muxPureMemo.clear();
        for (auto& p : pendingInlines) {
            p.second->foreach([&](const AstVarRef* refp) {
                ord.addStmtForVar(refp->varp(), p.first);
            });
            if (AstNodeAssign* const rassignp = VN_CAST(p.first, NodeAssign)) {
                AstNodeExpr* rrhsp = rassignp->rhsp();
                replaceMuxTargetReads(rrhsp, varp, targetWord, p.second);
            } else if (AstIf* const rifp = VN_CAST(p.first, If)) {
                AstNodeExpr* rcondp = rifp->condp();
                replaceMuxTargetReads(rcondp, varp, targetWord, p.second);
            }
            VL_DO_DANGLING(p.second->deleteTree(), p.second);
        }

        // --- Rewrite: one assignment at the last arm's position, the rest deleted. ----
        AstNodeAssign* const lastp = scan.writes.back().stmtp;
        AstNodeExpr* const newLhsp
            = (targetWord >= 0)
                  ? (isUnpackArr
                         ? static_cast<AstNodeExpr*>(new AstArraySel{
                               lastp->fileline(),
                               new AstVarRef{lastp->fileline(), varp, VAccess::WRITE},
                               new AstConst{lastp->fileline(), static_cast<uint32_t>(targetWord)}})
                         : static_cast<AstNodeExpr*>(new AstWordSel{
                               lastp->fileline(),
                               new AstVarRef{lastp->fileline(), varp, VAccess::WRITE},
                               new AstConst{lastp->fileline(), static_cast<uint32_t>(targetWord)}}))
                  : static_cast<AstNodeExpr*>(
                        new AstVarRef{lastp->fileline(), varp, VAccess::WRITE});
        AstNodeAssign* const newp = lastp->cloneType(newLhsp, valp);
        AstNode* const anchorp = sinkAfterStmtp ? sinkAfterStmtp : lastTopp;
        const int firstSeq = ord.seqOf[firstTopp];
        int prevEndSeq = 0;
        if (firstTopp->backp() && firstTopp->backp()->nextp() == firstTopp) {
            prevEndSeq = ord.subtreeEnd[firstTopp->backp()];
        } else if (AstNode* const fp = ord.getParent(firstTopp)) {
            prevEndSeq = ord.seqOf[fp];
        }
        const int anchorEndSeq = ord.subtreeEnd[anchorp];
        const bool hadNext = (anchorp->nextp() != nullptr);
        const int nextSeq = hadNext ? ord.seqOf[anchorp->nextp()] : (anchorEndSeq + 1024);
        const int needBefore = static_cast<int>(beforeFirstStepAssigns.size());
        const int needAfter = static_cast<int>(beforeNewStepAssigns.size()) + 1;
        for (AstNodeAssign* const sa : beforeFirstStepAssigns) firstTopp->addHereThisAsNext(sa);
        anchorp->addNextHere(newp);
        for (AstNodeAssign* const sa : beforeNewStepAssigns) newp->addHereThisAsNext(sa);
        if (outNewStmtpp) *outNewStmtpp = newp;
        if (outLastToppp) *outLastToppp = newp;
        const auto regStmt = [&](AstNodeAssign* ap, AstNode* refp, int s) {
            ord.seqOf[ap] = s;
            ord.subtreeEnd[ap] = s;
            ord.listIdOf[ap] = ord.listIdOf[refp];
            ord.parentOf[ap] = ord.parentOf[refp];
            ap->foreach([&](const AstVarRef* r) {
                const AstVar* const v = r->varp();
                ord.addStmtForVar(v, ap);
                if (r->access().isWriteOrRW() && !v->btrsimClockedState()
                    && !m_dynamicArrayVars.count(v)) {
                    ord.writeSeqs[v].push_back({s, ap});
                }
            });
        };
        int bSeq = prevEndSeq;
        for (AstNodeAssign* const sa : beforeFirstStepAssigns) regStmt(sa, firstTopp, ++bSeq);
        int aSeq = nextSeq - needAfter - 1;
        for (AstNodeAssign* const sa : beforeNewStepAssigns) regStmt(sa, anchorp, ++aSeq);
        regStmt(newp, anchorp, ++aSeq);
        for (const MuxWrite& w : scan.writes) {
            w.stmtp->foreach([&](const AstVarRef* r) { m_holdSelfRefs.erase(r); });
            ord.removeLeafStmt(w.stmtp);
            VL_DO_DANGLING(w.stmtp->unlinkFrBack()->deleteTree(), w.stmtp);
        }
        if (!hadNext || firstSeq - prevEndSeq <= needBefore
            || nextSeq - anchorEndSeq <= needAfter) {
            ord.reindexSeqs(rootp->stmtsp());
        }
        if (targetWord <= 0) {
            UINFO(4, "sequential-mux: " << varp->prettyName() << " folded " << scan.writes.size()
                      << " writes at " << newp->fileline()->ascii()
                      << (sawUnconditional ? "" : " (with hold default)"));
            ++m_muxFolded;
            m_muxFoldedNames.insert(varp->prettyName());
        }
        return true;
    }

    // Every AstCFunc whose statements the real walk will reach from 'funcp', 'funcp'
    // itself first. Mirrors visitStmt()/tryInlineCall() exactly - only a call that IS a
    // whole statement is followed, and entry points, DPI calls and trigger-scheduling
    // scaffolding are not - because this pass rewrites those statements, and rewriting a
    // function body the real walk never visits (or visits differently) would be worse than
    // declining to.
    //
    // Not an optimization: on a design small enough for V3InlineCFuncs to inline everything
    // into '_eval_phase__nba' (every design in tests/) the phase root's own body is all
    // there is, but picorv32's '_nba_sequent__TOP__0' stays a separate function, so scanning
    // only the roots found 2 of its 60 multi-branch variables and silently left the rest -
    // including cpu_state - on the last-write-wins path. Each reachable function is scanned
    // as its own unit, which also keeps the "one shared sibling list" requirement natural:
    // a variable's arms are siblings within one function body.
    void collectMuxScopes(AstCFunc* funcp, std::vector<AstCFunc*>& out,
                          std::unordered_set<AstCFunc*>& seen) {
        if (!seen.insert(funcp).second) return;
        out.push_back(funcp);
        collectMuxScopesInList(funcp->stmtsp(), out, seen);
    }
    void collectMuxScopesInList(AstNode* headp, std::vector<AstCFunc*>& out,
                                std::unordered_set<AstCFunc*>& seen) {
        for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
            if (AstNodeCCall* const callp = asCallStmt(stmtp)) {
                AstCFunc* const calleep = callp->funcp();
                if (!calleep->entryPoint() && !isDpiCall(callp) && !isTriggerSchedFunc(calleep)) {
                    collectMuxScopes(calleep, out, seen);
                }
            } else if (AstIf* const ifp = VN_CAST(stmtp, If)) {
                collectMuxScopesInList(ifp->thensp(), out, seen);
                collectMuxScopesInList(ifp->elsesp(), out, seen);
            } else if (AstLoop* const loopp = VN_CAST(stmtp, Loop)) {
                collectMuxScopesInList(loopp->stmtsp(), out, seen);
            } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
                if (!isInlinedTriggerSchedScope(scopep)) {
                    collectMuxScopesInList(scopep->stmtsp(), out, seen);
                }
            } else if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
                collectMuxScopesInList(jumpp->stmtsp(), out, seen);
            } else if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
                collectMuxScopesInList(blockp->stmtsp(), out, seen);
            }
        }
    }

    // Canonicalizes contiguous runs of sibling AstWordSel writes to the same wide variable
    // into ascending word order (0, 1, ..., N-1) after mux folding and empty-if pruning.
    static void canonicalizeWordSelRuns(AstCFunc* funcp) {
        std::vector<AstNodeAssign*> wordSelAssigns;
        funcp->foreach([&](AstNodeAssign* assignp) {
            const AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel);
            if (!wselp || !VN_IS(wselp->fromp(), VarRef) || !VN_IS(wselp->bitp(), Const)) return;
            wordSelAssigns.push_back(assignp);
        });
        std::unordered_set<AstNode*> visited;
        for (AstNodeAssign* const s1 : wordSelAssigns) {
            if (visited.count(s1)) continue;
            const WordWriteStmt first = matchWordWriteStmt(s1);
            if (!first.lhsVarp) continue;
            const auto readsTargetVar = [&](const AstNodeAssign* ap, int selfWord) {
                return ap->rhsp()->exists([&](const AstVarRef* r) {
                    if (r->varp() != first.lhsVarp || !r->access().isReadOrRW()) return false;
                    const AstWordSel* const rws = VN_CAST(r->backp(), WordSel);
                    const AstConst* const rc
                        = (rws && rws->fromp() == r) ? VN_CAST(rws->bitp(), Const) : nullptr;
                    return !rc || rc->toSInt() != selfWord;
                });
            };
            if (readsTargetVar(s1, first.word)) continue;
            std::vector<std::pair<int, AstNodeAssign*>> runStmts{{first.word, s1}};
            std::unordered_set<int> seenWords{first.word};
            visited.insert(s1);
            AstNode* runHeadp = s1;
            AstNode* runTailp = s1;
            while (true) {
                std::vector<AstNodeAssign*> temps;
                AstNode* candp = runTailp->nextp();
                for (; candp; candp = candp->nextp()) {
                    AstNodeAssign* const tAssignp = VN_CAST(candp, NodeAssign);
                    const AstVarRef* tRefp = tAssignp ? VN_CAST(tAssignp->lhsp(), VarRef)
                                                      : nullptr;
                    if (!tRefp && tAssignp) {
                        if (const AstWordSel* const twsp = VN_CAST(tAssignp->lhsp(), WordSel)) {
                            tRefp = VN_CAST(twsp->fromp(), VarRef);
                        }
                    }
                    if (!tRefp || tRefp->varp()->name().find("__Vtemp") == std::string::npos) break;
                    if (tAssignp->exists([&](const AstVarRef* r) {
                            return r->varp() == first.lhsVarp;
                        })) {
                        break;
                    }
                    temps.push_back(tAssignp);
                }
                AstNodeAssign* const candAssignp = VN_CAST(candp, NodeAssign);
                const WordWriteStmt next = candp ? matchWordWriteStmt(candp) : WordWriteStmt{};
                if (next.lhsVarp != first.lhsVarp || !candAssignp
                    || !seenWords.insert(next.word).second
                    || readsTargetVar(candAssignp, next.word)) {
                    break;
                }
                for (AstNodeAssign* const tAssignp : temps) {
                    runHeadp->addHereThisAsNext(tAssignp->unlinkFrBack());
                }
                runStmts.emplace_back(next.word, candAssignp);
                visited.insert(candAssignp);
                runTailp = candp;
            }
            if (runStmts.size() >= 2
                && !std::is_sorted(runStmts.begin(), runStmts.end(),
                                   [](const auto& a, const auto& b) { return a.first < b.first; })) {
                std::sort(runStmts.begin(), runStmts.end(),
                          [](const auto& a, const auto& b) { return a.first < b.first; });
                if (runStmts[0].second != runHeadp) {
                    runHeadp->addHereThisAsNext(runStmts[0].second->unlinkFrBack());
                }
                for (size_t i = 1; i < runStmts.size(); ++i) {
                    runStmts[i - 1].second->addNextHere(runStmts[i].second->unlinkFrBack());
                }
            }
        }
    }

    // Removes any AstIf left with both branches empty, innermost first, so that emptying a
    // nested if can empty its parent too. Refuses to delete one whose condition contains a
    // call - at this point in the pipeline an AstIf condition never does (V3Premit has
    // already hoisted anything with a side effect), but checked rather than assumed.
    void pruneEmptyIfs(AstNode* headp) {
        for (AstNode* stmtp = headp; stmtp;) {
            AstNode* const nextp = stmtp->nextp();
            if (AstIf* const ifp = VN_CAST(stmtp, If)) {
                pruneEmptyIfs(ifp->thensp());
                pruneEmptyIfs(ifp->elsesp());
                if (!ifp->thensp() && !ifp->elsesp()
                    && !ifp->condp()->exists([](const AstNodeCCall*) { return true; })) {
                    VL_DO_DANGLING(ifp->unlinkFrBack()->deleteTree(), ifp);
                }
            } else if (AstLoop* const loopp = VN_CAST(stmtp, Loop)) {
                pruneEmptyIfs(loopp->stmtsp());
            } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
                pruneEmptyIfs(scopep->stmtsp());
            } else if (AstJumpBlock* const jumpp = VN_CAST(stmtp, JumpBlock)) {
                pruneEmptyIfs(jumpp->stmtsp());
            } else if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
                pruneEmptyIfs(blockp->stmtsp());
            }
            stmtp = nextp;
        }
    }

    // Candidate variables: every AstVar assigned through a plain whole-variable VarRef
    // LHS more than once anywhere in this scope. Ordered by name so the rewrite (and
    // therefore every downstream function number) is reproducible across runs.
    void normalizeSequentialMuxes(const std::vector<AstCFunc*>& phaseRoots) {
        std::vector<AstCFunc*> scopes;
        std::unordered_set<AstCFunc*> seenScopes;
        for (AstCFunc* const rootp : phaseRoots) collectMuxScopes(rootp, scopes, seenScopes);
        for (AstCFunc* const rootp : scopes) {
            std::map<std::string, AstVar*> candidates;
            std::map<std::string, AstVar*> wideCandidates;
            std::map<std::string, AstVar*> arrayCandidates;
            std::unordered_map<const AstVar*, int> counts;
            std::unordered_map<const AstVar*, std::unordered_map<int, int>> wideWordCounts;
            std::unordered_map<const AstVar*, std::unordered_map<int, int>> arrayElemCounts;
            rootp->foreach([&](AstNodeAssign* assignp) {
                const bool isGuarded = !VN_IS(assignp->backp(), CFunc);
                if (AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef)) {
                    AstVar* const varp = refp->varp();
                    const int c = ++counts[varp];
                    if (c != 2 && !(c == 1 && isGuarded && varp->btrsimClockedState())) return;
                    if (m_dynamicArrayVars.count(varp)) return;
                    if (!varp->dtypep()) return;
                    if (VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) return;
                    if (edgeBitWidth(varp) > 64) return;
                    candidates.emplace(varp->name(), varp);
                } else if (AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel)) {
                    AstVarRef* const refp = VN_CAST(wselp->fromp(), VarRef);
                    const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
                    if (!refp || !idxp) return;
                    AstVar* const varp = refp->varp();
                    const int c = ++wideWordCounts[varp][idxp->toSInt()];
                    if (c != 2 && !(c == 1 && isGuarded && varp->btrsimClockedState())) return;
                    if (m_dynamicArrayVars.count(varp)) return;
                    if (!varp->dtypep()) return;
                    if (VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) return;
                    if (edgeBitWidth(varp) <= 64) return;
                    wideCandidates.emplace(varp->name(), varp);
                } else if (AstArraySel* const aselp = VN_CAST(assignp->lhsp(), ArraySel)) {
                    AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
                    const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
                    if (!refp || !idxp) return;
                    AstVar* const varp = refp->varp();
                    if (m_dynamicArrayVars.count(varp)) return;
                    if (!varp->dtypep()) return;
                    const AstUnpackArrayDType* const arrp
                        = VN_CAST(varp->dtypep()->skipRefp(), UnpackArrayDType);
                    if (!arrp) return;
                    const AstNodeDType* const elemDtp = arrp->subDTypep()->skipRefp();
                    if (VN_IS(elemDtp, UnpackArrayDType) || elemDtp->width() > 64) return;
                    if (arrp->elementsConst() <= 0 || arrp->elementsConst() > 64) return;
                    if (++arrayElemCounts[varp][idxp->toSInt()] != 2) return;
                    arrayCandidates.emplace(varp->name(), varp);
                }
            });
            bool folded = false;
            std::unordered_set<const AstVar*> foldedVars;
            std::set<std::pair<const AstVar*, int>> foldedWordVars;
            while (true) {
                bool passFolded = false;
                for (const auto& pair : candidates) {
                    if (foldedVars.count(pair.second)) continue;
                    if (foldSequentialMux(rootp, pair.second)) {
                        foldedVars.insert(pair.second);
                        passFolded = true;
                        folded = true;
                    }
                }
                for (const auto& pair : wideCandidates) {
                    AstVar* const varp = pair.second;
                    const int numWords = varp->dtypep()->widthWords();
                    std::vector<AstNode*> foldedStmt(numWords, nullptr);
                    std::vector<AstNode*> foldedTop(numWords, nullptr);
                    AstNode* sinkTopp = nullptr;
                    for (int pass = 0; pass < 2; ++pass) {
                        if (pass == 1 && !sinkTopp) break;
                        for (int w = numWords - 1; w >= 0; --w) {
                            if (foldedWordVars.count({varp, w})) continue;
                            bool ok = foldSequentialMux(rootp, varp, w, sinkTopp, nullptr,
                                                        &foldedStmt[w], &foldedTop[w]);
                            if (!ok && sinkTopp) {
                                ok = foldSequentialMux(rootp, varp, w, nullptr, nullptr,
                                                       &foldedStmt[w], &foldedTop[w]);
                            }
                            if (ok) {
                                foldedWordVars.insert({varp, w});
                                passFolded = true;
                                folded = true;
                                if (foldedTop[w]
                                    && (!sinkTopp
                                        || m_muxScopeOrd.isLater(sinkTopp, foldedTop[w]))) {
                                    sinkTopp = foldedTop[w];
                                }
                            }
                        }
                    }
                    for (int w = 0; w < numWords; ++w) {
                        if (w > 0 && foldedStmt[w - 1] && foldedTop[w - 1]
                            && foldedStmt[w] && foldedTop[w] != foldedTop[w - 1]) {
                            folded |= foldSequentialMux(rootp, varp, w, foldedTop[w - 1],
                                                        foldedStmt[w - 1], &foldedStmt[w],
                                                        &foldedTop[w]);
                        }
                    }
                }
                for (const auto& pair : arrayCandidates) {
                    AstVar* const varp = pair.second;
                    const AstUnpackArrayDType* const arrp
                        = VN_AS(varp->dtypep()->skipRefp(), UnpackArrayDType);
                    const int numElems = arrp->elementsConst();
                    for (int e = numElems - 1; e >= 0; --e) {
                        if (arrayElemCounts[varp][e] >= 2 && !foldedWordVars.count({varp, e})) {
                            if (foldSequentialMux(rootp, varp, e)) {
                                foldedWordVars.insert({varp, e});
                                passFolded = true;
                                folded = true;
                            }
                        }
                    }
                }
                if (!passFolded) break;
            }
            if (folded) {
                pruneEmptyIfs(rootp->stmtsp());
                canonicalizeWordSelRuns(rootp);
            }
        }
        if (m_muxFolded) {
            std::cout << "- ButterSim Graph: folded " << m_muxFolded
                      << " multi-branch variable(s) into a single priority mux each\n";
        }
    }
    size_t m_muxFolded = 0;
    // Pretty names of variables normalizeSequentialMuxes() folded in SOME scope. Used only by
    // reportLastWriteWins(), to tell a genuinely mismodeled variable apart from a replicated
    // combinational one - see that function.
    std::set<std::string> m_muxFoldedNames;

public:
    BtrSimGraphBuilder(BtrSimTaskGraph& graph, std::unordered_set<const AstVar*> dynamicArrayVars)
        : m_graph{graph}
        , m_dynamicArrayVars{std::move(dynamicArrayVars)} {}

    void build(const std::vector<AstCFunc*>& phaseRoots) {
        // Runs before anything else looks at the AST - see this function's own long
        // comment for why. It deletes statements, so every later pass that caches
        // statement pointers (computeDeadWrites()'s m_deadWriteStmts,
        // countPhaseWrites()'s m_consumedByResetOverrideCount) must be given the
        // already-rewritten tree, not one it then has dangling references into.
        normalizeSequentialMuxes(phaseRoots);
        // Must run first of all the *analysis* passes: every write count below (per-phase
        // and whole-build alike) deliberately excludes the statements this identifies -
        // see computeDeadWrites()'s own comment.
        computeDeadWrites(phaseRoots);
        // Which trigger vectors carry clock EPOCHS, before any walk reads one - see
        // collectEpochVectors(). Whole-netlist rather than per-phase: the vector guarding nba's
        // regions gets its bit meanings from act's via _trigger_orInto__act, so the two must be
        // resolved together.
        collectEpochVectors(v3Global.rootp(), m_epochVecs, m_epochBitMap);
        if (!m_epochVecs.empty()) {
            std::vector<std::string> names;
            for (const AstVar* const varp : m_epochVecs) names.push_back(varp->name());
            std::sort(names.begin(), names.end());  // hash order is not reproducible
            std::cout << "- ButterSim Graph: " << names.size()
                      << " trigger vector(s) carry clock epochs (bit 0 = posedge, bit 1 = "
                         "negedge of one clock), so this design's cycle has TWO halves:";
            for (const std::string& name : names) std::cout << " " << name;
            std::cout << "\n";
        }
        // Computed once, up front, across every phase root combined - see this
        // member's own comment for why it must be known in full *before* any real
        // per-phase walk begins, unlike m_writeCountThisPhase below.
        computeWholeBuildWriteCounts(phaseRoots);
        for (AstCFunc* const rootp : phaseRoots) {
            UINFO(4, "V3BtrSimGraph::build() entering phase " << rootp->name());
            // Per-phase write-occurrence count, fresh for this phase only - see
            // countPhaseWrites()'s own comment for why this must happen *before* this
            // phase's real walk, and be scoped to this one phase, not the whole build().
            m_writeCountThisPhase.clear();
            countPhaseWrites(rootp);
            m_pendingPhaseReads.clear();
            // Same-phase register-writer tracking is per phase by definition - see
            // m_regWriterThisPhase's own comment.
            m_regWriterThisPhase.clear();
            m_regWriterShadowed.clear();
            // Per-phase for the same reason: "earlier in this cycle" is a statement-order
            // question, and statement order is only a scheduled order inside one phase body.
            m_writtenThisPhase.clear();
            // Per-phase for the same reason m_regWriterThisPhase is - see this member's
            // own comment: walk order is a scheduled order only inside one phase body.
            m_dynArrayOrderOf.clear();
            m_curPhaseRootp = rootp;
            m_phaseVarReadSpan.clear();
            m_phaseIfSpan.clear();
            m_curPhaseScopes.clear();  // recomputed lazily for this phase's own root
            // Per-phase by construction - see this member's own comment for why a
            // *cross*-phase redefinition is not the limitation being reported.
            m_definerThisPhase.clear();
            traceFunc(rootp);
            UINFO(5, "  phase " << rootp->name() << ": " << m_pendingPhaseReads.size()
                      << " deferred same-phase reads to resolve");
            // Resolve every same-phase forward reference deferred during the walk just
            // above - see m_pendingPhaseReads's own comment. By now this phase's real
            // walk has visited every statement in it (including the one, now-known-
            // unique, writer countPhaseWrites() found), so findWriter() must succeed;
            // a failure here means countPhaseWrites()'s walk diverged from traceFunc()'s
            // real one (a bug in this fix, not a legitimate design pattern) - fail
            // loudly rather than silently falling back to EXTERN.
            for (const auto& pending : m_pendingPhaseReads) {
                const AstVar* const varp = pending.key.varp;
                const int wordOffset = pending.key.wordOffset;
                const bool isUnpackArr
                    = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
                BtrSimTaskVertex* const writerp = findWriter(m_lastWriter, varp, wordOffset);
                UASSERT_OBJ(writerp, pending.readerp->origp(),
                            "ButterSim backend: deferred same-phase read of '"
                                << varp->prettyNameQ()
                                << "' found no writer after its own phase's walk completed - "
                                   "inconsistent with countPhaseWrites()'s own count");
                if (!isUnpackArr && wordOffset < 0 && pending.width > 64) {
                    const int totalWords = wordsForBits(pending.width);
                    for (int dw = 0; dw < totalWords; ++dw) {
                        BtrSimTaskVertex* const wvtxp = findWriter(m_lastWriter, varp, dw);
                        if (wvtxp && (wvtxp != pending.readerp || pending.isCrossCycle)) {
                            const uint32_t wbits = std::min<uint32_t>(
                                64U, pending.width - static_cast<uint32_t>(dw) * 64U);
                            addOrMergeDataEdge(wvtxp, pending.readerp, varp, dw, wbits,
                                               pending.isCrossCycle);
                        }
                    }
                } else if (writerp != pending.readerp || pending.isCrossCycle) {
                    addOrMergeDataEdge(writerp, pending.readerp, varp,
                                       wordOffset >= 0 ? wordOffset : 0, pending.width,
                                       pending.isCrossCycle);
                }
            }
        }
        std::unordered_set<const BtrSimTaskVertex*> hasDirectRegRead;
        for (const auto& pending : m_pendingRegReads) hasDirectRegRead.insert(pending.readerp);
        const auto alreadyDelayedByEarlierEpochComb = [&](const BtrSimTaskVertex* vtxp) {
            if (!vtxp || vtxp->epoch() <= 0 || hasDirectRegRead.count(vtxp)) return false;
            for (const V3GraphEdge& edge : vtxp->inEdges()) {
                const BtrSimTaskEdge* const dep = dynamic_cast<const BtrSimTaskEdge*>(&edge);
                if (!dep || dep->isCrossCycle() || dep->isWar()) continue;
                const BtrSimTaskVertex* const prodp
                    = dynamic_cast<const BtrSimTaskVertex*>(edge.fromp());
                if (prodp && !prodp->isRegCommit() && prodp->epoch() >= 0
                    && prodp->epoch() < vtxp->epoch()) {
                    return true;
                }
            }
            return false;
        };
        for (const auto& pending : m_pendingRegReads) {
            const AstVar* const varp = pending.key.varp;
            const int wordOffset = pending.key.wordOffset;
            BtrSimTaskVertex* const readerp = pending.readerp;
            m_readVars.insert(varp);
            BtrSimTaskVertex* const commitp = findWriter(m_regCommitOf, varp, wordOffset);
            UASSERT_OBJ(commitp, readerp->origp(),
                        "ButterSim backend: read of register '"
                            << varp->prettyNameQ()
                            << "' but its commit statement was not found in the per-cycle "
                               "logic walked by V3BtrSimGraph (its NBA lowering scheme is "
                               "likely unsupported - see the AssignDly check above)");
            const bool isNbaSampler
                = readerp->isRegCommit()
                  || std::any_of(readerp->origs().begin(), readerp->origs().end(),
                                 [](const AstNode* sp) {
                                     return sp->exists([](const AstVarRef* r) {
                                         return r->access().isWriteOrRW() && r->varp()
                                                && (r->varp()->btrsimClockedState()
                                                    || r->varp()->name().find("__Vdly")
                                                           != std::string::npos);
                                     });
                                 });
            const bool isUnpackArr
                = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
            if (!isUnpackArr && wordOffset < 0 && pending.width > 64) {
                const int totalWords = wordsForBits(pending.width);
                for (int dw = 0; dw < totalWords; ++dw) {
                    BtrSimTaskVertex* const wcommitp = findWriter(m_regCommitOf, varp, dw);
                    if (!wcommitp) continue;
                    const bool sameVec = readerp->triggerVecp() && wcommitp->triggerVecp()
                                         && readerp->triggerVecp() == wcommitp->triggerVecp();
                    const bool laterEpoch
                        = sameVec && readerp->epoch() >= 0 && wcommitp->epoch() > readerp->epoch()
                          && (isNbaSampler || alreadyDelayedByEarlierEpochComb(wcommitp));
                    const uint32_t wbits = std::min<uint32_t>(
                        64U, pending.width - static_cast<uint32_t>(dw) * 64U);
                    addOrMergeDataEdge(wcommitp, readerp, varp, dw, wbits,
                                       /*isCrossCycle:*/ !laterEpoch);
                }
            } else {
                const bool sameVec = readerp->triggerVecp() && commitp->triggerVecp()
                                     && readerp->triggerVecp() == commitp->triggerVecp();
                const bool laterEpoch
                    = sameVec && readerp->epoch() >= 0 && commitp->epoch() > readerp->epoch()
                      && (isNbaSampler || alreadyDelayedByEarlierEpochComb(commitp));
                addOrMergeDataEdge(commitp, readerp, varp, wordOffset >= 0 ? wordOffset : 0,
                                  pending.width, /*isCrossCycle:*/ !laterEpoch);
                if (laterEpoch) {
                    UINFO(5, "epoch half-cycle read: " << varp->prettyName()
                              << " committed in epoch " << commitp->epoch() << ", read in epoch "
                              << readerp->epoch() << " -> same-cycle");
                }
            }
        }

        // Resolve every cross-phase deferred read - see m_pendingCrossPhaseReads' own
        // header comment. m_writeCountWholeBuild was already known in full before this
        // key was even deferred (computeWholeBuildWriteCounts() ran before any phase's
        // real walk); what wasn't yet available at defer time is the writer's own
        // vertex, which now exists since every phase has been walked. Resolved as a
        // SAME-cycle edge - see the header comment for the epoch argument (this used
        // to say "always cross-cycle", reasoning from Verilator's wall-clock phase
        // order, and that classification is what made picorv32 re-fetch every
        // instruction; tests/icophase/icophase.v is the isolated regression). The EXTERN
        // fallback below is a defensive backstop for an inconsistency between this
        // fix's own counting walk and the real one, not an expected outcome -
        // deliberately not a hard UASSERT (unlike m_pendingPhaseReads' own resolution,
        // which rests on a narrower, more thoroughly exercised same-phase invariant):
        // this mechanism is newer and spans every phase at once, so a graceful
        // fallback is the safer choice for a design shape this hasn't been tested
        // against yet.
        UINFO(5, "  " << m_pendingCrossPhaseReads.size() << " deferred cross-phase reads to resolve");
        for (const auto& pending : m_pendingCrossPhaseReads) {
            const auto countIt = m_writeCountWholeBuild.find(pending.key);
            BtrSimTaskVertex* writerp = nullptr;
            if ((countIt != m_writeCountWholeBuild.end() && countIt->second >= 1)
                || m_muxFoldedNames.count(pending.key.varp->prettyName())) {
                writerp = findWriter(m_lastWriter, pending.key.varp, pending.key.wordOffset);
            }
            if (!writerp) writerp = &externVertexFor(pending.key);
            const AstVar* const varp = pending.key.varp;
            const int wordOffset = pending.key.wordOffset;
            const bool isUnpackArr
                = varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
            const bool isCross = pending.isCrossCycle && !writerp->isExtern();
            if (!isUnpackArr && wordOffset < 0 && pending.width > 64 && !writerp->isExtern()) {
                const int totalWords = wordsForBits(pending.width);
                for (int dw = 0; dw < totalWords; ++dw) {
                    BtrSimTaskVertex* const wvtxp = findWriter(m_lastWriter, varp, dw);
                    if (wvtxp && (wvtxp != pending.readerp || isCross)) {
                        const uint32_t wbits = std::min<uint32_t>(
                            64U, pending.width - static_cast<uint32_t>(dw) * 64U);
                        addOrMergeDataEdge(wvtxp, pending.readerp, varp, dw, wbits, isCross);
                    }
                }
            } else if (writerp != pending.readerp || isCross) {
                addOrMergeDataEdge(writerp, pending.readerp, varp,
                                   wordOffset >= 0 ? wordOffset : 0, pending.width, isCross);
            }
        }

        // Symmetric to EXTERN above: a variable written somewhere in the modeled
        // per-cycle logic but never read by anything internal to it is a primary
        // output port observed by runner.cpp (via TM_SINK_BASE on hardware/VP or SINK
        // callbacks in RefSim). Wire a synthetic SINK vertex fed by every distinct
        // writer, so V3BtrSimDAllocateArgs/V3BtrSimPrioritize (which inspect only graph
        // edges) allocate and schedule it uniformly, and V3BtrSimDEmitTask / V3EmitBtrSim
        // assign it a deterministic dense task_tag and btrsim_io.h output descriptor
        // (with >5-word outputs split into <=5-register SINK chunks by splitSinkOverflow).
        //
        // Determinism invariant: m_writtenVars / m_readVars are sorted by AST/lexical
        // order rather than pointer-hash order so repeated 'verilator --btrsim' runs emit
        // byte-identical btrsim_sinkN/btrsim_dttN/btrsim_fanN symbols and dense task_tags:
        // Real bug found and fixed (this session, via observing that a single, byte-
        // identical 'verilator --btrsim' invocation on the same source produced different
        // btrsim_sinkN/btrsim_dttN/btrsim_fanN numbering across repeated runs - not a
        // labeling nuisance, but load-bearing: it silently made a hand-written harness's
        // hardcoded push_args<&btrsim_dttN,...> targets wrong after an unrelated
        // recompile). m_writtenVars is an unordered_set<const AstVar*> - its iteration
        // order is hash-bucket order, which depends on each AstVar's own pointer value,
        // which can differ run to run (heap layout/ASLR) even for an identical source
        // and binary. Every SINK vertex this loop creates gets appended to the *same*
        // graph vertex list every other ButterSim pass (and V3BtrSimDEmitTask::assignFuncNames()'s
        // sequential per-category numbering) walks in order - so this one hash-order
        // iteration, deep in already-"done" Phase 1, was the root cause of every
        // downstream numbering instability observed. Fixed by copying to a vector and
        // sorting by name() - variable names are unique within one module scope (SV
        // disallows redeclaration), so this is a total order that depends only on the
        // source text, never on any pointer value.
        std::vector<const AstVar*> writtenVarsSorted(m_writtenVars.begin(), m_writtenVars.end());
        std::sort(writtenVarsSorted.begin(), writtenVarsSorted.end(),
                  [](const AstVar* ap, const AstVar* bp) { return ap->name() < bp->name(); });
        bool hasAnyPrimaryOutput = false;
        for (const AstVar* const varp : writtenVarsSorted) {
            if (varp->isPrimaryIO() && varp->isWritable()) {
                hasAnyPrimaryOutput = true;
                break;
            }
        }
        for (const AstVar* const varp : writtenVarsSorted) {
            // A primary output port (isPrimaryIO()&&isWritable() - the top-level
            // module's own boundary, not merely "written by RTL logic") always gets a
            // SINK from its own writer(s), even when it *also* has internal readers -
            // those two things are independent: a port can simultaneously be consumed
            // by other logic within this same per-cycle walk *and* be a real, external
            // observation point a hand-written harness needs to read. The plain
            // "never read internally" check below is too narrow on its own. Found via
            // a real, confirmed gap on tests/rv32i/rv32i.v (not guessed): 'dmem_addr'/
            // 'dmem_wdata'/'dmem_we' never got a SINK at all - direct inspection of the
            // ordinary (non-btrsim) --cc output showed Verilator's own optimizer had
            // merged 'dmem_addr's storage with 'alu_result' (a trivial
            // 'assign dmem_addr = alu_result;' copy), so 'dmem_addr' is genuinely read
            // internally too (by pc_next's own is_jal/is_jalr computation) - correctly
            // failing the old, single-condition check, but wrongly losing the port's
            // own external observability as a result. 'imem_addr' (<= pc, a real
            // register with its own distinct storage never merged this way) never
            // exercised this gap - the first design to assign an output port directly
            // from a *combinational temporary* that also happens to be read elsewhere.
            const bool isPrimaryOutput = varp->isPrimaryIO() && varp->isWritable();
            if (hasAnyPrimaryOutput && !isPrimaryOutput && !varp->isSigUserRdPublic()) continue;
            if (!isPrimaryOutput && m_readVars.count(varp)) continue;
            if (!isPrimaryOutput
                && (isDelayedNbaTemp(varp) || varp->isFuncLocal()
                    || varp->name().rfind("__V", 0) == 0))
                continue;
            const auto& writerMap = !collectDistinctWriters(m_lastWriter, varp).empty()
                                        ? m_lastWriter
                                        : m_regCommitOf;
            auto writers = collectDistinctWriters(writerMap, varp);
            if (writers.empty()) continue;  // Defensive; every entry in m_writtenVars has one

            const AstNodeDType* const dtp = varp->dtypep() ? varp->dtypep()->skipRefp() : nullptr;
            int totalWords = wordsForBits(edgeBitWidth(varp));
            if (const AstUnpackArrayDType* const arrDtp = VN_CAST(dtp, UnpackArrayDType)) {
                const int elemW = wordsForBits(arrDtp->subDTypep()->skipRefp()->width());
                totalWords = static_cast<int>(arrDtp->elementsConst()) * std::max(1, elemW);
            }
            if (totalWords > 1) {
                int extraIdx = -1;
                for (int w = 0; w < totalWords; ++w) {
                    auto it = writerMap.find(VarKey{varp, w});
                    if (it == writerMap.end()) it = writerMap.find(VarKey{varp, -1});
                    if (it == writerMap.end()) continue;
                    std::ostringstream wlabel;
                    wlabel << "SINK " << varp->prettyName();
                    if (extraIdx >= 0) wlabel << " extra" << extraIdx;
                    ++extraIdx;
                    BtrSimTaskVertex* const wsinkp = new BtrSimTaskVertex{&m_graph, wlabel.str()};
                    wsinkp->instrCost(1);
                    wsinkp->isSink(true);
                    wsinkp->sinkVarp(varp);
                    BtrSimTaskEdge* const edgep = new BtrSimTaskEdge{
                        &m_graph, it->second, wsinkp, 64U, it->second->isRegCommit()};
                    edgep->setVar(varp, w);
                }
                continue;
            }
            std::ostringstream label;
            label << "SINK " << varp->prettyName();
            BtrSimTaskVertex* const sinkp = new BtrSimTaskVertex{&m_graph, label.str()};
            sinkp->instrCost(1);
            sinkp->isSink(true);
            sinkp->sinkVarp(varp);
            for (const auto& writer : writers) {
                BtrSimTaskEdge* const edgep = new BtrSimTaskEdge{
                    &m_graph, writer.second, sinkp, edgeBitWidth(varp),
                    writer.second->isRegCommit()};
                edgep->setVar(varp, writer.first >= 0 ? writer.first : 0);
            }
        }

        absorbConstantVertices();

        // Last of all, so it appears immediately before V3EmitBtrSim's own vertex/edge
        // summary rather than being scrolled off by every per-phase trace above it.
        reportLastWriteWins();
        reportInternalExterns();
    }

    // True compile-time constant folding for a zero-parent constant value feeding a
    // "special" consumer (writeGuardp()!=nullptr or dynArrayVarp()!=nullptr) - used by
    // absorbConstantVertices() below in place of its ordinary absorbAsProducer()-based
    // path, which grows origs() and would corrupt the origs().size() invariant
    // V3BtrSimDEmitTask.cpp's buildReal() dispatch relies on to recognize a single-
    // statement dynamic-array access (matchWholeDynArrayAccess(), origs().size()==1) or
    // a guarded word-write run (matchDynArrayWordWriteRun(), origs().size()>1, matched
    // as a whole). Found via a real crash getting picorv32.v's own write-enable-gated
    // 'cpuregs[latched_rd] <= ...' (a shape absorbConstantVertices() predates - it was
    // Bug C's own fix, added before writeGuardp() existed) through Phase 6 - a zero-
    // parent constant ('latched_rd <= 0', one of several 'last write wins' arms for
    // that register) fed the guarded-write vertex as its own write-index dependency;
    // absorbing it in the ordinary way prepended an unrelated statement into the
    // guarded vertex's own origs(), so neither dispatch case matched anymore and the
    // vertex fell through to the plain per-statement path, which has no idea
    // writeGuardp() even exists - leaving its own graph edge with no local ever
    // declared for it. Confirmed via direct tracing (--debugi-V3BtrSimGraph), not
    // guessed: the guarded-write vertex's own origs() literally started with the
    // absorbed 'latched_rd <= 0' clone once this was traced through.
    //
    // The fix doesn't teach absorbConstantVertices() to avoid special consumers - that
    // would resurrect Bug C's own original deadlock for exactly this shape (a
    // permanently-constant value still needs a *fresh* value every time a recurring
    // consumer fires; leaving the edge alone forever doesn't provide that). Instead,
    // since a zero-parent vertex's own RHS is - by construction - built entirely from
    // constants (a real dependency would be a real in-edge), it is always safe to
    // inline a fresh clone of that RHS wherever the corresponding read occurs, needing
    // no runtime edge/local at all - a strictly *more* correct treatment of a true
    // compile-time constant than routing it through ordinary runtime machinery, and
    // one that can never disturb origs().size() for the consumer receiving it.
    //
    // Scope, documented rather than silently assumed: only a whole-variable edge from
    // a single-statement zero-parent vertex is handled - the shape this bug actually
    // needs. A resolved array-element/bit-range edge, or a multi-statement (coalesced)
    // zero-parent vertex, both fall to a clear UASSERT_OBJ rather than a silently-
    // wrong substitution.
    //
    // "Whole-variable" is *not* simply 'wordOffset==-1' - confirmed via direct tracing
    // on picorv32.v, not assumed: a cross-cycle register-read edge (m_pendingRegReads,
    // resolved at the very end of build()) records wordOffset==0 for a plain scalar
    // register (e.g. the shadow write-index '__VdlyDim0__picorv32.cpuregs__v0'), not
    // -1, even though it is by construction a whole (non-array) value - the same
    // ambiguity V3BtrSimDEmitTask.cpp's own elemFromWordOffset()/isArrayVar() already
    // resolve (a non-array variable's wordOffset is never actually meaningful,
    // whatever value it happens to hold). Mirrored here rather than shared via a
    // header, matching this file's own established per-file-duplication convention
    // for this exact class of small graph-query helper.
    bool substituteIsArrayVar(const AstVar* varp) const {
        return varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
    }
    void substituteConstantIntoSpecialConsumer(BtrSimTaskVertex* zerop, BtrSimTaskVertex* consumerp,
                                                const AstVar* varp, int wordOffset) {
        UASSERT_OBJ(!substituteIsArrayVar(varp), varp,
                    "ButterSim backend: constant-substitution into a special consumer only "
                    "supports a whole (non-array) variable so far");
        // Find, among zerop's own statement(s), the one that actually writes 'varp' -
        // confirmed a real, hit case on picorv32.v, not a hypothetical: a multi-
        // statement zerop can arise from an earlier round of this same pass (a chain -
        // A feeds B, B absorbed A first and became zero-parent itself, only *then*
        // reaching a special consumer), where each statement commits a *different*
        // variable. The specific edge being resolved here says exactly which one is
        // needed - searching by LHS identity rather than assuming origs().front() is
        // the right (or only) one.
        AstNodeAssign* assignp = nullptr;
        for (AstNode* const origp : zerop->origs()) {
            AstNodeAssign* const candp = VN_CAST(origp, NodeAssign);
            if (candp && VN_IS(candp->lhsp(), VarRef)
                && VN_AS(candp->lhsp(), VarRef)->varp() == varp) {
                assignp = candp;
                break;
            }
        }
        UASSERT_OBJ(assignp, zerop->origs().front(),
                    "ButterSim backend: no statement in this zero-parent vertex writes the "
                    "requested edge variable - inconsistent with the edge that fed "
                    "this call");
        AstNodeExpr* const valuep = assignp->rhsp();

        const auto substituteIn = [&](AstNode* targetp) {
            if (!targetp) return;
            // Discover first, mutate second - replacing a node from *within* the same
            // live foreach() that found it is a real, previously-confirmed use-after-
            // free hazard (see V3BtrSimDEmitTask.cpp's own collectVarRefOccurrences()/
            // cloneAndRewire() split, found via an actual crash on tests/rv32i/rv32i.v).
            std::vector<AstVarRef*> matches;
            targetp->foreach([&](AstVarRef* refp) {
                if (refp->varp() == varp && refp->access().isReadOrRW()) matches.push_back(refp);
            });
            for (AstVarRef* const refp : matches) {
                AstNode* const clonep = valuep->cloneTree(false);
                refp->replaceWith(clonep);
                VL_DO_DANGLING(refp->deleteTree(), refp);
            }
        };
        substituteIn(consumerp->writeGuardp());
        for (AstNode* const origp : consumerp->origs()) substituteIn(origp);
    }

    // Absorbs every #parents=0 vertex (a leaf whose own value has zero real
    // dependencies - e.g. a native word of a multi-arm override that resolved to an
    // unconditional constant across every arm reachable, or any other plain,
    // unconditional constant assign) into each of its real consumers, eliminating
    // both the edge and (once it has no real consumers left) the vertex itself.
    //
    // Found via a real, confirmed deadlock on tests/cache/cache.v, not guessed:
    // emitBootstrap() (V3EmitBtrSim.cpp) correctly seeds such a vertex's one-time
    // value at ts=0 - correct for a value genuinely needed only once - but when the
    // vertex's own *consumer* itself recurs every cycle (the ordinary case for
    // real per-cycle logic), that consumer needs a *fresh* push_args descriptor
    // every single cycle: the runtime's merge unit (btrsim_runtime.cpp's
    // tmu_worker()) keys strictly on (func_ptr, timestamp), not on whether the
    // value being delivered has changed. A one-time bootstrap only ever satisfies
    // the very first cycle's need - cycle 1 onward never receives that arg slot,
    // permanently deadlocking the consumer (and everything transitively
    // downstream of it). Confirmed via RT_DEBUG tracing: the consumer's own merge
    // entry sat forever at 'remaining_parents>0', missing exactly the slot(s)
    // sourced from a once-only-bootstrapped constant vertex.
    //
    // Deliberately its own unconditional pass, not folded into V3BtrSimDCoarsen's
    // later merge loop: that loop is bounded by --btrsim-min-parallelism (default
    // 256) - fine for an optional cost optimization, whereas constant-source
    // inlining is a correctness requirement that cannot depend on design size
    // trigger it (tests/cache/cache.v, at ~100 vertices, never comes close). Running
    // here, at the very end of build(), needs no tile/cost/critical-path/cycle
    // checks at all (unlike V3BtrSimDCoarsen's own tryFindCandidate()): eliminating
    // an edge and inlining a zero-dependency statement can never create a cycle,
    // never crosses a tile boundary (there's no cross-tile edge to begin with -
    // it's simply removed), and can only ever *shrink* both cost and depth
    // relative to keeping the edge.
    //
    // Looped until a full scan finds nothing left to absorb, not run once: a
    // chain (a constant feeding a second, otherwise-also-zero-parent vertex,
    // before *that* one reaches a real, non-constant consumer) can only become
    // absorbable one link at a time - the second link only becomes #parents=0
    // *after* the first link's own edge into it is removed, which happens in an
    // earlier round of this same loop, never within the same round (a vertex's
    // in-degree at the start of a round is always accurate for that round, so
    // two directly-chained zero-parent vertices can never coexist as candidates
    // in the same round to begin with). The whole graph is tiny at this point
    // (Phase 1, before Partition/Coarsen/fan-tree insertion all inflate vertex
    // count), so repeated full scans cost nothing worth avoiding.
    void absorbConstantVertices() {
        bool changed = true;
        while (changed) {
            changed = false;
            std::vector<BtrSimTaskVertex*> candidates;
            for (V3GraphVertex& vtx : m_graph.vertices()) {
                BtrSimTaskVertex* const vtxp = vtx.as<BtrSimTaskVertex>();
                if (vtxp->isSynthetic() || vtxp->dynArrayVarp()) continue;
                bool hasParent = false;
                for (const V3GraphEdge& e : vtxp->inEdges()) {
                    (void)e;
                    hasParent = true;
                    break;
                }
                if (!hasParent) candidates.push_back(vtxp);
            }
            for (BtrSimTaskVertex* const zerop : candidates) {
                std::vector<V3GraphEdge*> realConsumerEdges;
                bool hasSyntheticConsumer = false;
                for (V3GraphEdge& e : zerop->outEdges()) {
                    BtrSimTaskVertex* const consumerp = e.top()->as<BtrSimTaskVertex>();
                    // A synthetic consumer (most plausibly a SINK - a barrier/fan/DTT
                    // vertex is never a direct consumer of an ordinary Phase 1 edge at
                    // this point in the pipeline, those are all Phase 4 constructs)
                    // has no origs() to absorb into - left alone entirely (edge kept,
                    // zerop kept), relying on emitBootstrap()'s own existing, correct
                    // once-only handling for "a constant that only a SINK ever reads".
                    if (consumerp->isSynthetic()) {
                        hasSyntheticConsumer = true;
                        continue;
                    }
                    realConsumerEdges.push_back(&e);
                }
                if (realConsumerEdges.empty()) continue;
                UINFO(7, "absorbing constant vertex " << zerop->name() << " into "
                          << realConsumerEdges.size() << " real consumer(s)"
                          << (hasSyntheticConsumer ? " (also feeds a SINK - kept)" : ""));
                for (V3GraphEdge* const edgep : realConsumerEdges) {
                    BtrSimTaskVertex* const consumerp = edgep->top()->as<BtrSimTaskVertex>();
                    BtrSimTaskEdge* const dedgep = edgep->as<BtrSimTaskEdge>();
                    const AstVar* const edgeVarp = dedgep->var();
                    const int edgeWordOffset = dedgep->wordOffset();
                    VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
                    // A "special" consumer (a guarded dynamic-array write, or any
                    // vertex touching a dynamic array at all) has its own
                    // origs().size()-sensitive codegen dispatch (V3BtrSimDEmitTask.cpp's
                    // buildReal()) - growing its origs() via the ordinary path below
                    // would corrupt that invariant (see substituteConstantIntoSpecial
                    // Consumer()'s own comment - found via a real crash on
                    // picorv32.v, not guessed). Fold the constant in directly instead.
                    if (consumerp->writeGuardp() || consumerp->dynArrayVarp()) {
                        substituteConstantIntoSpecialConsumer(zerop, consumerp, edgeVarp,
                                                               edgeWordOffset);
                        continue;
                    }
                    // A fresh clone per consumer, via a throwaway vertex wrapping it -
                    // absorbAsProducer() (V3BtrSimGraph.h) already does exactly the
                    // "insert before, merge cost/flags" work needed, but only accepts
                    // an actual BtrSimTaskVertex* - cheaper and far less error-prone than
                    // duplicating its own logic here by hand for a vector<AstNode*>.
                    // Always clones (even for a lone consumer) rather than special-
                    // casing "give the last one the original, no copy" - zerop's own
                    // statements are always small (by construction: it has zero real
                    // dependencies), so the extra clone costs nothing worth avoiding
                    // in exchange for one uniform code path.
                    std::vector<AstNode*> clones;
                    clones.reserve(zerop->origs().size());
                    for (AstNode* const origp : zerop->origs()) {
                        clones.push_back(origp->cloneTree(false));
                    }
                    BtrSimTaskVertex* const tmpp = new BtrSimTaskVertex{&m_graph, clones};
                    tmpp->instrCost(zerop->instrCost());
                    tmpp->isRegCommit(zerop->isRegCommit());
                    tmpp->isIoTask(zerop->isIoTask());
                    tmpp->needsMainTile(zerop->needsMainTile());
                    // Inherited from the vertex being cloned, NOT from m_curEpoch: this runs
                    // long after the walk, where the "current" epoch is meaningless.
                    tmpp->epoch(zerop->epoch());
                    tmpp->triggerVecp(zerop->triggerVecp());
                    consumerp->absorbAsProducer(tmpp);
                    VL_DO_DANGLING(tmpp->unlinkDelete(&m_graph), tmpp);
                }
                if (!hasSyntheticConsumer) VL_DO_DANGLING(zerop->unlinkDelete(&m_graph), zerop);
                changed = true;
            }
        }
    }
};

// The canonical per-cycle phase order (V3Sched's own docs/internals.rst pseudocode:
// ico settles first, then act/nba iterate together, then obs/react for assertions).
// 'stl' (settle, used only once at time 0 to resolve initial X-propagation) is
// deliberately excluded - like static/initial/final/postponed, it is not part of the
// repeating per-cycle task graph ButterSim targets.
const char* const kPhaseOrder[] = {"ico", "act", "nba", "obs", "react"};

// AstNetlist::evalp() (the obvious way to find '_eval') is deliberately nulled out by
// Verilator itself before this pass ever runs (see Verilator.cpp: "These are no longer
// needed, remove references before CFunc inlining", right before V3InlineCFuncs). Worse,
// even if it survived, walking from '_eval' doesn't work anyway: '_eval' calls
// '_eval_phase__act' / '_eval_phase__nba' directly, and those dispatchers are themselves
// entryPoint()==true (confirmed via --dump-tree on a real design), so the "don't
// manually descend into other entry points" rule that is correct for e.g. V3LifePost
// (which visits every entry point as its own root already) would stop this pass right
// at the outer per-cycle dispatch layer, before ever reaching real leaf logic.
//
// So instead of walking from '_eval', find the phase-dispatch entry points directly by
// name and walk each one as its own root, in the fixed phase order above - the actual
// data dependencies between phases are captured via the variable read/write tracking in
// makeLeafVertex() regardless of call-graph shape, so nothing is lost by not modeling
// '_eval's own call sequencing as graph edges.
std::vector<AstCFunc*> findPhaseRoots(AstNetlist* netlistp) {
    std::unordered_map<string, AstCFunc*> found;
    for (AstNode* modp = netlistp->modulesp(); modp; modp = modp->nextp()) {
        for (AstNode* stmtp = VN_AS(modp, NodeModule)->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
            if (AstCFunc* const cfuncp = VN_CAST(stmtp, CFunc)) {
                if (cfuncp->entryPoint()
                    && (cfuncp->name().rfind("_eval_phase__", 0) == 0
                        || cfuncp->name().rfind("_eval_", 0) == 0)) {
                    found.emplace(cfuncp->name(), cfuncp);
                }
            }
        }
    }
    std::vector<AstCFunc*> roots;
    for (const char* tag : kPhaseOrder) {
        auto it = found.find(std::string{"_eval_phase__"} + tag);
        if (it == found.end()) it = found.find(std::string{"_eval_"} + tag);
        if (it != found.end()) roots.push_back(it->second);
    }
    return roots;
}

void collectReachableFuncScopes(AstCFunc* funcp, std::vector<AstCFunc*>& out,
                                std::unordered_set<AstCFunc*>& seen) {
    if (!funcp || !seen.insert(funcp).second) return;
    out.push_back(funcp);
    funcp->foreach([&](AstNodeCCall* callp) {
        AstCFunc* const calleep = callp->funcp();
        if (!calleep || calleep->entryPoint() || isDpiCall(callp) || isTriggerSchedFunc(calleep)) {
            return;
        }
        collectReachableFuncScopes(calleep, out, seen);
    });
}

AstConst* extractConstArrayElem(const AstConsArray* initp, int idx, AstNodeDType* elemDtp,
                                FileLine* fl) {
    if (initp) {
        if (AstNode* const valp = initp->valuep(static_cast<uint64_t>(idx))) {
            if (AstConst* const constp = VN_CAST(valp, Const)) {
                return constp->cloneTree(false);
            }
        }
    }
    V3Number zero{fl, elemDtp->width(), 0};
    AstConst* const c = new AstConst{fl, zero};
    c->dtypep(elemDtp);
    return c;
}

// Pre-normalizes AST idioms in reachable evaluation functions before dynamic-array
// classification and graph construction:
// 1. Replaces x-assign AstRand nodes (and wrapping AstExtend/AstExtendS) with deterministic 0.
// 2. Expands whole-variable AstConst writes to wide scalars (>64 bits) into per-word AstWordSel.
// 3. Inlines ConstPool (varp->isConst()) AstWordSel and AstArraySel reads into AstConst/AstCond.
// 4. Expands dynamic-index reads of constant-written combinational 1D unpacked arrays into
//    an AstCond mux over constant indices 0..N-1 so elements are tracked without a BARRIER cycle.
void flatten2DUnpackedArraysForBtrSim(AstNetlist* netlistp) {
    std::vector<AstVar*> candVars;
    netlistp->foreach([&](AstVar* varp) {
        if (varp->isConst() || varp->isParam() || varp->valuep() || !varp->dtypep()) return;
        const AstUnpackArrayDType* const outerDtp
            = VN_CAST(varp->dtypep()->skipRefp(), UnpackArrayDType);
        const AstUnpackArrayDType* const innerDtp
            = outerDtp ? VN_CAST(outerDtp->subDTypep()->skipRefp(), UnpackArrayDType) : nullptr;
        if (!innerDtp || VN_IS(innerDtp->subDTypep()->skipRefp(), UnpackArrayDType)) return;
        if (outerDtp->elementsConst() <= 0 || innerDtp->elementsConst() <= 0) return;
        candVars.push_back(varp);
    });
    if (candVars.empty()) return;

    for (AstVar* const varp : candVars) {
        bool allChained = true;
        std::vector<AstArraySel*> outerSels;
        std::vector<AstVarRef*> resetRefs;
        std::unordered_set<AstVar*> trigPrevPartners;
        netlistp->foreach([&](AstVarRef* refp) {
            if (refp->varp() != varp || !allChained) return;
            if (VN_IS(refp->backp(), CReset)) {
                resetRefs.push_back(refp);
                return;
            }
            if (AstCMethodHard* const cmhp = VN_CAST(refp->backp(), CMethodHard)) {
                resetRefs.push_back(refp);
                for (AstNode* const np : {cmhp->fromp(), cmhp->pinsp()}) {
                    if (AstVarRef* const orp = VN_CAST(np, VarRef)) {
                        if (orp->varp() && isTrigPrevVar(orp->varp())) {
                            trigPrevPartners.insert(orp->varp());
                        }
                    }
                }
                return;
            }
            if (const AstNodeAssign* const ap = VN_CAST(refp->backp(), NodeAssign)) {
                if (ap->lhsp() == refp && VN_IS(ap->rhsp(), CReset)) {
                    resetRefs.push_back(refp);
                    return;
                }
                if (const AstVarRef* const lrefp = VN_CAST(ap->lhsp(), VarRef)) {
                    if (ap->rhsp() == refp && lrefp->varp() && isTrigPrevVar(lrefp->varp())) {
                        resetRefs.push_back(refp);
                        trigPrevPartners.insert(lrefp->varp());
                        return;
                    }
                }
            }
            AstArraySel* const innerSelp = VN_CAST(refp->backp(), ArraySel);
            if (!innerSelp || innerSelp->fromp() != refp) { allChained = false; return; }
            AstArraySel* const outerSelp = VN_CAST(innerSelp->backp(), ArraySel);
            if (!outerSelp || outerSelp->fromp() != innerSelp) { allChained = false; return; }
            outerSels.push_back(outerSelp);
        });
        if (!allChained || outerSels.empty()) continue;

        const AstUnpackArrayDType* const outerDtp
            = VN_AS(varp->dtypep()->skipRefp(), UnpackArrayDType);
        const AstUnpackArrayDType* const innerDtp
            = VN_AS(outerDtp->subDTypep()->skipRefp(), UnpackArrayDType);
        const int n0 = outerDtp->elementsConst();
        const int n1 = innerDtp->elementsConst();
        FileLine* const vfl = varp->fileline();
        AstUnpackArrayDType* const flatDtp = new AstUnpackArrayDType{
            vfl, innerDtp->subDTypep(), new AstRange{vfl, n0 * n1 - 1, 0}};
        netlistp->typeTablep()->addTypesp(flatDtp);
        varp->dtypep(flatDtp);
        for (AstVarRef* const rrefp : resetRefs) rrefp->dtypep(flatDtp);
        for (AstVar* const tvp : trigPrevPartners) {
            tvp->dtypep(flatDtp);
            netlistp->foreach([&](AstVarRef* trefp) {
                if (trefp->varp() == tvp) trefp->dtypep(flatDtp);
            });
        }

        for (AstArraySel* const outerSelp : outerSels) {
            AstArraySel* const innerSelp = VN_AS(outerSelp->fromp(), ArraySel);
            AstVarRef* const refp = VN_AS(innerSelp->fromp(), VarRef)->cloneTree(false);
            refp->dtypep(flatDtp);
            AstNodeExpr* const idx0p = innerSelp->bitp()->unlinkFrBack();
            AstNodeExpr* const idx1p = outerSelp->bitp()->unlinkFrBack();
            FileLine* const fl = outerSelp->fileline();
            AstNodeExpr* flatIdxp = nullptr;
            const AstConst* const c0p = VN_CAST(idx0p, Const);
            const AstConst* const c1p = VN_CAST(idx1p, Const);
            if (c0p && c1p) {
                flatIdxp = new AstConst{
                    fl, V3Number{outerSelp, 32,
                                 static_cast<uint32_t>(c0p->toUInt() * n1 + c1p->toUInt())}};
                VL_DO_DANGLING(idx0p->deleteTree(), idx0p);
                VL_DO_DANGLING(idx1p->deleteTree(), idx1p);
            } else {
                AstNodeDType* const u32Dtp = outerSelp->findUInt32DType();
                AstNodeExpr* const idx0Extp
                    = c0p ? static_cast<AstNodeExpr*>(new AstConst{
                                fl, V3Number{outerSelp, 32, static_cast<uint32_t>(c0p->toUInt())}})
                          : (idx0p->width() < 32)
                                ? static_cast<AstNodeExpr*>(new AstCCast{fl, idx0p, 32})
                                : idx0p;
                if (c0p) VL_DO_DANGLING(idx0p->deleteTree(), idx0p);
                idx0Extp->dtypep(u32Dtp);
                AstNodeExpr* const idx1Extp
                    = c1p ? static_cast<AstNodeExpr*>(new AstConst{
                                fl, V3Number{outerSelp, 32, static_cast<uint32_t>(c1p->toUInt())}})
                          : (idx1p->width() < 32)
                                ? static_cast<AstNodeExpr*>(new AstCCast{fl, idx1p, 32})
                                : idx1p;
                if (c1p) VL_DO_DANGLING(idx1p->deleteTree(), idx1p);
                idx1Extp->dtypep(u32Dtp);
                AstConst* const strideConstp
                    = new AstConst{fl, V3Number{outerSelp, 32, static_cast<uint32_t>(n1)}};
                AstMul* const mulp = new AstMul{fl, idx0Extp, strideConstp};
                mulp->dtypep(u32Dtp);
                AstAdd* const addp = new AstAdd{fl, mulp, idx1Extp};
                addp->dtypep(u32Dtp);
                flatIdxp = addp;
            }
            AstArraySel* const newSelp = new AstArraySel{fl, refp, flatIdxp};
            newSelp->dtypep(outerSelp->dtypep());
            outerSelp->replaceWith(newSelp);
            VL_DO_DANGLING(outerSelp->deleteTree(), outerSelp);
        }
    }
}

AstJumpGo* findTrailingJumpGo(AstNode* headp, const AstJumpBlock* jumpp) {
    AstNode* lastp = headp;
    if (!lastp) return nullptr;
    while (lastp->nextp()) lastp = lastp->nextp();
    AstJumpGo* const gop = VN_CAST(lastp, JumpGo);
    return (gop && gop->blockp() == jumpp) ? gop : nullptr;
}

void flattenJumpBlockStmts(AstNode* headp, AstJumpBlock* jumpp) {
    for (AstNode* stmtp = headp; stmtp;) {
        if (AstJumpGo* const gop = VN_CAST(stmtp, JumpGo)) {
            if (gop->blockp() == jumpp) {
                if (gop->nextp()) {
                    AstNode* const deadp = gop->nextp()->unlinkFrBackWithNext();
                    VL_DO_DANGLING(deadp->deleteTree(), deadp);
                }
                break;
            }
        } else if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            flattenJumpBlockStmts(ifp->thensp(), jumpp);
            flattenJumpBlockStmts(ifp->elsesp(), jumpp);
            AstJumpGo* const thenGop = findTrailingJumpGo(ifp->thensp(), jumpp);
            AstJumpGo* const elseGop = findTrailingJumpGo(ifp->elsesp(), jumpp);
            if (thenGop && !elseGop) {
                VL_DO_DANGLING(thenGop->unlinkFrBack()->deleteTree(), thenGop);
                if (ifp->nextp()) {
                    AstNodeStmt* const restp = VN_AS(ifp->nextp()->unlinkFrBackWithNext(), NodeStmt);
                    ifp->addElsesp(restp);
                    flattenJumpBlockStmts(ifp->elsesp(), jumpp);
                }
                break;
            } else if (!thenGop && elseGop) {
                VL_DO_DANGLING(elseGop->unlinkFrBack()->deleteTree(), elseGop);
                if (ifp->nextp()) {
                    AstNodeStmt* const restp = VN_AS(ifp->nextp()->unlinkFrBackWithNext(), NodeStmt);
                    ifp->addThensp(restp);
                    flattenJumpBlockStmts(ifp->thensp(), jumpp);
                }
                break;
            } else if (thenGop && elseGop) {
                VL_DO_DANGLING(thenGop->unlinkFrBack()->deleteTree(), thenGop);
                VL_DO_DANGLING(elseGop->unlinkFrBack()->deleteTree(), elseGop);
                if (ifp->nextp()) {
                    AstNode* const deadp = ifp->nextp()->unlinkFrBackWithNext();
                    VL_DO_DANGLING(deadp->deleteTree(), deadp);
                }
                break;
            }
        }
        stmtp = stmtp->nextp();
    }
}

void flattenJumpBlocksInFunc(AstCFunc* funcp) {
    std::vector<AstVar*> stmtVars;
    if (funcp->stmtsp()) {
        funcp->stmtsp()->foreachAndNext([&](AstVar* varp) { stmtVars.push_back(varp); });
    }
    for (AstVar* const varp : stmtVars) {
        varp->unlinkFrBack();
        varp->funcLocal(true);
        funcp->addVarsp(varp);
    }

    std::vector<AstJumpBlock*> jumpBlocks;
    funcp->foreach([&](AstJumpBlock* jumpp) { jumpBlocks.push_back(jumpp); });
    for (auto it = jumpBlocks.rbegin(); it != jumpBlocks.rend(); ++it) {
        AstJumpBlock* const jumpp = *it;
        flattenJumpBlockStmts(jumpp->stmtsp(), jumpp);
        if (AstJumpGo* const endGop = findTrailingJumpGo(jumpp->stmtsp(), jumpp)) {
            VL_DO_DANGLING(endGop->unlinkFrBack()->deleteTree(), endGop);
        }
        if (!jumpp->exists([&](const AstJumpGo* gop) { return gop->blockp() == jumpp; })) {
            if (AstNode* const bodyp = jumpp->stmtsp()) {
                bodyp->unlinkFrBackWithNext();
                jumpp->replaceWith(bodyp);
            } else {
                jumpp->unlinkFrBack();
            }
            VL_DO_DANGLING(jumpp->deleteTree(), jumpp);
        }
    }
}

const AstNodeExpr* skipCast(const AstNodeExpr* exprp) {
    while (const AstCCast* const castp = VN_CAST(exprp, CCast)) exprp = castp->lhsp();
    return exprp;
}

void unrollConstBoundedLoopsInStmtList(AstNode* headp) {
    for (AstNode* stmtp = headp; stmtp;) {
        AstNode* const nextp = stmtp->nextp();
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            unrollConstBoundedLoopsInStmtList(ifp->thensp());
            unrollConstBoundedLoopsInStmtList(ifp->elsesp());
            stmtp = nextp;
            continue;
        }
        if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            if (!isInlinedTriggerSchedScope(scopep)) {
                unrollConstBoundedLoopsInStmtList(scopep->stmtsp());
            }
            stmtp = nextp;
            continue;
        }
        AstLoop* const loopp = VN_CAST(stmtp, Loop);
        if (!loopp || loopp->contsp()) {
            stmtp = nextp;
            continue;
        }
        unrollConstBoundedLoopsInStmtList(loopp->stmtsp());
        AstNode* firstp = loopp->stmtsp();
        while (firstp && VN_IS(firstp, Comment)) firstp = firstp->nextp();
        AstLoopTest* const testp = VN_CAST(firstp, LoopTest);
        if (!testp || testp->loopp() != loopp) {
            stmtp = nextp;
            continue;
        }
        AstNode* lastp = firstp;
        while (lastp->nextp()) lastp = lastp->nextp();
        const AstAssign* const stepAssignp = VN_CAST(lastp, Assign);
        const AstVarRef* const stepLhsRefp
            = stepAssignp ? VN_CAST(stepAssignp->lhsp(), VarRef) : nullptr;
        const AstAdd* const stepAddp = stepAssignp ? VN_CAST(stepAssignp->rhsp(), Add) : nullptr;
        if (!stepLhsRefp || !stepAddp) {
            stmtp = nextp;
            continue;
        }
        const AstVar* const kVarp = stepLhsRefp->varp();
        const AstNodeExpr* const addLp = skipCast(stepAddp->lhsp());
        const AstNodeExpr* const addRp = skipCast(stepAddp->rhsp());
        const AstConst* stepConstp = nullptr;
        const AstVarRef* const addLRefp = VN_CAST(addLp, VarRef);
        const AstVarRef* const addRRefp = VN_CAST(addRp, VarRef);
        if (addLRefp && addLRefp->varp() == kVarp) {
            stepConstp = VN_CAST(addRp, Const);
        } else if (addRRefp && addRRefp->varp() == kVarp) {
            stepConstp = VN_CAST(addLp, Const);
        }
        const int step = stepConstp ? stepConstp->toSInt() : 0;
        if (step <= 0) {
            stmtp = nextp;
            continue;
        }
        const AstNodeBiop* const cmpBiopp = VN_CAST(testp->condp(), NodeBiop);
        const bool isLt = VN_IS(cmpBiopp, Lt) || VN_IS(cmpBiopp, LtS);
        const bool isLte = VN_IS(cmpBiopp, Lte) || VN_IS(cmpBiopp, LteS);
        if (!isLt && !isLte) {
            stmtp = nextp;
            continue;
        }
        const AstVarRef* const cmpLhsRefp = VN_CAST(skipCast(cmpBiopp->lhsp()), VarRef);
        if (!cmpLhsRefp || cmpLhsRefp->varp() != kVarp) {
            stmtp = nextp;
            continue;
        }
        const AstNodeExpr* const cmpRhsp = skipCast(cmpBiopp->rhsp());
        const AstConst* boundConstp = VN_CAST(cmpRhsp, Const);
        const AstVarRef* const boundVarRefp = VN_CAST(cmpRhsp, VarRef);
        const AstVar* const lVarp = boundVarRefp ? boundVarRefp->varp() : nullptr;
        if (!boundConstp && !lVarp) {
            stmtp = nextp;
            continue;
        }
        const AstConst* kInitConstp = nullptr;
        bool kWrittenAfter = false;
        bool lWrittenAfter = false;
        for (AstNode* s = headp; s && s != loopp; s = s->nextp()) {
            const AstAssign* const ap = VN_CAST(s, Assign);
            const AstVarRef* const lr = ap ? VN_CAST(ap->lhsp(), VarRef) : nullptr;
            if (lr && lr->varp() == kVarp && VN_IS(ap->rhsp(), Const)) {
                kInitConstp = VN_AS(ap->rhsp(), Const);
                kWrittenAfter = false;
            } else if (s->exists([&](const AstVarRef* r) {
                           return r->access().isWriteOrRW() && r->varp() == kVarp;
                       })) {
                kWrittenAfter = true;
            }
            if (lVarp) {
                if (lr && lr->varp() == lVarp && VN_IS(ap->rhsp(), Const)) {
                    boundConstp = VN_AS(ap->rhsp(), Const);
                    lWrittenAfter = false;
                } else if (s->exists([&](const AstVarRef* r) {
                               return r->access().isWriteOrRW() && r->varp() == lVarp;
                           })) {
                    lWrittenAfter = true;
                }
            }
        }
        if (!kInitConstp || kWrittenAfter || !boundConstp || lWrittenAfter) {
            stmtp = nextp;
            continue;
        }
        bool bodyWritesKorL = false;
        for (AstNode* s = testp->nextp(); s && s != lastp; s = s->nextp()) {
            if (s->exists([&](const AstVarRef* r) {
                    return r->access().isWriteOrRW()
                           && (r->varp() == kVarp || (lVarp && r->varp() == lVarp));
                })) {
                bodyWritesKorL = true;
                break;
            }
        }
        if (bodyWritesKorL) {
            stmtp = nextp;
            continue;
        }
        const int kInit = kInitConstp->toSInt();
        const int lBound = boundConstp->toSInt();
        const int endExclusive = isLte ? (lBound + 1) : lBound;
        const int numIters = (endExclusive > kInit) ? ((endExclusive - kInit + step - 1) / step) : 0;
        if (numIters < 0 || numIters > 64) {
            stmtp = nextp;
            continue;
        }
        for (int val = kInit; isLte ? (val <= lBound) : (val < lBound); val += step) {
            for (AstNode* s = testp->nextp(); s && s != lastp; s = s->nextp()) {
                if (VN_IS(s, Comment)) continue;
                AstNode* const clonep = s->cloneTree(false);
                std::vector<AstVarRef*> klRefs;
                clonep->foreach([&](AstVarRef* r) {
                    if (r->access().isReadOnly()
                        && (r->varp() == kVarp || (lVarp && r->varp() == lVarp))) {
                        klRefs.push_back(r);
                    }
                });
                for (AstVarRef* const r : klRefs) {
                    const int cval = (r->varp() == kVarp) ? val : lBound;
                    AstConst* const cp
                        = new AstConst{r->fileline(), V3Number{r, r->width(), static_cast<uint32_t>(cval)}};
                    cp->dtypep(r->dtypep());
                    r->replaceWith(cp);
                    VL_DO_DANGLING(r->deleteTree(), r);
                }
                loopp->addHereThisAsNext(clonep);
            }
        }
        VL_DO_DANGLING(loopp->unlinkFrBack()->deleteTree(), loopp);
        stmtp = nextp;
    }
}

bool isBtrSimInternalSchedVar(const AstVar* varp) {
    const std::string& n = varp->name();
    return n.rfind("__Vdly", 0) == 0 || n.rfind("__Vtrig", 0) == 0 || n.rfind("__Vstl", 0) == 0
           || n.rfind("__Vico", 0) == 0 || n.rfind("__Vact", 0) == 0 || n.rfind("__Vnba", 0) == 0;
}

bool isTempOrFuncScratchVar(const AstVar* varp) {
    if (!varp || varp->btrsimClockedState() || varp->isPrimaryIO() || varp->isConst()) return false;
    if (!varp->dtypep() || VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) return false;
    if (isBtrSimInternalSchedVar(varp)) return false;
    const std::string& n = varp->name();
    return n.find("__Vtemp_") != std::string::npos || n.find("__Vfunc_") != std::string::npos;
}

void splitLocalLiveRangesAndSsaInStmtList(
    AstNode* headp, AstCFunc* funcp, AstNodeModule* topModp,
    const std::unordered_map<const AstVar*, int>& varFuncRefCount, int& uniqueSeq) {
    for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            splitLocalLiveRangesAndSsaInStmtList(ifp->thensp(), funcp, topModp, varFuncRefCount,
                                                 uniqueSeq);
            splitLocalLiveRangesAndSsaInStmtList(ifp->elsesp(), funcp, topModp, varFuncRefCount,
                                                 uniqueSeq);
        } else if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            if (!isInlinedTriggerSchedScope(scopep)) {
                splitLocalLiveRangesAndSsaInStmtList(scopep->stmtsp(), funcp, topModp,
                                                     varFuncRefCount, uniqueSeq);
            }
        }
    }

    // Pass A: Split disjoint live ranges of __Vtemp_* and __Vfunc_* scratch variables in headp.
    enum class ScratchState { UNSEEN, WRITTEN, READ_AFTER_WRITE };
    std::unordered_map<AstVar*, ScratchState> scratchState;
    std::unordered_map<AstVar*, std::vector<std::vector<AstVarRef*>>> scratchRanges;
    for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
        std::map<std::string, AstVar*> stmtScratchVars;
        stmtp->foreach([&](AstVarRef* refp) {
            AstVar* const vp = refp->varp();
            if (!isTempOrFuncScratchVar(vp)) return;
            stmtScratchVars.emplace(vp->name(), vp);
        });
        for (const auto& pair : stmtScratchVars) {
            AstVar* const varp = pair.second;
            auto& ranges = scratchRanges[varp];
            if (ranges.empty()) ranges.emplace_back();
            AstAssign* const topAp = VN_CAST(stmtp, Assign);
            AstVarRef* const topLhsRefp = topAp ? VN_CAST(topAp->lhsp(), VarRef) : nullptr;
            if (topLhsRefp && topLhsRefp->varp() == varp) {
                topAp->rhsp()->foreach([&](AstVarRef* r) {
                    if (r->varp() == varp) {
                        ranges.back().push_back(r);
                        if (scratchState[varp] == ScratchState::WRITTEN) {
                            scratchState[varp] = ScratchState::READ_AFTER_WRITE;
                        }
                    }
                });
                if (scratchState[varp] == ScratchState::READ_AFTER_WRITE) {
                    ranges.emplace_back();
                }
                ranges.back().push_back(topLhsRefp);
                scratchState[varp] = ScratchState::WRITTEN;
                continue;
            }
            bool writesVar = false;
            bool readsVar = false;
            bool seenAccess = false;
            bool firstAccessIsWrite = false;
            stmtp->foreach([&](AstVarRef* r) {
                if (r->varp() != varp) return;
                if (!seenAccess) {
                    seenAccess = true;
                    firstAccessIsWrite = r->access().isWriteOnly();
                }
                if (r->access().isWriteOrRW()) writesVar = true;
                if (r->access().isReadOrRW()) readsVar = true;
            });
            if (firstAccessIsWrite && scratchState[varp] == ScratchState::READ_AFTER_WRITE) {
                ranges.emplace_back();
                scratchState[varp] = ScratchState::WRITTEN;
            }
            stmtp->foreach([&](AstVarRef* r) {
                if (r->varp() == varp) ranges.back().push_back(r);
            });
            if (writesVar && scratchState[varp] == ScratchState::UNSEEN) {
                scratchState[varp] = ScratchState::WRITTEN;
            }
            if (readsVar && scratchState[varp] == ScratchState::WRITTEN) {
                scratchState[varp] = ScratchState::READ_AFTER_WRITE;
            }
        }
    }
    for (const auto& kv : scratchRanges) {
        AstVar* const varp = kv.first;
        const auto& ranges = kv.second;
        if (ranges.size() < 2) continue;
        for (size_t i = 0; i + 1 < ranges.size(); ++i) {
            if (ranges[i].empty()) continue;
            AstVar* const lrVarp = new AstVar{
                varp->fileline(), VVarType::BLOCKTEMP,
                varp->name() + "__btrsim_lr_" + std::to_string(++uniqueSeq), varp->dtypep()};
            if (varp->isFuncLocal()) {
                lrVarp->funcLocal(true);
                funcp->addVarsp(lrVarp);
            } else {
                topModp->addStmtsp(lrVarp);
            }
            for (AstVarRef* const refp : ranges[i]) {
                AstVarRef* const newRefp
                    = new AstVarRef{refp->fileline(), lrVarp, refp->access()};
                refp->replaceWith(newRefp);
                VL_DO_DANGLING(refp->deleteTree(), refp);
            }
        }
    }

    // Pass B: Top-level unconditional scalar dead-overwrite elimination and SSA renaming.
    std::map<std::string, AstVar*> headScalars;
    std::unordered_map<AstVar*, std::vector<AstAssign*>> topWritesByVar;
    for (AstNode* stmtp = headp; stmtp; stmtp = stmtp->nextp()) {
        if (AstAssign* const ap = VN_CAST(stmtp, Assign)) {
            if (AstVarRef* const lr = VN_CAST(ap->lhsp(), VarRef)) {
                AstVar* const varp = lr->varp();
                if (!varp || varp->btrsimClockedState() || varp->isPrimaryIO() || varp->isConst()) {
                    continue;
                }
                if (!varp->dtypep() || VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) {
                    continue;
                }
                if (edgeBitWidth(varp) > 64 || isBtrSimInternalSchedVar(varp)) continue;
                const auto it = varFuncRefCount.find(varp);
                if (it != varFuncRefCount.end() && it->second > 1 && !isTempOrFuncScratchVar(varp)) {
                    continue;
                }
                headScalars.emplace(varp->name(), varp);
                topWritesByVar[varp].push_back(ap);
            }
        }
    }
    for (const auto& pair : headScalars) {
        AstVar* const varp = pair.second;
        const std::vector<AstAssign*>& topWrites = topWritesByVar[varp];
        if (static_cast<int>(topWrites.size()) < 2) continue;
        int totalWritesInFunc = 0;
        int totalRefsInFunc = 0;
        if (funcp->stmtsp()) {
            funcp->stmtsp()->foreachAndNext([&](const AstVarRef* r) {
                if (r->varp() != varp) return;
                ++totalRefsInFunc;
                if (r->access().isWriteOrRW()) ++totalWritesInFunc;
            });
        }
        int totalWritesInHead = 0;
        int totalRefsInHead = 0;
        if (headp) {
            headp->foreachAndNext([&](const AstVarRef* r) {
                if (r->varp() != varp) return;
                ++totalRefsInHead;
                if (r->access().isWriteOrRW()) ++totalWritesInHead;
            });
        }

        // First: delete any top-level unconditional write s_i that has zero reads or writes of varp
        // before the next top-level unconditional write s_{i+1} (and s_{i+1}->rhsp() does not read varp).
        std::vector<AstAssign*> liveTopWrites;
        for (size_t i = 0; i < topWrites.size(); ++i) {
            AstAssign* const curp = topWrites[i];
            if (i + 1 < topWrites.size()) {
                AstAssign* const nxtp = topWrites[i + 1];
                bool touchedBetween = nxtp->rhsp()->exists([&](const AstVarRef* r) {
                    return r->varp() == varp;
                });
                for (AstNode* s = curp->nextp(); !touchedBetween && s && s != nxtp; s = s->nextp()) {
                    if (s->exists([&](const AstVarRef* r) { return r->varp() == varp; })) {
                        touchedBetween = true;
                    }
                }
                if (!touchedBetween) {
                    if (curp == headp) headp = curp->nextp();
                    VL_DO_DANGLING(curp->unlinkFrBack()->deleteTree(), curp);
                    --totalWritesInFunc;
                    --totalRefsInFunc;
                    --totalWritesInHead;
                    --totalRefsInHead;
                    continue;
                }
            }
            liveTopWrites.push_back(curp);
        }
        int writesBeforeFirst = 0;
        int readsBeforeFirst = 0;
        bool readBeforeFirstWrite = false;
        for (AstNode* s = headp; s && !liveTopWrites.empty() && s != liveTopWrites[0];
             s = s->nextp()) {
            s->foreach([&](const AstVarRef* r) {
                if (r->varp() != varp) return;
                if (r->access().isReadOrRW()) {
                    if (writesBeforeFirst == 0) readBeforeFirstWrite = true;
                    ++readsBeforeFirst;
                }
                if (r->access().isWriteOrRW()) ++writesBeforeFirst;
            });
        }
        const bool firstRhsReadsVar
            = !liveTopWrites.empty()
              && liveTopWrites[0]->rhsp()->exists(
                  [&](const AstVarRef* r) { return r->varp() == varp; });
        const bool hasPreSegment = (writesBeforeFirst > 0 || readsBeforeFirst > 0 || firstRhsReadsVar);
        const bool preSegmentValid
            = !hasPreSegment || (writesBeforeFirst > 0 && !readBeforeFirstWrite);
        const bool canSsaRename
            = static_cast<int>(liveTopWrites.size()) >= 2 && totalRefsInFunc == totalRefsInHead
              && (writesBeforeFirst + static_cast<int>(liveTopWrites.size()) == totalWritesInHead)
              && preSegmentValid;
        auto makeSsaVar = [&]() -> AstVar* {
            AstVar* const ssaVarp = new AstVar{
                varp->fileline(), VVarType::BLOCKTEMP,
                varp->name() + "__btrsim_ssa_" + std::to_string(++uniqueSeq), varp->dtypep()};
            if (varp->isFuncLocal()) {
                ssaVarp->funcLocal(true);
                funcp->addVarsp(ssaVarp);
            } else {
                topModp->addStmtsp(ssaVarp);
            }
            return ssaVarp;
        };
        auto rewriteRefsInNode = [&](AstNode* nodep, AstVar* ssaVarp) {
            std::vector<AstVarRef*> refs;
            nodep->foreach([&](AstVarRef* r) {
                if (r->varp() == varp) refs.push_back(r);
            });
            for (AstVarRef* const r : refs) {
                r->replaceWith(new AstVarRef{r->fileline(), ssaVarp, r->access()});
                VL_DO_DANGLING(r->deleteTree(), r);
            }
        };
        if (canSsaRename) {
            if (hasPreSegment) {
                AstVar* const preVarp = makeSsaVar();
                for (AstNode* s = headp; s && s != liveTopWrites[0]; s = s->nextp()) {
                    rewriteRefsInNode(s, preVarp);
                }
                rewriteRefsInNode(liveTopWrites[0]->rhsp(), preVarp);
            }
            for (size_t i = 0; i + 1 < liveTopWrites.size(); ++i) {
                AstVar* const ssaVarp = makeSsaVar();
                rewriteRefsInNode(liveTopWrites[i]->lhsp(), ssaVarp);
                for (AstNode* s = liveTopWrites[i]->nextp(); s && s != liveTopWrites[i + 1];
                     s = s->nextp()) {
                    rewriteRefsInNode(s, ssaVarp);
                }
                rewriteRefsInNode(liveTopWrites[i + 1]->rhsp(), ssaVarp);
            }
        }
    }
}

void mergeConsecutiveLeafCCallsInList(AstNode* headp,
                                      const std::unordered_map<const AstCFunc*, int>& callCount,
                                      int& mergeSeq) {
    auto getMergeableCallee = [&](AstNode* s) -> AstCFunc* {
        const AstStmtExpr* const sep = VN_CAST(s, StmtExpr);
        const AstNodeCCall* const callp = sep ? VN_CAST(sep->exprp(), NodeCCall) : nullptr;
        if (!callp || callp->argsp()) return nullptr;
        AstCFunc* const fp = callp->funcp();
        if (!fp || fp->entryPoint() || fp->dpiImportWrapper() || fp->dpiExportDispatcher()
            || isTriggerSchedFunc(fp) || fp->rtnTypeVoid() != "void"
            || fp->name().find("_nba_sequent") == std::string::npos) {
            return nullptr;
        }
        AstIf* const onlyIfp = VN_CAST(fp->stmtsp(), If);
        if (!onlyIfp || onlyIfp->nextp() || onlyIfp->elsesp()) return nullptr;
        if (onlyIfp->exists([](const AstVarRef* r) {
                return r->varp() && r->varp()->name().rfind("__Vdly", 0) == 0;
            })) {
            return nullptr;
        }
        const auto it = callCount.find(fp);
        if (it == callCount.end() || it->second != 1) return nullptr;
        return fp;
    };
    for (AstNode* stmtp = headp; stmtp;) {
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            mergeConsecutiveLeafCCallsInList(ifp->thensp(), callCount, mergeSeq);
            mergeConsecutiveLeafCCallsInList(ifp->elsesp(), callCount, mergeSeq);
            stmtp = stmtp->nextp();
            continue;
        }
        if (AstCLocalScope* const scopep = VN_CAST(stmtp, CLocalScope)) {
            mergeConsecutiveLeafCCallsInList(scopep->stmtsp(), callCount, mergeSeq);
            stmtp = stmtp->nextp();
            continue;
        }
        if (AstNodeBlock* const blockp = VN_CAST(stmtp, NodeBlock)) {
            mergeConsecutiveLeafCCallsInList(blockp->stmtsp(), callCount, mergeSeq);
            stmtp = stmtp->nextp();
            continue;
        }
        AstCFunc* const firstFp = getMergeableCallee(stmtp);
        if (!firstFp) {
            stmtp = stmtp->nextp();
            continue;
        }
        std::unordered_set<std::string> localNames;
        for (AstNode* np = firstFp->varsp(); np; np = np->nextp()) {
            if (const AstVar* const vp = VN_CAST(np, Var)) localNames.insert(vp->name());
        }
        while (stmtp->nextp()) {
            AstNode* const nextStmtp = stmtp->nextp();
            AstCFunc* const nextFp = getMergeableCallee(nextStmtp);
            if (!nextFp || nextFp == firstFp) break;
            ++mergeSeq;
            for (AstNode *np = nextFp->varsp(), *nextp; np; np = nextp) {
                nextp = np->nextp();
                np->unlinkFrBack();
                if (AstVar* const vp = VN_CAST(np, Var)) {
                    if (!localNames.insert(vp->name()).second) {
                        vp->name(vp->name() + "__m" + std::to_string(mergeSeq));
                    }
                    firstFp->addVarsp(vp);
                } else {
                    firstFp->addStmtsp(VN_AS(np, NodeStmt));
                }
            }
            if (AstNodeStmt* const bodyp = nextFp->stmtsp()) {
                bodyp->unlinkFrBackWithNext();
                firstFp->addStmtsp(bodyp);
            }
            VL_DO_DANGLING(nextStmtp->unlinkFrBack()->deleteTree(), nextStmtp);
        }
        stmtp = stmtp->nextp();
    }
}

bool exprIsMultipleOfStride(const AstNodeExpr* exprp, int stride, int maxBit) {
    if (!exprp || stride <= 1) return true;
    if (const AstConst* const cp = VN_CAST(exprp, Const)) return (cp->toUInt() % stride) == 0;
    if (const AstMul* const mp = VN_CAST(exprp, Mul)) {
        return exprIsMultipleOfStride(mp->lhsp(), stride, maxBit)
               || exprIsMultipleOfStride(mp->rhsp(), stride, maxBit);
    }
    if (const AstShiftL* const sp = VN_CAST(exprp, ShiftL)) {
        if (const AstConst* const cp = VN_CAST(sp->rhsp(), Const)) {
            if (cp->toUInt() < 31 && ((1U << cp->toUInt()) % stride) == 0) return true;
        }
        return exprIsMultipleOfStride(sp->lhsp(), stride, maxBit);
    }
    if (const AstAnd* const ap = VN_CAST(exprp, And)) {
        const bool isPow2 = (stride & (stride - 1)) == 0;
        const AstConst* const lc = VN_CAST(ap->lhsp(), Const);
        const AstConst* const rc = VN_CAST(ap->rhsp(), Const);
        if (isPow2 && lc && (lc->toUInt() & static_cast<uint32_t>(stride - 1)) == 0) return true;
        if (isPow2 && rc && (rc->toUInt() & static_cast<uint32_t>(stride - 1)) == 0) return true;
        if (lc && ((lc->toUInt() + 1U) & lc->toUInt()) == 0
            && static_cast<int>(lc->toUInt()) >= maxBit - stride) {
            return exprIsMultipleOfStride(ap->rhsp(), stride, maxBit);
        }
        if (rc && ((rc->toUInt() + 1U) & rc->toUInt()) == 0
            && static_cast<int>(rc->toUInt()) >= maxBit - stride) {
            return exprIsMultipleOfStride(ap->lhsp(), stride, maxBit);
        }
    }
    if (const AstAdd* const ap = VN_CAST(exprp, Add)) {
        return exprIsMultipleOfStride(ap->lhsp(), stride, maxBit)
               && exprIsMultipleOfStride(ap->rhsp(), stride, maxBit);
    }
    if (const AstSub* const sp = VN_CAST(exprp, Sub)) {
        return exprIsMultipleOfStride(sp->lhsp(), stride, maxBit)
               && exprIsMultipleOfStride(sp->rhsp(), stride, maxBit);
    }
    if (const AstOr* const op = VN_CAST(exprp, Or)) {
        return exprIsMultipleOfStride(op->lhsp(), stride, maxBit)
               && exprIsMultipleOfStride(op->rhsp(), stride, maxBit);
    }
    if (const AstXor* const xp = VN_CAST(exprp, Xor)) {
        return exprIsMultipleOfStride(xp->lhsp(), stride, maxBit)
               && exprIsMultipleOfStride(xp->rhsp(), stride, maxBit);
    }
    if (const AstConcat* const cp = VN_CAST(exprp, Concat)) {
        const int rw = cp->rhsp()->width();
        const bool lhsShiftedAligned
            = (rw < 31 && ((1U << rw) % static_cast<uint32_t>(stride)) == 0)
              || exprIsMultipleOfStride(cp->lhsp(), stride, maxBit);
        return lhsShiftedAligned && exprIsMultipleOfStride(cp->rhsp(), stride, maxBit);
    }
    if (const AstCCast* const cp = VN_CAST(exprp, CCast)) {
        return exprIsMultipleOfStride(cp->lhsp(), stride, maxBit);
    }
    return false;
}

AstNodeExpr* btrsimWordSelFromRhs(FileLine* fl, AstNodeExpr* rhsp, int word,
                                const std::unordered_map<int, AstNodeExpr*>& tempWordExpr,
                                AstNodeDType* u32Dtp) {
    if (word < 0 || word >= rhsp->widthWords()) {
        return new AstConst{fl, AstConst::SizedEData{}, 0U};
    }
    const auto it = tempWordExpr.find(word);
    if (it != tempWordExpr.end()) return it->second->cloneTreePure(false);
    if (rhsp->isWide()) {
        AstWordSel* const wselp = new AstWordSel{
            fl, rhsp->cloneTreePure(false),
            new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(word)}};
        wselp->dtypep(u32Dtp);
        return wselp;
    }
    if (rhsp->isQuad() && word == 0) {
        AstCCast* const cp = new AstCCast{fl, rhsp->cloneTreePure(false), 32};
        cp->dtypep(u32Dtp);
        return cp;
    }
    if (rhsp->isQuad() && word == 1) {
        AstShiftR* const srp = new AstShiftR{
            fl, rhsp->cloneTreePure(false), new AstConst{fl, AstConst::SizedEData{}, 32U}, 64};
        AstCCast* const cp = new AstCCast{fl, srp, 32};
        cp->dtypep(u32Dtp);
        return cp;
    }
    if (!rhsp->isWide() && !rhsp->isQuad() && word == 0) {
        return rhsp->cloneTreePure(false);
    }
    return new AstConst{fl, AstConst::SizedEData{}, 0U};
}

AstNodeExpr* btrsimWordGrabShift(FileLine* fl, int word, AstNodeExpr* rhsp, int shift,
                               const std::unordered_map<int, AstNodeExpr*>& tempWordExpr,
                               AstNodeDType* u32Dtp) {
    const int othword = word - shift / 32;
    AstNodeExpr* const lop = btrsimWordSelFromRhs(fl, rhsp, othword, tempWordExpr, u32Dtp);
    const uint32_t loShift = static_cast<uint32_t>(shift & 31);
    if (!loShift) return lop;
    AstNodeExpr* const hip = btrsimWordSelFromRhs(fl, rhsp, othword - 1, tempWordExpr, u32Dtp);
    const uint32_t hiShift = 32U - loShift;
    AstShiftR* const srp
        = new AstShiftR{fl, hip, new AstConst{fl, AstConst::SizedEData{}, hiShift}, 32};
    srp->dtypep(u32Dtp);
    AstShiftL* const slp
        = new AstShiftL{fl, lop, new AstConst{fl, AstConst::SizedEData{}, loShift}, 32};
    slp->dtypep(u32Dtp);
    AstOr* const orp = new AstOr{fl, srp, slp};
    orp->dtypep(u32Dtp);
    return orp;
}

void expandWideDynamicLhsSelectsInFunc(AstCFunc* funcp, AstNetlist* netlistp) {
    AstNodeDType* const u32Dtp = netlistp->findBitDType(32, 32, VSigning::UNSIGNED);
    std::vector<AstNodeAssign*> dynSelAssigns;
    std::vector<AstNodeAssign*> dynWordAssigns;
    funcp->foreach([&](AstNodeAssign* assignp) {
        if (AstSel* const selp = VN_CAST(assignp->lhsp(), Sel)) {
            if (selp->fromp()->isWide() && !VN_IS(selp->lsbp(), Const)
                && VN_IS(selp->fromp(), VarRef)) {
                dynSelAssigns.push_back(assignp);
            }
        } else if (AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel)) {
            if (wselp->fromp()->isWide() && !VN_IS(wselp->bitp(), Const)
                && VN_IS(wselp->fromp(), VarRef)) {
                dynWordAssigns.push_back(assignp);
            }
        }
    });
    for (AstNodeAssign* const assignp : dynWordAssigns) {
        AstWordSel* const wselp = VN_AS(assignp->lhsp(), WordSel);
        AstVar* const destVarp = VN_AS(wselp->fromp(), VarRef)->varp();
        AstNodeExpr* const dynIdxp = wselp->bitp();
        FileLine* const fl = assignp->fileline();
        const int numWords = destVarp->widthWords();
        for (int w = 0; w < numWords; ++w) {
            AstEq* const condp = new AstEq{
                fl, dynIdxp->cloneTreePure(false),
                new AstConst{fl, V3Number{dynIdxp, dynIdxp->width(), static_cast<uint32_t>(w)}}};
            AstWordSel* const lhsWp
                = new AstWordSel{fl, new AstVarRef{fl, destVarp, VAccess::WRITE},
                                 new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)}};
            lhsWp->dtypep(u32Dtp);
            AstNodeExpr* const rhsWp = assignp->rhsp()->cloneTreePure(false);
            rhsWp->foreach([&](AstWordSel* rwselp) {
                AstVarRef* const rrefp = VN_CAST(rwselp->fromp(), VarRef);
                if (rrefp && rrefp->varp() == destVarp && !VN_IS(rwselp->bitp(), Const)) {
                    AstNode* const oldBitp = rwselp->bitp();
                    oldBitp->replaceWith(
                        new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)});
                    VL_DO_DANGLING(oldBitp->deleteTree(), oldBitp);
                }
            });
            AstWordSel* const oldWselp
                = new AstWordSel{fl, new AstVarRef{fl, destVarp, VAccess::READ},
                                 new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)}};
            oldWselp->dtypep(u32Dtp);
            AstCond* const muxWp = new AstCond{fl, condp, rhsWp, oldWselp};
            muxWp->dtypep(u32Dtp);
            AstNodeAssign* const newAssignp
                = VN_IS(assignp, AssignDly)
                      ? static_cast<AstNodeAssign*>(new AstAssignDly{fl, lhsWp, muxWp})
                      : static_cast<AstNodeAssign*>(new AstAssign{fl, lhsWp, muxWp});
            assignp->addHereThisAsNext(newAssignp);
        }
        VL_DO_DANGLING(assignp->unlinkFrBack()->deleteTree(), assignp);
    }
    for (AstNodeAssign* const assignp : dynSelAssigns) {
        AstSel* const selp = VN_AS(assignp->lhsp(), Sel);
        AstVar* const destVarp = VN_AS(selp->fromp(), VarRef)->varp();
        AstNodeExpr* const dynLsbp = selp->lsbp();
        AstNodeExpr* const rhsp = assignp->rhsp();
        FileLine* const fl = assignp->fileline();
        const int W = destVarp->widthMin();
        const int numWords = destVarp->widthWords();
        const int S = selp->widthConst();
        if (S <= 0 || S > W) continue;
        std::unordered_map<int, AstNodeExpr*> tempWordExpr;
        std::vector<AstNode*> tempWordStmts;
        if (const AstVarRef* const rhsRefp = VN_CAST(rhsp, VarRef)) {
            const AstVar* const tvp = rhsRefp->varp();
            if (tvp && (tvp->isFuncLocal() || isTempOrFuncScratchVar(tvp))) {
                for (AstNode* prevp = assignp->backp(); prevp && prevp != assignp;
                     prevp = prevp->backp()) {
                    if (prevp->nextp() != (tempWordStmts.empty() ? assignp : tempWordStmts.back()))
                        break;
                    AstNodeAssign* const pa = VN_CAST(prevp, NodeAssign);
                    AstWordSel* const pws = pa ? VN_CAST(pa->lhsp(), WordSel) : nullptr;
                    const AstVarRef* const pvr = pws ? VN_CAST(pws->fromp(), VarRef) : nullptr;
                    const AstConst* const pc = pws ? VN_CAST(pws->bitp(), Const) : nullptr;
                    if (!pvr || pvr->varp() != tvp || !pc) break;
                    tempWordExpr[pc->toSInt()] = pa->rhsp();
                    tempWordStmts.push_back(prevp);
                }
            }
        }
        int stride = 1;
        for (const int cand : {S, 64, 32, 16, 8, 4, 2, 1}) {
            if (cand > 1 && (S % cand) == 0 && exprIsMultipleOfStride(dynLsbp, cand, W)) {
                stride = cand;
                break;
            }
        }
        for (int w = 0; w < numWords; ++w) {
            AstNodeExpr* wordExprp = nullptr;
            for (int lsb = 0; lsb <= W - S; lsb += stride) {
                const int msb = lsb + S - 1;
                if (msb < 32 * w || lsb > 32 * w + 31) continue;
                const int loBit = std::max(0, lsb - 32 * w);
                const int hiBit = std::min(31, msb - 32 * w);
                const int bitCnt = hiBit - loBit + 1;
                const uint32_t validMask
                    = (w == numWords - 1 && (W & 31) != 0) ? ((1U << (W & 31)) - 1U) : 0xffffffffU;
                const uint32_t setMask
                    = ((bitCnt >= 32) ? 0xffffffffU : (((1U << bitCnt) - 1U) << loBit)) & validMask;
                const uint32_t keepMask = (~setMask) & validMask;
                AstNodeExpr* newWp = btrsimWordGrabShift(fl, w, rhsp, lsb, tempWordExpr, u32Dtp);
                if (setMask != 0xffffffffU) {
                    newWp = new AstAnd{fl, newWp, new AstConst{fl, AstConst::SizedEData{}, setMask}};
                    newWp->dtypep(u32Dtp);
                }
                if (keepMask != 0U) {
                    AstWordSel* const oldWselp = new AstWordSel{
                        fl, new AstVarRef{fl, destVarp, VAccess::READ},
                        new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)}};
                    oldWselp->dtypep(u32Dtp);
                    AstAnd* const oldWp = new AstAnd{
                        fl, oldWselp, new AstConst{fl, AstConst::SizedEData{}, keepMask}};
                    oldWp->dtypep(u32Dtp);
                    newWp = new AstOr{fl, oldWp, newWp};
                    newWp->dtypep(u32Dtp);
                }
                if (!wordExprp) {
                    AstWordSel* const baseOldp = new AstWordSel{
                        fl, new AstVarRef{fl, destVarp, VAccess::READ},
                        new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)}};
                    baseOldp->dtypep(u32Dtp);
                    wordExprp = baseOldp;
                }
                AstEq* const condp = new AstEq{
                    fl, dynLsbp->cloneTreePure(false),
                    new AstConst{fl, V3Number{dynLsbp, dynLsbp->width(), static_cast<uint32_t>(lsb)}}};
                wordExprp = new AstCond{fl, condp, newWp, wordExprp};
                wordExprp->dtypep(u32Dtp);
            }
            if (wordExprp) {
                AstWordSel* const lhsWp = new AstWordSel{
                    fl, new AstVarRef{fl, destVarp, VAccess::WRITE},
                    new AstConst{fl, AstConst::SizedEData{}, static_cast<uint32_t>(w)}};
                lhsWp->dtypep(u32Dtp);
                AstNodeAssign* const wAssignp
                    = VN_IS(assignp, AssignDly)
                          ? static_cast<AstNodeAssign*>(new AstAssignDly{fl, lhsWp, wordExprp})
                          : static_cast<AstNodeAssign*>(new AstAssign{fl, lhsWp, wordExprp});
                assignp->addHereThisAsNext(wAssignp);
            }
        }
        VL_DO_DANGLING(assignp->unlinkFrBack()->deleteTree(), assignp);
        for (AstNode* const tp : tempWordStmts) VL_DO_DANGLING(tp->unlinkFrBack()->deleteTree(), tp);
    }
}

void preprocessNetlistForBtrSim(AstNetlist* netlistp, const std::vector<AstCFunc*>& phaseRoots,
                              std::unordered_set<const AstVar*>& expandedCombArrays) {
    std::vector<AstCFunc*> scopes;
    std::unordered_set<AstCFunc*> seenScopes;
    for (AstCFunc* const rootp : phaseRoots) collectReachableFuncScopes(rootp, scopes, seenScopes);
    std::vector<AstCFunc*> initScopes;
    std::unordered_set<AstCFunc*> seenInitScopes;
    for (AstNode* np = netlistp->topModulep()->stmtsp(); np; np = np->nextp()) {
        if (AstCFunc* const fp = VN_CAST(np, CFunc)) {
            if (fp->name().rfind("_eval_initial", 0) == 0
                || fp->name().rfind("_eval_static", 0) == 0) {
                collectReachableFuncScopes(fp, initScopes, seenInitScopes);
            }
        }
    }
    for (AstCFunc* const funcp : scopes) {
        for (AstNode *np = funcp->varsp(), *nextp; np; np = nextp) {
            nextp = np->nextp();
            if (!VN_IS(np, Var)) VL_DO_DANGLING(np->unlinkFrBack()->deleteTree(), np);
        }
    }

    // 0a. Descope interface/sub-cell AstVarRefs with non-'this' selfPointer() (or inside
    // sub-cell AstCFuncs called with a non-'this' AstCCall::selfPointer()) into distinct
    // per-instance AstVars on topModulep so multiple instances of an AstIface do not alias.
    std::vector<AstCFunc*> descopeScopes = scopes;
    descopeScopes.insert(descopeScopes.end(), initScopes.begin(), initScopes.end());
    std::unordered_map<const AstCFunc*, std::string> funcSelfPtr;
    std::map<std::pair<AstCFunc*, std::string>, AstCFunc*> instFuncClones;
    int instCloneSeq = 0;
    for (size_t si = 0; si < descopeScopes.size(); ++si) {
        AstCFunc* const funcp = descopeScopes[si];
        const auto callerIt = funcSelfPtr.find(funcp);
        const std::string callerSp = (callerIt != funcSelfPtr.end()) ? callerIt->second : "";
        funcp->foreach([&](AstCCall* callp) {
            AstCFunc* const origFp = callp->funcp();
            if (!origFp) return;
            const std::string& rawCsp = callp->selfPointer().asString();
            const std::string csp
                = (rawCsp.empty() || rawCsp == "this") ? callerSp : rawCsp;
            if (!csp.empty() && csp != "this" && csp != "(&vlSymsp->TOP)"
                && csp != "(&vlSymsp->vlInst.TOP)") {
                AstCFunc*& targetFp = instFuncClones[{origFp, csp}];
                if (!targetFp) {
                    if (funcSelfPtr.find(origFp) == funcSelfPtr.end()) {
                        targetFp = origFp;
                    } else {
                        targetFp = origFp->cloneTree(false);
                        targetFp->name(origFp->name() + "__inst" + std::to_string(++instCloneSeq));
                        origFp->addNextHere(targetFp);
                        // Verilator 5.055 places inlined callee locals inside AstCLocalScope::varsp()
                        // as well as AstCFunc::varsp(); collect all AstVars in deterministic preorder
                        // across both trees so every cloned local (and AstVarRef to it) is remapped.
                        std::vector<const AstVar*> origVars;
                        std::vector<AstVar*> cloneVars;
                        origFp->foreach([&](const AstVar* ovp) { origVars.push_back(ovp); });
                        targetFp->foreach([&](AstVar* cvp) { cloneVars.push_back(cvp); });
                        std::unordered_map<const AstVar*, AstVar*> localVarMap;
                        for (size_t vi = 0; vi < origVars.size() && vi < cloneVars.size(); ++vi) {
                            localVarMap[origVars[vi]] = cloneVars[vi];
                        }
                        targetFp->foreach([&](AstVarRef* refp) {
                            const auto it = localVarMap.find(refp->varp());
                            if (it != localVarMap.end()) refp->varp(it->second);
                        });
                        descopeScopes.push_back(targetFp);
                        if (seenScopes.count(origFp)) {
                            scopes.push_back(targetFp);
                            seenScopes.insert(targetFp);
                        } else {
                            initScopes.push_back(targetFp);
                            seenInitScopes.insert(targetFp);
                        }
                    }
                    funcSelfPtr[targetFp] = csp;
                }
                callp->funcp(targetFp);
                callp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
            }
        });
    }
    std::map<std::pair<AstVar*, std::string>, AstVar*> ifaceInstVars;
    for (AstCFunc* const funcp : descopeScopes) {
        const auto fspIt = funcSelfPtr.find(funcp);
        const std::string& fsp = (fspIt != funcSelfPtr.end()) ? fspIt->second : std::string{};
        funcp->foreach([&](AstVarRef* refp) {
            AstVar* const varp = refp->varp();
            if (!varp || varp->isFuncLocal() || varp->isConst()) return;
            const std::string& rsp = refp->selfPointer().asString();
            const std::string& sp = (rsp.empty() || rsp == "this") ? fsp : rsp;
            const bool isTopSp = (sp == "(&vlSymsp->TOP)" || sp == "(&vlSymsp->vlInst.TOP)");
            if (sp.empty() || sp == "this" || isTopSp || varp->isPrimaryIO()) {
                if (rsp == "(&vlSymsp->TOP)" || rsp == "(&vlSymsp->vlInst.TOP)"
                    || varp->isPrimaryIO()) {
                    refp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
                }
                return;
            }
            const auto key = std::make_pair(varp, sp);
            AstVar*& newVarp = ifaceInstVars[key];
            if (!newVarp) {
                std::string cleanSp;
                cleanSp.reserve(sp.size());
                for (const char c : sp) {
                    if (std::isalnum(static_cast<unsigned char>(c)) || c == '_') {
                        cleanSp.push_back(c);
                    }
                }
                newVarp = new AstVar{varp->fileline(), VVarType::MODULETEMP,
                                     cleanSp + "__DOT__" + varp->name(), varp->dtypep()};
                if (varp->btrsimClockedState()) newVarp->btrsimClockedState(true);
                if (varp->isLatched()) newVarp->isLatched(true);
                netlistp->topModulep()->addStmtsp(newVarp);
            }
            refp->varp(newVarp);
            refp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
        });
    }
    std::unordered_map<const AstCFunc*, int> cfuncCallCounts;
    for (AstCFunc* const funcp : scopes) {
        funcp->foreach([&](const AstCCall* callp) {
            if (callp->funcp()) ++cfuncCallCounts[callp->funcp()];
        });
    }
    int mergeCallSeq = 0;
    for (AstCFunc* const funcp : scopes) {
        mergeConsecutiveLeafCCallsInList(funcp->stmtsp(), cfuncCallCounts, mergeCallSeq);
    }
    if (mergeCallSeq > 0) {
        scopes.clear();
        seenScopes.clear();
        for (AstCFunc* const rootp : phaseRoots) {
            collectReachableFuncScopes(rootp, scopes, seenScopes);
        }
    }

    flatten2DUnpackedArraysForBtrSim(netlistp);

    // 0a2. Migrate V3Delayed scalar ShadowVar pre-assignments ('__Vdly__X = X;') split by
    // V3SplitCFuncs into an earlier _nba_sequent function to the top of the sole later
    // _nba_sequent function that updates and commits '__Vdly__X'.
    {
        std::unordered_map<const AstCFunc*, size_t> scopeIdx;
        std::unordered_map<AstVar*, std::unordered_map<AstCFunc*, int>> vdlyScopeRefs;
        std::unordered_map<AstVar*, std::unordered_map<AstCFunc*, int>> vdlyScopeWrites;
        std::unordered_map<AstVar*, std::pair<AstCFunc*, AstAssign*>> vdlyPreAssign;
        for (size_t i = 0; i < scopes.size(); ++i) {
            AstCFunc* const funcp = scopes[i];
            scopeIdx[funcp] = i;
            funcp->foreach([&](AstVarRef* refp) {
                AstVar* const vp = refp->varp();
                if (vp && vp->name().find("__Vdly__") != std::string::npos) {
                    ++vdlyScopeRefs[vp][funcp];
                    if (refp->access().isWriteOrRW()) ++vdlyScopeWrites[vp][funcp];
                }
            });
            for (AstNode* sp = funcp->stmtsp(); sp; sp = sp->nextp()) {
                AstAssign* const ap = VN_CAST(sp, Assign);
                const AstVarRef* const lr = ap ? VN_CAST(ap->lhsp(), VarRef) : nullptr;
                const AstVarRef* const rr = ap ? VN_CAST(ap->rhsp(), VarRef) : nullptr;
                if (lr && rr && lr->varp()->name().find("__Vdly__") != std::string::npos
                    && rr->varp()->btrsimClockedState()) {
                    vdlyPreAssign.emplace(lr->varp(), std::make_pair(funcp, ap));
                }
            }
        }
        for (const auto& kv : vdlyPreAssign) {
            AstVar* const vp = kv.first;
            AstCFunc* const srcFp = kv.second.first;
            AstAssign* const ap = kv.second.second;
            const auto& refMap = vdlyScopeRefs[vp];
            const auto& wrMap = vdlyScopeWrites[vp];
            if (wrMap.size() != 2 || refMap.at(srcFp) != 1) continue;
            AstCFunc* dstFp = nullptr;
            for (const auto& wkv : wrMap) {
                if (wkv.first != srcFp) dstFp = wkv.first;
            }
            if (!dstFp || scopeIdx[dstFp] <= scopeIdx[srcFp]) continue;
            bool validOrder = true;
            for (const auto& rkv : refMap) {
                if (rkv.first != srcFp && scopeIdx[rkv.first] < scopeIdx[dstFp]) validOrder = false;
            }
            if (!validOrder) continue;
            ap->unlinkFrBack();
            if (dstFp->stmtsp()) {
                dstFp->stmtsp()->addHereThisAsNext(ap);
            } else {
                dstFp->addStmtsp(ap);
            }
        }
        int splitMigSeq = 0;
        for (size_t i = 0; i + 1 < scopes.size(); ++i) {
            AstCFunc* const srcFp = scopes[i];
            AstCFunc* const dstFp = scopes[i + 1];
            if (srcFp->name().find("_sequent") == std::string::npos
                || dstFp->name().find("_sequent") == std::string::npos
                || cfuncCallCounts[srcFp] != 1 || cfuncCallCounts[dstFp] != 1) {
                continue;
            }
            std::unordered_set<const AstVar*> srcWrites;
            srcFp->foreach([&](const AstVarRef* refp) {
                const AstVar* const vp = refp->varp();
                if (vp && refp->access().isWriteOrRW() && !vp->btrsimClockedState()
                    && !vp->isFuncLocal() && !isSchedulingFlagVar(vp)) {
                    srcWrites.insert(vp);
                }
            });
            if (srcWrites.empty()) continue;
            std::vector<AstNode*> stmts;
            for (AstNode* sp = dstFp->stmtsp(); sp; sp = sp->nextp()) stmts.push_back(sp);
            const size_t nStmts = stmts.size();
            if (nStmts < 2) continue;
            std::vector<std::unordered_set<const AstVar*>> sWrites(nStmts), sReads(nStmts);
            std::vector<std::unordered_set<AstVar*>> sLocals(nStmts);
            std::unordered_set<const AstVar*> sharedVars;
            size_t cutIdx = nStmts;
            for (size_t j = 0; j < nStmts; ++j) {
                stmts[j]->foreach([&](AstVarRef* refp) {
                    AstVar* const vp = refp->varp();
                    if (!vp || isSchedulingFlagVar(vp)) return;
                    if (vp->isFuncLocal()) { sLocals[j].insert(vp); return; }
                    if (vp->btrsimClockedState()) return;
                    if (refp->access().isWriteOrRW()) {
                        sWrites[j].insert(vp);
                        if (srcWrites.count(vp)) { sharedVars.insert(vp); cutIdx = j; }
                    }
                    if (refp->access().isReadOrRW()) sReads[j].insert(vp);
                });
            }
            if (cutIdx >= nStmts - 1) continue;
            for (size_t j = cutIdx + 1; j < nStmts / 2; ++j) {
                for (const AstVar* v : sReads[j]) {
                    if (sharedVars.count(v)) { cutIdx = j; break; }
                }
            }
            std::unordered_set<const AstVar*> prefWrites;
            std::unordered_set<AstVar*> prefLocals;
            for (size_t j = 0; j <= cutIdx; ++j) {
                prefWrites.insert(sWrites[j].begin(), sWrites[j].end());
                prefLocals.insert(sLocals[j].begin(), sLocals[j].end());
            }
            for (bool chg = true; chg && cutIdx + 1 < nStmts;) {
                chg = false;
                for (size_t j = nStmts - 1; j > cutIdx; --j) {
                    bool hit = false;
                    for (const AstVar* v : sWrites[j]) {
                        if (prefWrites.count(v)) { hit = true; break; }
                    }
                    if (!hit) {
                        for (AstVar* v : sLocals[j]) {
                            if (prefLocals.count(v)) { hit = true; break; }
                        }
                    }
                    if (hit) {
                        for (size_t k = cutIdx + 1; k <= j; ++k) {
                            prefWrites.insert(sWrites[k].begin(), sWrites[k].end());
                            prefLocals.insert(sLocals[k].begin(), sLocals[k].end());
                        }
                        cutIdx = j;
                        chg = true;
                        break;
                    }
                }
            }
            if (cutIdx + 1 >= nStmts) continue;
            ++splitMigSeq;
            for (AstVar* const lvp : prefLocals) {
                lvp->unlinkFrBack();
                lvp->name(lvp->name() + "__sm" + std::to_string(splitMigSeq));
                srcFp->addVarsp(lvp);
            }
            for (size_t j = 0; j <= cutIdx; ++j) {
                stmts[j]->unlinkFrBack();
                srcFp->addStmtsp(VN_AS(stmts[j], NodeStmt));
            }
        }
    }

    // 0a3. Unwrap clock-phase latch guards (if (clk) / if (~clk)) and inject derived
    // clock-gate enables (enclk = clk & en) into _nba trigger regions.
    {
        std::unordered_set<const AstVar*> clockVars;
        netlistp->foreach([&](AstNodeAssign* assignp) {
            const AstArraySel* const selp = VN_CAST(assignp->lhsp(), ArraySel);
            const AstVarRef* const refp = selp ? VN_CAST(selp->fromp(), VarRef) : nullptr;
            if (!refp || !isSchedulingFlagVar(refp->varp()) || VN_IS(assignp->rhsp(), CReset))
                return;
            assignp->rhsp()->foreach([&](AstAnd* andp) {
                const AstVar* sigp = nullptr;
                bool rising = false;
                if (edgeTermOf(andp, sigp, rising) && rising && sigp && !sigp->isFuncLocal()) {
                    clockVars.insert(sigp);
                }
            });
        });
        for (bool chg = true; chg;) {
            chg = false;
            netlistp->foreach([&](AstNodeAssign* ap) {
                const AstVarRef* const lr = VN_CAST(ap->lhsp(), VarRef);
                const AstVarRef* const rr = VN_CAST(stripCasts(ap->rhsp()), VarRef);
                if (lr && rr && lr->varp()->width() == 1 && clockVars.count(rr->varp())
                    && clockVars.insert(lr->varp()).second) {
                    chg = true;
                }
            });
        }
        auto isClockPhaseCond = [&](AstNodeExpr* condp) {
            AstNodeExpr* ep = stripCasts(condp);
            if (AstAnd* const andp = VN_CAST(ep, And)) {
                const AstConst* const lp = VN_CAST(stripCasts(andp->lhsp()), Const);
                const AstConst* const rp = VN_CAST(stripCasts(andp->rhsp()), Const);
                if (lp && lp->toUQuad() == 1ULL) ep = stripCasts(andp->rhsp());
                else if (rp && rp->toUQuad() == 1ULL) ep = stripCasts(andp->lhsp());
            }
            if (AstNot* const notp = VN_CAST(ep, Not)) ep = stripCasts(notp->lhsp());
            else if (AstLogNot* const lnotp = VN_CAST(ep, LogNot)) ep = stripCasts(lnotp->lhsp());
            const AstVarRef* const vr = VN_CAST(ep, VarRef);
            return vr && clockVars.count(vr->varp()) != 0;
        };
        for (AstCFunc* const funcp : scopes) {
            std::vector<AstIf*> phaseIfs;
            funcp->foreach([&](AstIf* ifp) {
                if (!ifp->elsesp() && ifp->thensp() && isClockPhaseCond(ifp->condp())) {
                    phaseIfs.push_back(ifp);
                }
            });
            for (AstIf* const ifp : phaseIfs) {
                AstNode* const bodyp = ifp->thensp()->unlinkFrBackWithNext();
                ifp->replaceWith(bodyp);
                VL_DO_DANGLING(ifp->deleteTree(), ifp);
            }
        }
        std::unordered_map<const AstVar*, AstNodeExpr*> gatedClkEnExpr;
        netlistp->foreach([&](AstAssign* ap) {
            const AstVarRef* const lr = VN_CAST(ap->lhsp(), VarRef);
            AstAnd* const andp = VN_CAST(stripCasts(ap->rhsp()), And);
            if (!lr || !lr->varp() || !andp || lr->varp()->width() != 1) return;
            AstNodeExpr* const ops[2] = {stripCasts(andp->lhsp()), stripCasts(andp->rhsp())};
            for (int i = 0; i < 2; ++i) {
                const AstVarRef* const clkRef = VN_CAST(ops[i], VarRef);
                AstNodeExpr* const enp = ops[1 - i];
                if (clkRef && clkRef->varp() && clkRef->varp()->isPrimaryIO()
                    && !enp->exists([](const AstVarRef* r) { return r->varp()->isFuncLocal(); })) {
                    gatedClkEnExpr[lr->varp()] = enp;
                    break;
                }
            }
        });
        std::map<std::pair<const AstVar*, int>, AstNodeExpr*> vecBitGatedEn;
        netlistp->foreach([&](AstNodeAssign* assignp) {
            const AstVar* vecp = nullptr;
            int word = 0;
            if (AstArraySel* const selp = VN_CAST(assignp->lhsp(), ArraySel)) {
                if (AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef)) {
                    if (const AstConst* const idxp = VN_CAST(selp->bitp(), Const)) {
                        vecp = refp->varp();
                        word = static_cast<int>(idxp->toUQuad());
                    }
                }
            }
            if (!vecp || !isSchedulingFlagVar(vecp) || VN_IS(assignp->rhsp(), CReset)) return;
            std::vector<std::pair<AstNodeExpr*, int>> work{{assignp->rhsp(), 0}};
            while (!work.empty()) {
                AstNodeExpr* nodep = stripCasts(work.back().first);
                const int shift = work.back().second;
                work.pop_back();
                if (AstOr* const orp = VN_CAST(nodep, Or)) {
                    work.push_back({orp->lhsp(), shift});
                    work.push_back({orp->rhsp(), shift});
                } else if (AstShiftL* const shlp = VN_CAST(nodep, ShiftL)) {
                    if (const AstConst* const amtp = VN_CAST(stripCasts(shlp->rhsp()), Const)) {
                        work.push_back({shlp->lhsp(), shift + static_cast<int>(amtp->toUQuad())});
                    }
                } else {
                    const AstVar* sigp = nullptr;
                    bool rising = false;
                    if (edgeTermOf(nodep, sigp, rising) && rising && gatedClkEnExpr.count(sigp)) {
                        vecBitGatedEn[{vecp, word * 64 + shift}] = gatedClkEnExpr[sigp];
                    }
                }
            }
        });
        netlistp->foreach([&](AstNodeCCall* callp) {
            if (callp->funcp()->name().rfind("_trigger_orInto__", 0) != 0) return;
            AstNode* const arg0p = callp->argsp();
            if (!arg0p || !arg0p->nextp()) return;
            const AstVarRef* const dstp = VN_CAST(arg0p, VarRef);
            const AstVarRef* const srcp = VN_CAST(arg0p->nextp(), VarRef);
            if (!dstp || !srcp) return;
            for (const auto& kv : vecBitGatedEn) {
                if (kv.first.first == srcp->varp()) {
                    vecBitGatedEn[{dstp->varp(), kv.first.second}] = kv.second;
                }
            }
        });
        if (!vecBitGatedEn.empty()) {
            for (AstCFunc* const funcp : scopes) {
                if (funcp->name().find("_nba") == std::string::npos) continue;
                funcp->foreach([&](AstIf* ifp) {
                    const AstVar* vecp = nullptr;
                    int word = 0;
                    uint64_t mask = 0;
                    if (!rawTriggerMaskOf(ifp->condp(), vecp, word, mask)) return;
                    AstNodeExpr* enExprp = nullptr;
                    for (int b = 0; b < 64; ++b) {
                        if (!(mask & (1ULL << b))) continue;
                        const auto it = vecBitGatedEn.find({vecp, word * 64 + b});
                        if (it != vecBitGatedEn.end()) { enExprp = it->second; break; }
                    }
                    if (!enExprp || !ifp->thensp()) return;
                    auto injectEnOnStmts = [&](AstNode* rootStmtp) {
                        if (!rootStmtp) return;
                        rootStmtp->foreachAndNext([&](AstNodeAssign* ap) {
                            const AstVarRef* const lrefp = VN_CAST(ap->lhsp(), VarRef);
                            if (!lrefp || !lrefp->varp() || !lrefp->varp()->btrsimClockedState())
                                return;
                            FileLine* const fl = ap->fileline();
                            AstVarRef* const holdRefp
                                = new AstVarRef{fl, lrefp->varp(), VAccess::READ};
                            if (AstCond* const rcondp = VN_CAST(ap->rhsp(), Cond)) {
                                if (VN_IS(rcondp->elsep(), Const)
                                    && !VN_IS(rcondp->thenp(), Const)) {
                                    AstNodeExpr* const syncp = rcondp->thenp()->unlinkFrBack();
                                    rcondp->thenp(new AstCond{
                                        fl, enExprp->cloneTreePure(false), syncp, holdRefp});
                                    return;
                                }
                                if (VN_IS(rcondp->thenp(), Const)
                                    && !VN_IS(rcondp->elsep(), Const)) {
                                    AstNodeExpr* const syncp = rcondp->elsep()->unlinkFrBack();
                                    rcondp->elsep(new AstCond{
                                        fl, enExprp->cloneTreePure(false), syncp, holdRefp});
                                    return;
                                }
                            } else if (!VN_IS(ap->rhsp(), Const)) {
                                AstNodeExpr* const syncp = ap->rhsp()->unlinkFrBack();
                                ap->rhsp(new AstCond{fl, enExprp->cloneTreePure(false), syncp,
                                                     holdRefp});
                                return;
                            }
                            VL_DO_DANGLING(holdRefp->deleteTree(), holdRefp);
                        });
                    };
                    injectEnOnStmts(ifp->thensp());
                    ifp->thensp()->foreachAndNext([&](AstCCall* callp) {
                        if (callp->funcp()) injectEnOnStmts(callp->funcp()->stmtsp());
                    });
                });
            }
        }
    }

    // 0b0. Flatten multi-dimensional unpacked arrays (e.g. max_pri[stage][k]) into 1D unpacked
    // arrays so resolveWordOffsets, Step 0d (_stl constants), and V3BtrSimDEmitTask track each leaf
    // element at its unique flattened index instead of collapsing inner dimensions.
    {
        std::unordered_map<AstVar*, std::pair<std::vector<int>, AstNodeDType*>> multiDimArrays;
        for (AstCFunc* const funcp : scopes) {
            funcp->foreach([&](AstVarRef* refp) {
                AstVar* const varp = refp->varp();
                if (!varp || !varp->dtypep() || multiDimArrays.count(varp)) return;
                const AstUnpackArrayDType* const outerDtp
                    = VN_CAST(varp->dtypep()->skipRefp(), UnpackArrayDType);
                if (!outerDtp || !VN_IS(outerDtp->subDTypep()->skipRefp(), UnpackArrayDType))
                    return;
                std::vector<int> dims;
                AstNodeDType* curDtp = varp->dtypep()->skipRefp();
                while (AstUnpackArrayDType* const adtp = VN_CAST(curDtp, UnpackArrayDType)) {
                    if (adtp->elementsConst() <= 0) return;
                    dims.push_back(adtp->elementsConst());
                    curDtp = adtp->subDTypep()->skipRefp();
                }
                if (dims.size() >= 2) multiDimArrays.emplace(varp, std::make_pair(dims, curDtp));
            });
        }
        for (auto it = multiDimArrays.begin(); it != multiDimArrays.end();) {
            AstVar* const varp = it->first;
            const size_t nDims = it->second.first.size();
            bool allFullDepth = true;
            for (AstCFunc* const funcp : scopes) {
                funcp->foreach([&](AstVarRef* refp) {
                    if (refp->varp() != varp) return;
                    const AstNode* curp = refp;
                    for (size_t d = 0; d < nDims; ++d) {
                        const AstArraySel* const selp = VN_CAST(curp->backp(), ArraySel);
                        if (!selp || selp->fromp() != curp) { allFullDepth = false; return; }
                        curp = selp;
                    }
                });
            }
            if (!allFullDepth) it = multiDimArrays.erase(it);
            else ++it;
        }
        for (const auto& kv : multiDimArrays) {
            AstVar* const varp = kv.first;
            const std::vector<int>& dims = kv.second.first;
            AstNodeDType* const leafDtp = kv.second.second;
            int totalElems = 1;
            for (const int d : dims) totalElems *= d;
            AstUnpackArrayDType* const flatDtp = new AstUnpackArrayDType{
                varp->fileline(), leafDtp, new AstRange{varp->fileline(), totalElems - 1, 0}};
            netlistp->typeTablep()->addTypesp(flatDtp);
            varp->dtypep(flatDtp);
            std::vector<AstVarRef*> refs;
            netlistp->foreach([&](AstVarRef* refp) {
                if (refp->varp() != varp) return;
                const AstNode* curp = refp;
                for (size_t d = 0; d < dims.size(); ++d) {
                    const AstArraySel* const selp = VN_CAST(curp->backp(), ArraySel);
                    if (!selp || selp->fromp() != curp) return;
                    curp = selp;
                }
                refs.push_back(refp);
            });
            for (AstVarRef* const refp : refs) {
                std::vector<AstArraySel*> sels;
                AstNode* curp = refp;
                for (size_t d = 0; d < dims.size(); ++d) {
                    AstArraySel* const selp = VN_AS(curp->backp(), ArraySel);
                    sels.push_back(selp);
                    curp = selp;
                }
                FileLine* const fl = refp->fileline();
                bool allConst = true;
                int flatConst = 0;
                for (size_t d = 0; d < dims.size(); ++d) {
                    if (const AstConst* const cp = VN_CAST(sels[d]->bitp(), Const)) {
                        flatConst = flatConst * dims[d] + cp->toSInt();
                    } else {
                        allConst = false;
                    }
                }
                AstNodeExpr* flatIdxp = nullptr;
                if (allConst) {
                    flatIdxp = new AstConst{fl, AstConst::WidthedValue{}, 32,
                                            static_cast<uint32_t>(flatConst)};
                } else {
                    flatIdxp = sels[0]->bitp()->unlinkFrBack();
                    for (size_t d = 1; d < dims.size(); ++d) {
                        AstConst* const stridep = new AstConst{
                            fl, AstConst::WidthedValue{}, 32, static_cast<uint32_t>(dims[d])};
                        flatIdxp = new AstAdd{fl, new AstMul{fl, flatIdxp, stridep},
                                              sels[d]->bitp()->unlinkFrBack()};
                    }
                }
                refp->unlinkFrBack();
                AstArraySel* const newSelp = new AstArraySel{fl, refp, flatIdxp};
                newSelp->dtypep(leafDtp);
                sels.back()->replaceWith(newSelp);
                VL_DO_DANGLING(sels.back()->deleteTree(), sels.back());
            }
        }
    }

    // 0b. Scalarize constant-written combinational wide-element (>64-bit) 1D unpacked arrays
    // into per-element AstVars on topModulep before Step 1c/1d so RMW AstWordSel writes and
    // dynamic AstWordSel(AstArraySel(arr, idx), w) reads lower into standard wide scalars.
    std::unordered_map<AstVar*, int> wideArrConstWrites, wideArrNonConstWrites;
    for (AstCFunc* const funcp : scopes) {
        funcp->foreach([&](AstVarRef* refp) {
            AstVar* const varp = refp->varp();
            if (!varp || varp->isConst() || (varp->isPrimaryIO() && !varp->isWritable())) return;
            if (!varp->dtypep()) return;
            const AstUnpackArrayDType* const arrDtp
                = VN_CAST(varp->dtypep()->skipRefp(), UnpackArrayDType);
            if (!arrDtp || arrDtp->elementsConst() <= 0 || arrDtp->elementsConst() > 64) return;
            const AstNodeDType* const elemDtp = arrDtp->subDTypep()->skipRefp();
            if (VN_IS(elemDtp, UnpackArrayDType) || elemDtp->width() <= 64) return;
            const AstArraySel* const aselp = VN_CAST(refp->backp(), ArraySel);
            if (!aselp || aselp->fromp() != refp) {
                ++wideArrNonConstWrites[varp];
                return;
            }
            if (refp->access().isWriteOrRW()) {
                const AstWordSel* const wselp = VN_CAST(aselp->backp(), WordSel);
                const AstSel* const selp = VN_CAST(aselp->backp(), Sel);
                const bool isConstWordLhs
                    = wselp && wselp->fromp() == aselp && VN_IS(wselp->bitp(), Const)
                      && VN_IS(wselp->backp(), NodeAssign)
                      && VN_AS(wselp->backp(), NodeAssign)->lhsp() == wselp;
                const bool isMultiWordOrDynLhs
                    = (VN_IS(aselp->backp(), NodeAssign)
                       && VN_AS(aselp->backp(), NodeAssign)->lhsp() == aselp)
                      || (wselp && wselp->fromp() == aselp && !VN_IS(wselp->bitp(), Const)
                          && VN_IS(wselp->backp(), NodeAssign)
                          && VN_AS(wselp->backp(), NodeAssign)->lhsp() == wselp)
                      || (selp && selp->fromp() == aselp && VN_IS(selp->backp(), NodeAssign)
                          && VN_AS(selp->backp(), NodeAssign)->lhsp() == selp);
                if (VN_IS(aselp->bitp(), Const) && (isConstWordLhs || isMultiWordOrDynLhs)) {
                    wideArrConstWrites[varp]
                        += isMultiWordOrDynLhs ? arrDtp->subDTypep()->widthWords() : 1;
                } else {
                    ++wideArrNonConstWrites[varp];
                }
            } else if (!VN_IS(aselp->bitp(), Const)) {
                const AstWordSel* const wselp = VN_CAST(aselp->backp(), WordSel);
                if (!wselp || wselp->fromp() != aselp) ++wideArrNonConstWrites[varp];
            }
        });
    }
    std::unordered_map<const AstVar*, std::vector<AstVar*>> wideArrElemVars;
    for (const auto& kv : wideArrConstWrites) {
        AstVar* const varp = kv.first;
        if (kv.second <= 0 || wideArrNonConstWrites[varp] != 0) continue;
        expandedCombArrays.insert(varp);
        const AstUnpackArrayDType* const arrDtp
            = VN_AS(varp->dtypep()->skipRefp(), UnpackArrayDType);
        const int numElems = arrDtp->elementsConst();
        if (varp->isPrimaryIO() && kv.second <= numElems * arrDtp->subDTypep()->widthWords()) {
            continue;
        }
        std::vector<AstVar*>& elems = wideArrElemVars[varp];
        elems.resize(numElems, nullptr);
        for (int e = 0; e < numElems; ++e) {
            AstVar* const evp = new AstVar{
                varp->fileline(), VVarType::MODULETEMP,
                varp->name() + "__BRA__" + std::to_string(e) + "__KET__", arrDtp->subDTypep()};
            if (!varp->isPrimaryIO() && varp->btrsimClockedState()) evp->btrsimClockedState(true);
            netlistp->topModulep()->addStmtsp(evp);
            elems[e] = evp;
        }
        if (varp->isPrimaryIO()) varp->btrsimClockedState(false);
    }
    if (!wideArrElemVars.empty()) {
        for (AstCFunc* const funcp : scopes) {
            std::vector<AstWordSel*> dynWordReads;
            funcp->foreach([&](AstWordSel* wselp) {
                AstArraySel* const aselp = VN_CAST(wselp->fromp(), ArraySel);
                if (!aselp || VN_IS(aselp->bitp(), Const)) return;
                const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
                if (refp && refp->access().isReadOnly() && wideArrElemVars.count(refp->varp())) {
                    dynWordReads.push_back(wselp);
                }
            });
            for (AstWordSel* const wselp : dynWordReads) {
                AstArraySel* const aselp = VN_AS(wselp->fromp(), ArraySel);
                AstVarRef* const refp = VN_AS(aselp->fromp(), VarRef);
                const auto& elems = wideArrElemVars.at(refp->varp());
                const int numElems = static_cast<int>(elems.size());
                FileLine* const fl = wselp->fileline();
                AstNodeExpr* const idxExprp = aselp->bitp();
                AstNodeExpr* const wordExprp = wselp->bitp();
                AstNodeExpr* accp = new AstWordSel{
                    fl, new AstVarRef{fl, elems[numElems - 1], VAccess::READ},
                    wordExprp->cloneTree(false)};
                for (int e = numElems - 2; e >= 0; --e) {
                    AstNodeExpr* const condp = new AstEq{
                        fl, idxExprp->cloneTree(false),
                        new AstConst{fl, V3Number{aselp, idxExprp->width(),
                                                  static_cast<uint32_t>(e)}}};
                    AstNodeExpr* const elemWordp = new AstWordSel{
                        fl, new AstVarRef{fl, elems[e], VAccess::READ},
                        wordExprp->cloneTree(false)};
                    accp = new AstCond{fl, condp, elemWordp, accp};
                }
                wselp->replaceWith(accp);
                VL_DO_DANGLING(wselp->deleteTree(), wselp);
            }
            std::vector<AstArraySel*> constArrSels;
            std::set<AstVar*> touchedIoArrs;
            funcp->foreach([&](AstArraySel* aselp) {
                if (!VN_IS(aselp->bitp(), Const)) return;
                const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
                if (refp && wideArrElemVars.count(refp->varp())) {
                    constArrSels.push_back(aselp);
                    if (refp->varp()->isPrimaryIO() && refp->access().isWriteOrRW()) {
                        touchedIoArrs.insert(refp->varp());
                    }
                }
            });
            for (AstArraySel* const aselp : constArrSels) {
                AstVarRef* const refp = VN_AS(aselp->fromp(), VarRef);
                const auto& elems = wideArrElemVars.at(refp->varp());
                const int numElems = static_cast<int>(elems.size());
                const int e
                    = std::max(0, std::min(VN_AS(aselp->bitp(), Const)->toSInt(), numElems - 1));
                AstVarRef* const newRefp
                    = new AstVarRef{aselp->fileline(), elems[e], refp->access()};
                aselp->replaceWith(newRefp);
                VL_DO_DANGLING(aselp->deleteTree(), aselp);
            }
            for (AstVar* const ioVarp : touchedIoArrs) {
                const auto& elems = wideArrElemVars.at(ioVarp);
                const int numElems = static_cast<int>(elems.size());
                const int numWords = elems[0]->dtypep()->widthWords();
                FileLine* const fl = ioVarp->fileline();
                for (int e = 0; e < numElems; ++e) {
                    for (int w = 0; w < numWords; ++w) {
                        AstArraySel* const aselp = new AstArraySel{
                            fl, new AstVarRef{fl, ioVarp, VAccess::WRITE},
                            new AstConst{fl, V3Number{ioVarp, 32, static_cast<uint32_t>(e)}}};
                        AstWordSel* const lwselp = new AstWordSel{
                            fl, aselp,
                            new AstConst{fl, V3Number{ioVarp, 32, static_cast<uint32_t>(w)}}};
                        AstWordSel* const rwselp = new AstWordSel{
                            fl, new AstVarRef{fl, elems[e], VAccess::READ},
                            new AstConst{fl, V3Number{ioVarp, 32, static_cast<uint32_t>(w)}}};
                        funcp->addStmtsp(new AstAssign{fl, lwselp, rwselp});
                    }
                }
            }
        }
    }

    std::unordered_map<const AstVar*, int> varFuncRefCount;
    for (AstCFunc* const funcp : scopes) {
        flattenJumpBlocksInFunc(funcp);
        unrollConstBoundedLoopsInStmtList(funcp->stmtsp());
        expandWideDynamicLhsSelectsInFunc(funcp, netlistp);
        std::vector<AstNodeAssign*> cresetAssigns;
        funcp->foreach([&](AstNodeAssign* assignp) {
            if (!VN_IS(assignp->rhsp(), CReset)) return;
            const AstVarRef* const lr = VN_CAST(assignp->lhsp(), VarRef);
            if (!lr || !lr->varp() || lr->varp()->name().rfind("__Vdly", 0) == 0) return;
            if (!lr->varp()->dtypep()
                || VN_IS(lr->varp()->dtypep()->skipRefp(), UnpackArrayDType)) {
                return;
            }
            cresetAssigns.push_back(assignp);
        });
        for (AstNodeAssign* const assignp : cresetAssigns) {
            AstNode* const crp = assignp->rhsp();
            FileLine* const fl = crp->fileline();
            AstNodeDType* const dtp = assignp->lhsp()->dtypep();
            AstConst* const zeroConstp
                = new AstConst{fl, V3Number{assignp, dtp ? dtp->width() : 32, 0}};
            if (dtp) zeroConstp->dtypep(dtp);
            crp->replaceWith(zeroConstp);
            VL_DO_DANGLING(crp->deleteTree(), crp);
        }
        if (funcp->name().find("_stl") == std::string::npos) {
            std::unordered_set<const AstVar*> writtenInFunc;
            funcp->foreach([&](const AstVarRef* refp) {
                if (refp->access().isWriteOrRW()) writtenInFunc.insert(refp->varp());
            });
            for (const AstVar* const varp : writtenInFunc) ++varFuncRefCount[varp];
        }
    }
    int uniqueSsaSeq = 0;
    for (AstCFunc* const funcp : scopes) {
        splitLocalLiveRangesAndSsaInStmtList(funcp->stmtsp(), funcp, netlistp->topModulep(),
                                             varFuncRefCount, uniqueSsaSeq);
    }

    // 0d. Inline _stl-only constant scalar/array-element/word initializations into runtime reads.
    {
        std::vector<AstCFunc*> constInitFuncs = initScopes;
        for (AstCFunc* const funcp : scopes) {
            if (funcp->name().find("_stl") != std::string::npos) constInitFuncs.push_back(funcp);
        }
        for (AstCFunc* const funcp : constInitFuncs) {
            std::vector<AstRand*> rands;
            funcp->foreach([&](AstRand* randp) { rands.push_back(randp); });
            for (AstRand* const randp : rands) {
                AstNode* targetp = randp;
                if (VN_IS(randp->backp(), Extend) || VN_IS(randp->backp(), ExtendS)) {
                    targetp = randp->backp();
                }
                AstNodeDType* const dtp = targetp->dtypep();
                AstConst* const z
                    = new AstConst{targetp->fileline(), V3Number{targetp, dtp ? dtp->width() : 32, 0}};
                if (dtp) z->dtypep(dtp);
                targetp->replaceWith(z);
                VL_DO_DANGLING(targetp->deleteTree(), targetp);
            }
        }
        std::set<std::pair<const AstVar*, int>> runtimeWrittenTargets;
        std::unordered_set<const AstVar*> runtimeDynWrittenVars;
        for (AstCFunc* const funcp : scopes) {
            if (funcp->name().find("_stl") != std::string::npos) continue;
            funcp->foreach([&](const AstVarRef* refp) {
                if (!refp->access().isWriteOrRW() || !refp->varp()) return;
                const AstArraySel* const aselp = VN_CAST(refp->backp(), ArraySel);
                const AstWordSel* const wselp = VN_CAST(refp->backp(), WordSel);
                if (aselp && aselp->fromp() == refp) {
                    if (const AstConst* const cp = VN_CAST(aselp->bitp(), Const)) {
                        runtimeWrittenTargets.insert({refp->varp(), cp->toSInt()});
                    } else {
                        runtimeDynWrittenVars.insert(refp->varp());
                    }
                } else if (wselp && wselp->fromp() == refp) {
                    if (const AstConst* const cp = VN_CAST(wselp->bitp(), Const)) {
                        runtimeWrittenTargets.insert({refp->varp(), -1000 - cp->toSInt()});
                    } else {
                        runtimeDynWrittenVars.insert(refp->varp());
                    }
                } else {
                    runtimeWrittenTargets.insert({refp->varp(), -1});
                    runtimeDynWrittenVars.insert(refp->varp());
                }
            });
        }
        std::unordered_set<const AstVar*> anyWrittenVars = runtimeDynWrittenVars;
        for (const auto& k : runtimeWrittenTargets) anyWrittenVars.insert(k.first);
        for (AstCFunc* const funcp : constInitFuncs) {
            funcp->foreach([&](const AstVarRef* refp) {
                if (refp->access().isWriteOrRW() && refp->varp()) anyWrittenVars.insert(refp->varp());
            });
        }
        auto isUnwrittenZeroVar = [&](const AstVar* vp) {
            return vp && !anyWrittenVars.count(vp) && !vp->isPrimaryIO() && !vp->isConst()
                   && !vp->isFuncLocal() && !isSchedulingFlagVar(vp) && !isTrigPrevVar(vp);
        };
        auto replaceZeroAndStlReads = [&](AstNode* rootp,
                                          const std::map<std::pair<const AstVar*, int>, AstNodeExpr*>& exprMap) {
            std::vector<std::pair<AstNode*, AstNodeExpr*>> repls;
            rootp->foreach([&](AstVarRef* refp) {
                if (!refp->access().isReadOnly() || !refp->varp()) return;
                const AstVar* const vp = refp->varp();
                AstArraySel* const aselp = VN_CAST(refp->backp(), ArraySel);
                AstWordSel* const wselp = VN_CAST(refp->backp(), WordSel);
                AstNode* targetp = refp;
                int keyIdx = -1;
                if (aselp && aselp->fromp() == refp) {
                    targetp = aselp;
                    if (const AstConst* const idxp = VN_CAST(aselp->bitp(), Const)) keyIdx = idxp->toSInt();
                    else keyIdx = -2;
                } else if (wselp && wselp->fromp() == refp) {
                    targetp = wselp;
                    if (const AstConst* const idxp = VN_CAST(wselp->bitp(), Const)) keyIdx = -1000 - idxp->toSInt();
                    else keyIdx = -2;
                }
                if (isUnwrittenZeroVar(vp) && targetp->dtypep()
                    && !VN_IS(targetp->dtypep()->skipRefp(), UnpackArrayDType)) {
                    AstConst* const zp = new AstConst{
                        targetp->fileline(), V3Number{targetp, targetp->dtypep()->width(), 0}};
                    zp->dtypep(targetp->dtypep());
                    repls.emplace_back(targetp, zp);
                    return;
                }
                if (keyIdx != -2) {
                    const auto it = exprMap.find({vp, keyIdx});
                    if (it != exprMap.end()) repls.emplace_back(targetp, it->second->cloneTree(false));
                }
            });
            for (const auto& item : repls) {
                item.first->replaceWith(item.second);
                VL_DO_DANGLING(item.first->deleteTree(), item.first);
            }
            return !repls.empty();
        };
        std::map<std::pair<const AstVar*, int>, AstNodeExpr*> stlOnlyConsts;
        std::set<std::pair<const AstVar*, int>> stlMultiWritten;
        const auto maskWidth = [](uint64_t v, int w) -> uint64_t {
            return (w <= 0 || w >= 64) ? v : (v & ((1ULL << w) - 1ULL));
        };
        std::function<bool(const AstNodeExpr*, uint64_t&)> evalPureConstU64
            = [&](const AstNodeExpr* ep, uint64_t& out) -> bool {
            if (!ep || ep->width() > 64) return false;
            const int w = ep->width();
            if (const AstConst* const cp = VN_CAST(ep, Const)) {
                out = maskWidth(cp->toUQuad(), w);
                return true;
            }
            if (const AstCCast* const cp = VN_CAST(ep, CCast)) {
                uint64_t v = 0;
                if (!evalPureConstU64(cp->lhsp(), v)) return false;
                out = maskWidth(v, w);
                return true;
            }
            if (const AstExtend* const cp = VN_CAST(ep, Extend)) {
                uint64_t v = 0;
                if (!evalPureConstU64(cp->lhsp(), v)) return false;
                out = maskWidth(v, w);
                return true;
            }
            if (const AstNot* const np = VN_CAST(ep, Not)) {
                uint64_t v = 0;
                if (!evalPureConstU64(np->lhsp(), v)) return false;
                out = maskWidth(~v, w);
                return true;
            }
            if (const AstLogNot* const np = VN_CAST(ep, LogNot)) {
                uint64_t v = 0;
                if (!evalPureConstU64(np->lhsp(), v)) return false;
                out = v ? 0ULL : 1ULL;
                return true;
            }
            if (const AstNodeBiop* const bp = VN_CAST(ep, NodeBiop)) {
                uint64_t l = 0, r = 0;
                if (!evalPureConstU64(bp->lhsp(), l) || !evalPureConstU64(bp->rhsp(), r)) {
                    return false;
                }
                if (VN_IS(bp, And)) out = maskWidth(l & r, w);
                else if (VN_IS(bp, Or)) out = maskWidth(l | r, w);
                else if (VN_IS(bp, Xor)) out = maskWidth(l ^ r, w);
                else if (VN_IS(bp, Add)) out = maskWidth(l + r, w);
                else if (VN_IS(bp, Sub)) out = maskWidth(l - r, w);
                else if (VN_IS(bp, ShiftL)) out = (r >= 64ULL) ? 0ULL : maskWidth(l << r, w);
                else if (VN_IS(bp, ShiftR)) out = (r >= 64ULL) ? 0ULL : maskWidth(l >> r, w);
                else if (VN_IS(bp, Eq)) out = (l == r) ? 1ULL : 0ULL;
                else if (VN_IS(bp, Neq)) out = (l != r) ? 1ULL : 0ULL;
                else if (VN_IS(bp, LogAnd)) out = (l && r) ? 1ULL : 0ULL;
                else if (VN_IS(bp, LogOr)) out = (l || r) ? 1ULL : 0ULL;
                else return false;
                return true;
            }
            if (const AstCond* const cp = VN_CAST(ep, Cond)) {
                uint64_t c = 0, t = 0, e = 0;
                if (!evalPureConstU64(cp->condp(), c) || !evalPureConstU64(cp->thenp(), t)
                    || !evalPureConstU64(cp->elsep(), e)) {
                    return false;
                }
                out = maskWidth(c ? t : e, w);
                return true;
            }
            return false;
        };
        // Sequentially fold straight-line constant RMW chains in _eval_initial/_eval_static
        // (e.g. Verilator 5.055 constant-input always_comb blocks scheduled into _eval_initial).
        std::function<void(AstNode*, bool)> foldInitStmts = [&](AstNode* headp, bool guarded) {
            for (AstNode* sp = headp; sp; sp = sp->nextp()) {
                if (AstCLocalScope* const sc = VN_CAST(sp, CLocalScope)) {
                    foldInitStmts(sc->stmtsp(), guarded);
                } else if (AstJumpBlock* const jb = VN_CAST(sp, JumpBlock)) {
                    foldInitStmts(jb->stmtsp(), guarded);
                } else if (AstNodeBlock* const bl = VN_CAST(sp, NodeBlock)) {
                    foldInitStmts(bl->stmtsp(), guarded);
                } else if (AstIf* const ifp = VN_CAST(sp, If)) {
                    const bool g = guarded || !isSchedulingCond(ifp->condp());
                    foldInitStmts(ifp->thensp(), g);
                    foldInitStmts(ifp->elsesp(), g);
                } else if (AstLoop* const lp = VN_CAST(sp, Loop)) {
                    foldInitStmts(lp->stmtsp(), true);
                } else if (AstNodeAssign* const ap = VN_CAST(sp, NodeAssign)) {
                    const AstVarRef* lrefp = VN_CAST(ap->lhsp(), VarRef);
                    int elemIdx = -1;
                    if (const AstArraySel* const aselp = VN_CAST(ap->lhsp(), ArraySel)) {
                        lrefp = VN_CAST(aselp->fromp(), VarRef);
                        const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
                        elemIdx = idxp ? idxp->toSInt() : -2;
                    } else if (const AstWordSel* const wselp = VN_CAST(ap->lhsp(), WordSel)) {
                        lrefp = VN_CAST(wselp->fromp(), VarRef);
                        const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
                        elemIdx = idxp ? (-1000 - idxp->toSInt()) : -2;
                    }
                    if (!lrefp || !lrefp->varp() || elemIdx == -2) continue;
                    const AstVar* const vp = lrefp->varp();
                    if (vp->btrsimClockedState() || (vp->isPrimaryIO() && !vp->isWritable())
                        || isSchedulingFlagVar(vp) || isTrigPrevVar(vp)) {
                        continue;
                    }
                    const auto key = std::make_pair(vp, elemIdx);
                    replaceZeroAndStlReads(ap->rhsp(), stlOnlyConsts);
                    const bool isConstExpr
                        = !guarded && ap->rhsp()->width() <= 64
                          && !ap->rhsp()->exists([](const AstVarRef*) { return true; })
                          && !ap->rhsp()->exists([](const AstNodeCCall*) { return true; });
                    if (!isConstExpr || runtimeWrittenTargets.count(key)
                        || runtimeDynWrittenVars.count(vp)) {
                        stlMultiWritten.insert(key);
                        stlOnlyConsts.erase(key);
                    } else if (!stlMultiWritten.count(key)) {
                        uint64_t cval = 0;
                        if (!VN_IS(ap->rhsp(), Const) && evalPureConstU64(ap->rhsp(), cval)) {
                            AstNode* const oldRhsp = ap->rhsp();
                            AstNodeDType* const dtp = ap->lhsp()->dtypep() ? ap->lhsp()->dtypep()
                                                                           : oldRhsp->dtypep();
                            const int w = dtp ? dtp->width() : oldRhsp->width();
                            V3Number num{ap, w};
                            num.setQuad(maskWidth(cval, w));
                            AstConst* const cp = new AstConst{oldRhsp->fileline(), num};
                            if (dtp) cp->dtypep(dtp);
                            oldRhsp->replaceWith(cp);
                            VL_DO_DANGLING(oldRhsp->deleteTree(), oldRhsp);
                        }
                        stlOnlyConsts[key] = ap->rhsp();
                    }
                }
            }
        };
        for (AstCFunc* const funcp : initScopes) foldInitStmts(funcp->stmtsp(), false);
        for (int pass = 0; pass < 4; ++pass) {
            bool changed = false;
            for (AstCFunc* const funcp : constInitFuncs) {
                changed |= replaceZeroAndStlReads(funcp, stlOnlyConsts);
                funcp->foreach([&](AstNodeAssign* ap) {
                    const AstVarRef* lrefp = VN_CAST(ap->lhsp(), VarRef);
                    int elemIdx = -1;
                    if (const AstArraySel* const aselp = VN_CAST(ap->lhsp(), ArraySel)) {
                        lrefp = VN_CAST(aselp->fromp(), VarRef);
                        const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
                        elemIdx = idxp ? idxp->toSInt() : -2;
                    } else if (const AstWordSel* const wselp = VN_CAST(ap->lhsp(), WordSel)) {
                        lrefp = VN_CAST(wselp->fromp(), VarRef);
                        const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
                        elemIdx = idxp ? (-1000 - idxp->toSInt()) : -2;
                    }
                    if (!lrefp || !lrefp->varp() || elemIdx == -2) return;
                    const AstVar* const vp = lrefp->varp();
                    if (vp->btrsimClockedState() || (vp->isPrimaryIO() && !vp->isWritable())
                        || isSchedulingFlagVar(vp) || isTrigPrevVar(vp)) {
                        return;
                    }
                    bool guarded = false;
                    for (const AstNode* p = ap->backp(); p && !VN_IS(p, CFunc); p = p->backp()) {
                        if (const AstIf* const ifp = VN_CAST(p, If)) {
                            if (!isSchedulingCond(ifp->condp())) { guarded = true; break; }
                        }
                    }
                    const bool isConstExpr
                        = !guarded && ap->rhsp()->width() <= 64
                          && !ap->rhsp()->exists([](const AstVarRef*) { return true; })
                          && !ap->rhsp()->exists([](const AstNodeCCall*) { return true; });
                    const auto key = std::make_pair(vp, elemIdx);
                    if (!isConstExpr || runtimeWrittenTargets.count(key)
                        || runtimeDynWrittenVars.count(vp)) {
                        if (pass == 0) stlMultiWritten.insert(key);
                    } else if (!stlMultiWritten.count(key)) {
                        if (stlOnlyConsts.emplace(key, ap->rhsp()).second) changed = true;
                    }
                });
            }
            if (!changed) break;
        }
        for (const auto& k : stlMultiWritten) stlOnlyConsts.erase(k);
        for (AstCFunc* const funcp : scopes) {
            if (funcp->name().find("_stl") != std::string::npos) continue;
            replaceZeroAndStlReads(funcp, stlOnlyConsts);
        }
    }

    for (AstCFunc* const funcp : scopes) {
        std::set<std::pair<const AstVar*, int>> seenFirstCombWordWrite;
        // 1. Sanitize AstRand (e.g. VL_RAND_RESET_I from 'x defaults) to deterministic 0.
        std::vector<AstRand*> rands;
        funcp->foreach([&](AstRand* randp) { rands.push_back(randp); });
        for (AstRand* const randp : rands) {
            AstNode* targetp = randp;
            if (VN_IS(randp->backp(), Extend) || VN_IS(randp->backp(), ExtendS)) {
                targetp = randp->backp();
            }
            FileLine* const fl = targetp->fileline();
            AstNodeDType* const dtp = targetp->dtypep();
            V3Number zero{targetp, dtp ? dtp->width() : 32, 0};
            AstConst* const zeroConstp = new AstConst{fl, zero};
            if (dtp) zeroConstp->dtypep(dtp);
            targetp->replaceWith(zeroConstp);
            VL_DO_DANGLING(targetp->deleteTree(), targetp);
        }

        // 1b. Inline direct ConstPool (varp->isConst()) AstVarRef and AstWordSel reads.
        std::vector<std::pair<AstNode*, AstConst*>> constVarReplaces;
        funcp->foreach([&](AstVarRef* refp) {
            if (!refp->access().isReadOnly() || !refp->varp()->isConst()) return;
            AstConst* const valp = VN_CAST(refp->varp()->valuep(), Const);
            if (!valp || VN_IS(refp->backp(), ArraySel) || VN_IS(refp->backp(), MatchMasked)) return;
            if (AstWordSel* const wselp = VN_CAST(refp->backp(), WordSel)) {
                if (wselp->fromp() == refp) {
                    if (const AstConst* const wcp = VN_CAST(wselp->bitp(), Const)) {
                        const uint32_t wval = valp->num().edataWord(wcp->toSInt());
                        constVarReplaces.emplace_back(
                            wselp, new AstConst{wselp->fileline(), V3Number{wselp, 32, wval}});
                    }
                }
                return;
            }
            constVarReplaces.emplace_back(refp, valp->cloneTree(false));
        });
        for (const auto& kv : constVarReplaces) {
            kv.first->replaceWith(kv.second);
            VL_DO_DANGLING(kv.first->deleteTree(), kv.first);
        }

        // 1c. Merge adjacent sibling AstWordSel assignments to the same (varp, word) and
        // replace remaining self-reads on zero-initialized __VdlyVal__ word writes with 0.
        std::vector<AstNodeAssign*> wordSelAssigns;
        funcp->foreach([&](AstNodeAssign* assignp) {
            const AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel);
            if (!wselp || !VN_IS(wselp->fromp(), VarRef) || !VN_IS(wselp->bitp(), Const)) return;
            wordSelAssigns.push_back(assignp);
        });
        std::unordered_set<AstNodeAssign*> deletedWordSelAssigns;
        for (AstNodeAssign* const s1 : wordSelAssigns) {
            if (deletedWordSelAssigns.count(s1)) continue;
            const AstWordSel* const wsel1 = VN_AS(s1->lhsp(), WordSel);
            const AstVar* const varp = VN_AS(wsel1->fromp(), VarRef)->varp();
            const int w = static_cast<int>(VN_AS(wsel1->bitp(), Const)->toUInt());
            bool isUnguarded = true;
            for (AstNode* p = s1; p && p != funcp;) {
                while (p->backp() && p->backp()->nextp() == p) p = p->backp();
                p = p->backp();
                if (VN_IS(p, If) || VN_IS(p, Loop)) {
                    isUnguarded = false;
                    break;
                }
            }
            const bool isFirstTopCombWrite
                = !varp->btrsimClockedState() && isUnguarded
                  && seenFirstCombWordWrite.insert({varp, w}).second;
            if (varp->name().find("__VdlyVal__") != std::string::npos
                || varp->name().find("__Vdly_Val__") != std::string::npos
                || isFirstTopCombWrite) {
                std::vector<AstWordSel*> selfReads;
                s1->rhsp()->foreach([&](AstWordSel* rwselp) {
                    const AstVarRef* const rrefp = VN_CAST(rwselp->fromp(), VarRef);
                    const AstConst* const rbitp = VN_CAST(rwselp->bitp(), Const);
                    if (rrefp && rrefp->varp() == varp && rbitp
                        && static_cast<int>(rbitp->toUInt()) == w) {
                        selfReads.push_back(rwselp);
                    }
                });
                for (AstWordSel* const rwselp : selfReads) {
                    AstConst* const z = new AstConst{rwselp->fileline(),
                                                     V3Number{rwselp, 32, 0}};
                    rwselp->replaceWith(z);
                    VL_DO_DANGLING(rwselp->deleteTree(), rwselp);
                }
            }
            while (true) {
                std::vector<AstNodeAssign*> temps;
                AstNode* candp = s1->nextp();
                for (; candp; candp = candp->nextp()) {
                    AstNodeAssign* const tAssignp = VN_CAST(candp, NodeAssign);
                    const AstVarRef* tRefp = tAssignp ? VN_CAST(tAssignp->lhsp(), VarRef)
                                                      : nullptr;
                    if (!tRefp && tAssignp) {
                        if (const AstWordSel* const twsp = VN_CAST(tAssignp->lhsp(), WordSel)) {
                            tRefp = VN_CAST(twsp->fromp(), VarRef);
                        }
                    }
                    if (!tRefp || tRefp->varp()->name().find("__Vtemp") == std::string::npos) break;
                    if (tAssignp->exists([&](const AstVarRef* r) { return r->varp() == varp; })) {
                        break;
                    }
                    temps.push_back(tAssignp);
                }
                AstNodeAssign* const s2 = VN_CAST(candp, NodeAssign);
                const AstWordSel* const wsel2 = s2 ? VN_CAST(s2->lhsp(), WordSel) : nullptr;
                if (!wsel2 || !VN_IS(wsel2->fromp(), VarRef) || !VN_IS(wsel2->bitp(), Const)) break;
                if (VN_AS(wsel2->fromp(), VarRef)->varp() != varp
                    || static_cast<int>(VN_AS(wsel2->bitp(), Const)->toUInt()) != w) {
                    break;
                }
                for (AstNodeAssign* const tAssignp : temps) {
                    s1->addHereThisAsNext(tAssignp->unlinkFrBack());
                }
                std::vector<AstWordSel*> s2Reads;
                s2->rhsp()->foreach([&](AstWordSel* rwselp) {
                    const AstVarRef* const rrefp = VN_CAST(rwselp->fromp(), VarRef);
                    const AstConst* const rbitp = VN_CAST(rwselp->bitp(), Const);
                    if (rrefp && rrefp->varp() == varp && rbitp
                        && static_cast<int>(rbitp->toUInt()) == w) {
                        s2Reads.push_back(rwselp);
                    }
                });
                for (AstWordSel* const rwselp : s2Reads) {
                    AstNodeExpr* clonep = s1->rhsp()->cloneTree(false);
                    if (const AstAnd* const pAndp = VN_CAST(rwselp->backp(), And)) {
                        const AstConst* const mask2p
                            = (pAndp->lhsp() == rwselp) ? VN_CAST(pAndp->rhsp(), Const)
                                                        : VN_CAST(pAndp->lhsp(), Const);
                        if (mask2p) {
                            const uint32_t m2 = mask2p->toUInt();
                            std::vector<std::pair<AstAnd*, uint32_t>> narrowAnds;
                            clonep->foreach([&](AstWordSel* innerWsp) {
                                const AstVarRef* const irp = VN_CAST(innerWsp->fromp(), VarRef);
                                const AstConst* const ibp = VN_CAST(innerWsp->bitp(), Const);
                                if (!irp || irp->varp() != varp || !ibp
                                    || static_cast<int>(ibp->toUInt()) != w) return;
                                AstAnd* const iAndp = VN_CAST(innerWsp->backp(), And);
                                if (!iAndp) return;
                                const AstConst* const mask1p
                                    = (iAndp->lhsp() == innerWsp) ? VN_CAST(iAndp->rhsp(), Const)
                                                                  : VN_CAST(iAndp->lhsp(), Const);
                                if (!mask1p) return;
                                for (const AstNode* p = iAndp; p && p != clonep; p = p->backp()) {
                                    if (!VN_IS(p, Or) && !VN_IS(p, And)) return;
                                }
                                narrowAnds.emplace_back(iAndp, mask1p->toUInt() & m2);
                            });
                            for (const auto& kv : narrowAnds) {
                                if (kv.second == 0U) {
                                    AstConst* const z = new AstConst{kv.first->fileline(),
                                                                     V3Number{kv.first, 32, 0}};
                                    if (kv.first == clonep) {
                                        clonep = z;
                                    } else {
                                        kv.first->replaceWith(z);
                                    }
                                    VL_DO_DANGLING(kv.first->deleteTree(), kv.first);
                                } else {
                                    AstConst* const oldCp
                                        = VN_IS(kv.first->lhsp(), Const)
                                              ? VN_AS(kv.first->lhsp(), Const)
                                              : VN_AS(kv.first->rhsp(), Const);
                                    AstConst* const newCp = new AstConst{
                                        oldCp->fileline(), V3Number{oldCp, 32, kv.second}};
                                    oldCp->replaceWith(newCp);
                                    VL_DO_DANGLING(oldCp->deleteTree(), oldCp);
                                }
                            }
                        }
                    }
                    rwselp->replaceWith(clonep);
                    VL_DO_DANGLING(rwselp->deleteTree(), rwselp);
                }
                AstNodeExpr* const newRhsp = s2->rhsp()->unlinkFrBack();
                s1->rhsp()->replaceWith(newRhsp);
                deletedWordSelAssigns.insert(s2);
                VL_DO_DANGLING(s2->unlinkFrBack()->deleteTree(), s2);
            }
        }
        // 1d. Hoist intervening __Vtemp scalar assignments before AstWordSel runs and
        // sort same-variable sibling AstWordSel runs into ascending word order so
        // findWordWriteRun() coalesces all words of the same wide variable into one vertex.
        std::unordered_set<AstNode*> visitedWordSelRun;
        for (AstNodeAssign* const s1 : wordSelAssigns) {
            if (deletedWordSelAssigns.count(s1) || visitedWordSelRun.count(s1)) continue;
            const WordWriteStmt first = matchWordWriteStmt(s1);
            if (!first.lhsVarp) continue;
            const auto readsTargetVar = [&](const AstNodeAssign* ap, int selfWord) {
                return ap->rhsp()->exists([&](const AstVarRef* r) {
                    if (r->varp() != first.lhsVarp || !r->access().isReadOrRW()) return false;
                    const AstWordSel* const rws = VN_CAST(r->backp(), WordSel);
                    const AstConst* const rc
                        = (rws && rws->fromp() == r) ? VN_CAST(rws->bitp(), Const) : nullptr;
                    return !rc || rc->toSInt() != selfWord;
                });
            };
            if (readsTargetVar(s1, first.word)) continue;
            std::vector<std::pair<int, AstNodeAssign*>> runStmts{{first.word, s1}};
            std::unordered_set<int> seenWords{first.word};
            visitedWordSelRun.insert(s1);
            AstNode* runHeadp = s1;
            AstNode* runTailp = s1;
            while (true) {
                std::vector<AstNodeAssign*> temps;
                AstNode* candp = runTailp->nextp();
                for (; candp; candp = candp->nextp()) {
                    AstNodeAssign* const tAssignp = VN_CAST(candp, NodeAssign);
                    const AstVarRef* tRefp = tAssignp ? VN_CAST(tAssignp->lhsp(), VarRef)
                                                      : nullptr;
                    if (!tRefp && tAssignp) {
                        if (const AstWordSel* const twsp = VN_CAST(tAssignp->lhsp(), WordSel)) {
                            tRefp = VN_CAST(twsp->fromp(), VarRef);
                        }
                    }
                    if (!tRefp || tRefp->varp()->name().find("__Vtemp") == std::string::npos) break;
                    if (tAssignp->exists([&](const AstVarRef* r) {
                            return r->varp() == first.lhsVarp;
                        })) {
                        break;
                    }
                    temps.push_back(tAssignp);
                }
                AstNodeAssign* const candAssignp = VN_CAST(candp, NodeAssign);
                const WordWriteStmt next = candp ? matchWordWriteStmt(candp) : WordWriteStmt{};
                if (next.lhsVarp != first.lhsVarp || !candAssignp
                    || !seenWords.insert(next.word).second
                    || readsTargetVar(candAssignp, next.word)) {
                    break;
                }
                for (AstNodeAssign* const tAssignp : temps) {
                    runHeadp->addHereThisAsNext(tAssignp->unlinkFrBack());
                }
                runStmts.emplace_back(next.word, candAssignp);
                visitedWordSelRun.insert(candAssignp);
                runTailp = candp;
            }
            if (runStmts.size() >= 2
                && !std::is_sorted(runStmts.begin(), runStmts.end(),
                                   [](const auto& a, const auto& b) { return a.first < b.first; })) {
                std::sort(runStmts.begin(), runStmts.end(),
                          [](const auto& a, const auto& b) { return a.first < b.first; });
                if (runStmts[0].second != runHeadp) {
                    runHeadp->addHereThisAsNext(runStmts[0].second->unlinkFrBack());
                }
                for (size_t i = 1; i < runStmts.size(); ++i) {
                    runStmts[i - 1].second->addNextHere(runStmts[i].second->unlinkFrBack());
                }
            }
        }

        // 2. Expand whole-variable AstConst assignments to wide (>64-bit) scalars into AstWordSel.
        std::vector<AstNodeAssign*> wideConstAssigns;
        funcp->foreach([&](AstNodeAssign* assignp) {
            const AstVarRef* const lhsRefp = VN_CAST(assignp->lhsp(), VarRef);
            if (!lhsRefp || !VN_IS(assignp->rhsp(), Const)) return;
            AstVar* const varp = lhsRefp->varp();
            if (!varp->dtypep() || VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) return;
            if (edgeBitWidth(varp) <= 64) return;
            wideConstAssigns.push_back(assignp);
        });
        for (AstNodeAssign* const assignp : wideConstAssigns) {
            AstVar* const varp = VN_AS(assignp->lhsp(), VarRef)->varp();
            const AstConst* const constp = VN_AS(assignp->rhsp(), Const);
            const int numWords = varp->dtypep()->widthWords();
            FileLine* const fl = assignp->fileline();
            AstNode* firstNewp = nullptr;
            for (int w = 0; w < numWords; ++w) {
                AstWordSel* const wselp = new AstWordSel{
                    fl, new AstVarRef{fl, varp, VAccess::WRITE},
                    new AstConst{fl, V3Number{assignp, 32, static_cast<uint32_t>(w)}}};
                AstConst* const wvalp
                    = new AstConst{fl, V3Number{assignp, 32, constp->num().edataWord(w)}};
                AstNodeAssign* const newAssignp
                    = VN_IS(assignp, AssignDly)
                          ? static_cast<AstNodeAssign*>(new AstAssignDly{fl, wselp, wvalp})
                          : static_cast<AstNodeAssign*>(new AstAssign{fl, wselp, wvalp});
                if (!firstNewp) {
                    firstNewp = newAssignp;
                } else {
                    firstNewp->addNext(newAssignp);
                }
            }
            if (firstNewp) {
                assignp->replaceWith(firstNewp);
                VL_DO_DANGLING(assignp->deleteTree(), assignp);
            }
        }

        // 2b. Split remaining non-Const whole-variable assignments to multi-write wide (>64b)
        // scalars via a single-write wide temp followed by per-word AstWordSel copies.
        std::unordered_map<const AstVar*, int> wideWord0AndWholeWrites;
        funcp->foreach([&](AstNodeAssign* assignp) {
            if (const AstVarRef* const lrefp = VN_CAST(assignp->lhsp(), VarRef)) {
                const AstVar* const varp = lrefp->varp();
                if (!varp->dtypep() || VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType)) return;
                if (edgeBitWidth(varp) > 64) ++wideWord0AndWholeWrites[varp];
            } else if (const AstWordSel* const wselp = VN_CAST(assignp->lhsp(), WordSel)) {
                const AstVarRef* const lrefp = VN_CAST(wselp->fromp(), VarRef);
                const AstConst* const idxp = VN_CAST(wselp->bitp(), Const);
                if (lrefp && idxp && idxp->toSInt() == 0 && edgeBitWidth(lrefp->varp()) > 64) {
                    ++wideWord0AndWholeWrites[lrefp->varp()];
                }
            }
        });
        std::vector<AstNodeAssign*> wideWholeAssigns;
        funcp->foreach([&](AstNodeAssign* assignp) {
            const AstVarRef* const lrefp = VN_CAST(assignp->lhsp(), VarRef);
            if (!lrefp) return;
            const AstVar* const varp = lrefp->varp();
            if (wideWord0AndWholeWrites[varp] >= 2) wideWholeAssigns.push_back(assignp);
        });
        int wideSplitIdx = 0;
        for (AstNodeAssign* const assignp : wideWholeAssigns) {
            AstVarRef* const lhsRefp = VN_AS(assignp->lhsp(), VarRef);
            AstVar* const varp = lhsRefp->varp();
            FileLine* const fl = assignp->fileline();
            const int numWords = varp->dtypep()->widthWords();
            AstNode* prevp = assignp;
            if (VN_IS(assignp->rhsp(), CReset)) {
                for (int w = 0; w < numWords; ++w) {
                    AstWordSel* const lwselp = new AstWordSel{
                        fl, new AstVarRef{fl, varp, VAccess::WRITE},
                        new AstConst{fl, V3Number{assignp, 32, static_cast<uint32_t>(w)}}};
                    AstConst* const wvalp = new AstConst{fl, V3Number{assignp, 32, 0}};
                    AstNodeAssign* const cpAssignp = assignp->cloneType(lwselp, wvalp);
                    prevp->addNextHere(cpAssignp);
                    prevp = cpAssignp;
                }
                VL_DO_DANGLING(assignp->unlinkFrBack()->deleteTree(), assignp);
                continue;
            }
            const AstVarRef* const rhsRefp = VN_CAST(assignp->rhsp(), VarRef);
            AstVar* srcVarp = (rhsRefp && rhsRefp->varp() != varp) ? rhsRefp->varp() : nullptr;
            if (!srcVarp) {
                const std::string tmpName
                    = varp->name() + "__Vbtrsim_wsplit_" + std::to_string(wideSplitIdx++);
                srcVarp = new AstVar{fl, VVarType::MODULETEMP, tmpName, varp->dtypep()};
                netlistp->topModulep()->addStmtsp(srcVarp);
                lhsRefp->replaceWith(new AstVarRef{fl, srcVarp, VAccess::WRITE});
                VL_DO_DANGLING(lhsRefp->deleteTree(), lhsRefp);
            }
            for (int w = 0; w < numWords; ++w) {
                AstWordSel* const lwselp = new AstWordSel{
                    fl, new AstVarRef{fl, varp, VAccess::WRITE},
                    new AstConst{fl, V3Number{assignp, 32, static_cast<uint32_t>(w)}}};
                AstWordSel* const rwselp = new AstWordSel{
                    fl, new AstVarRef{fl, srcVarp, VAccess::READ},
                    new AstConst{fl, V3Number{assignp, 32, static_cast<uint32_t>(w)}}};
                AstNodeAssign* const cpAssignp = assignp->cloneType(lwselp, rwselp);
                prevp->addNextHere(cpAssignp);
                prevp = cpAssignp;
            }
            if (rhsRefp && rhsRefp->varp() != varp) {
                VL_DO_DANGLING(assignp->unlinkFrBack()->deleteTree(), assignp);
            }
        }

        // 3. Inline ConstPool (varp->isConst()) AstWordSel and AstArraySel reads.
        std::vector<AstWordSel*> constWordSels;
        funcp->foreach([&](AstWordSel* wselp) {
            const AstVarRef* const refp = VN_CAST(wselp->fromp(), VarRef);
            if (!refp || !refp->access().isReadOnly() || !refp->varp()->isConst()) return;
            if (!VN_IS(refp->varp()->valuep(), Const) || !refp->varp()->dtypep()) return;
            if (!VN_IS(wselp->bitp(), Const) && refp->varp()->dtypep()->widthWords() > 256) return;
            constWordSels.push_back(wselp);
        });
        for (AstWordSel* const wselp : constWordSels) {
            const AstVarRef* const refp = VN_AS(wselp->fromp(), VarRef);
            const AstConst* const cvalp = VN_AS(refp->varp()->valuep(), Const);
            FileLine* const fl = wselp->fileline();
            if (const AstConst* const bitConstp = VN_CAST(wselp->bitp(), Const)) {
                const int w = bitConstp->toSInt();
                AstConst* const newConstp
                    = new AstConst{fl, V3Number{wselp, 32, cvalp->num().edataWord(w)}};
                wselp->replaceWith(newConstp);
                VL_DO_DANGLING(wselp->deleteTree(), wselp);
            } else {
                const int numWords = refp->varp()->dtypep()->widthWords();
                AstNodeExpr* const idxExprp = wselp->bitp();
                AstNodeExpr* accp
                    = new AstConst{fl, V3Number{wselp, 32, cvalp->num().edataWord(numWords - 1)}};
                for (int w = numWords - 2; w >= 0; --w) {
                    AstNodeExpr* const condp = new AstEq{
                        fl, idxExprp->cloneTree(false),
                        new AstConst{fl, V3Number{wselp, idxExprp->width(),
                                                  static_cast<uint32_t>(w)}}};
                    AstNodeExpr* const wConstp
                        = new AstConst{fl, V3Number{wselp, 32, cvalp->num().edataWord(w)}};
                    accp = new AstCond{fl, condp, wConstp, accp};
                }
                wselp->replaceWith(accp);
                VL_DO_DANGLING(wselp->deleteTree(), wselp);
            }
        }

        std::vector<AstArraySel*> constArraySels;
        funcp->foreach([&](AstArraySel* aselp) {
            const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
            if (!refp || !refp->access().isReadOnly() || !refp->varp()->isConst()) return;
            if (!VN_IS(refp->varp()->valuep(), ConsArray)) return;
            const AstUnpackArrayDType* const arrDtp
                = VN_CAST(refp->varp()->dtypep()->skipRefp(), UnpackArrayDType);
            if (!arrDtp) return;
            const AstNodeDType* const elemDtp = arrDtp->subDTypep()->skipRefp();
            if (VN_IS(elemDtp, UnpackArrayDType) || elemDtp->width() > 64) return;
            if (!VN_IS(aselp->bitp(), Const) && arrDtp->elementsConst() > 256) return;
            constArraySels.push_back(aselp);
        });
        for (AstArraySel* const aselp : constArraySels) {
            const AstVarRef* const refp = VN_AS(aselp->fromp(), VarRef);
            const AstConsArray* const initp = VN_AS(refp->varp()->valuep(), ConsArray);
            const AstUnpackArrayDType* const arrDtp
                = VN_AS(refp->varp()->dtypep()->skipRefp(), UnpackArrayDType);
            AstNodeDType* const elemDtp = arrDtp->subDTypep()->skipRefp();
            FileLine* const fl = aselp->fileline();
            if (const AstConst* const idxp = VN_CAST(aselp->bitp(), Const)) {
                AstConst* const c = extractConstArrayElem(initp, idxp->toSInt(), elemDtp, fl);
                aselp->replaceWith(c);
                VL_DO_DANGLING(aselp->deleteTree(), aselp);
            } else {
                const int numElems = arrDtp->elementsConst();
                AstNodeExpr* const idxExprp = aselp->bitp();
                AstNodeExpr* accp = extractConstArrayElem(initp, numElems - 1, elemDtp, fl);
                for (int e = numElems - 2; e >= 0; --e) {
                    AstNodeExpr* const condp = new AstEq{
                        fl, idxExprp->cloneTree(false),
                        new AstConst{fl, V3Number{aselp, idxExprp->width(),
                                                  static_cast<uint32_t>(e)}}};
                    accp = new AstCond{fl, condp, extractConstArrayElem(initp, e, elemDtp, fl),
                                       accp};
                }
                aselp->replaceWith(accp);
                VL_DO_DANGLING(aselp->deleteTree(), aselp);
            }
        }
    }

    // 4. Expand dynamic reads of constant-written combinational 1D unpacked arrays.
    std::unordered_map<const AstVar*, int> constWrites, nonConstWrites, internalDynReads;
    for (AstCFunc* const funcp : scopes) {
        const bool isNba = funcp->name().find("_nba") != std::string::npos;
        funcp->foreach([&](const AstVarRef* refp) {
            const AstVar* const varp = refp->varp();
            if (!varp || varp->isPrimaryIO() || varp->isConst() || varp->btrsimClockedState()) return;
            if (!varp->dtypep()) return;
            const AstUnpackArrayDType* const arrDtp
                = VN_CAST(varp->dtypep()->skipRefp(), UnpackArrayDType);
            if (!arrDtp || arrDtp->elementsConst() <= 0 || arrDtp->elementsConst() > 64) return;
            const AstNodeDType* const elemDtp = arrDtp->subDTypep()->skipRefp();
            if (VN_IS(elemDtp, UnpackArrayDType) || elemDtp->width() > 64) return;
            const AstArraySel* const aselp = VN_CAST(refp->backp(), ArraySel);
            if (refp->access().isWriteOrRW()) {
                if (aselp && aselp->fromp() == refp && VN_IS(aselp->bitp(), Const)
                    && VN_IS(aselp->backp(), NodeAssign)
                    && VN_AS(aselp->backp(), NodeAssign)->lhsp() == aselp) {
                    ++constWrites[varp];
                } else {
                    ++nonConstWrites[varp];
                }
            } else if (aselp && aselp->fromp() == refp && !VN_IS(aselp->bitp(), Const)) {
                const AstNode* curp = aselp;
                while (curp && !VN_IS(curp, NodeStmt)) curp = curp->backp();
                bool onlyWritesPrimaryOut = false;
                if (const AstNodeAssign* const ap = VN_CAST(curp, NodeAssign)) {
                    if (const AstVarRef* const lhsRefp = VN_CAST(ap->lhsp(), VarRef)) {
                        if (lhsRefp->varp() && lhsRefp->varp()->isPrimaryIO()) {
                            onlyWritesPrimaryOut = true;
                        }
                    }
                }
                if (isNba || !onlyWritesPrimaryOut) ++internalDynReads[varp];
            }
        });
    }
    for (const auto& kv : constWrites) {
        if (kv.second > 0 && nonConstWrites[kv.first] == 0 && internalDynReads[kv.first] > 0) {
            expandedCombArrays.insert(kv.first);
        }
    }
    if (!expandedCombArrays.empty()) {
        for (AstCFunc* const funcp : scopes) {
            std::vector<AstArraySel*> dynReads;
            funcp->foreach([&](AstArraySel* aselp) {
                if (VN_IS(aselp->bitp(), Const)) return;
                const AstVarRef* const refp = VN_CAST(aselp->fromp(), VarRef);
                if (!refp || !refp->access().isReadOnly()) return;
                if (expandedCombArrays.count(refp->varp())) dynReads.push_back(aselp);
            });
            for (AstArraySel* const aselp : dynReads) {
                AstVarRef* const refp = VN_AS(aselp->fromp(), VarRef);
                const AstUnpackArrayDType* const arrDtp
                    = VN_AS(refp->varp()->dtypep()->skipRefp(), UnpackArrayDType);
                const int numElems = arrDtp->elementsConst();
                FileLine* const fl = aselp->fileline();
                AstNodeExpr* const idxExprp = aselp->bitp();
                AstNodeExpr* accp = new AstArraySel{
                    fl, refp->cloneTree(false),
                    new AstConst{fl, V3Number{aselp, 32, static_cast<uint32_t>(numElems - 1)}}};
                for (int e = numElems - 2; e >= 0; --e) {
                    AstNodeExpr* const condp = new AstEq{
                        fl, idxExprp->cloneTree(false),
                        new AstConst{fl, V3Number{aselp, idxExprp->width(),
                                                  static_cast<uint32_t>(e)}}};
                    AstNodeExpr* const elemSelp = new AstArraySel{
                        fl, refp->cloneTree(false),
                        new AstConst{fl, V3Number{aselp, 32, static_cast<uint32_t>(e)}}};
                    accp = new AstCond{fl, condp, elemSelp, accp};
                }
                aselp->replaceWith(accp);
                VL_DO_DANGLING(aselp->deleteTree(), aselp);
            }
        }
    }
}

}  // namespace

std::unique_ptr<BtrSimTaskGraph> BtrSimTaskGraph::build(AstNetlist* netlistp) {
    if (!netlistp) netlistp = v3Global.rootp();
    const std::vector<AstCFunc*> phaseRoots = findPhaseRoots(netlistp);
    UASSERT_OBJ(!phaseRoots.empty(), netlistp,
                "ButterSim backend: no '_eval_phase__*' functions found on netlist");

    std::unordered_set<const AstVar*> expandedCombArrays;
    preprocessNetlistForBtrSim(netlistp, phaseRoots, expandedCombArrays);

    std::vector<AstCFunc*> reachableScopes;
    std::unordered_set<AstCFunc*> seenReachableScopes;
    for (AstCFunc* const rootp : phaseRoots) {
        collectReachableFuncScopes(rootp, reachableScopes, seenReachableScopes);
    }
    std::unordered_set<const AstVar*> dynamicArrayVars;
    for (AstCFunc* const funcp : reachableScopes) {
        funcp->foreach([&](const AstArraySel* selp) {
            if (VN_IS(selp->bitp(), Const)) return;
            if (const AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef)) {
                if (expandedCombArrays.count(refp->varp())) return;
                dynamicArrayVars.insert(refp->varp());
            }
        });
    }
    UINFO(4, "V3BtrSimGraph::build(): " << dynamicArrayVars.size() << " dynamic-array variable(s)");

    auto graphp = std::make_unique<BtrSimTaskGraph>();
    BtrSimGraphBuilder builder{*graphp, std::move(dynamicArrayVars)};
    builder.build(phaseRoots);
    std::cout.flush();
    return graphp;
}
