// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: ButterSim per-task C++ code generation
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

#include "V3BtrSimDEmitTask.h"

#include "common/V3BtrSimGraph.h"
#include "common/V3BtrSimTiles.h"

#include <algorithm>
#include <map>
#include <set>
#include <sstream>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Standard Verilator per-file debug convention (see V3Error.h's VL_DEFINE_DEBUG_FUNCTIONS)
// - toggle with '--debugi-V3BtrSimDEmitTask=N'. Permanent, not throwaway - see the matching
// comment in V3BtrSimDAllocateArgs.cpp for why.
VL_DEFINE_DEBUG_FUNCTIONS;

//=============================================================================

namespace {

int wordsForBits(uint32_t bitWidth) { return static_cast<int>((bitWidth + 63) / 64); }

// Identical in spirit to V3BtrSimDAllocateArgs.cpp's own effectiveSegments() - duplicated
// here rather than shared via a header, since the two passes' internal helpers were
// never factored into a common location (matching the existing precedent of canReach()
// being independently duplicated between V3BtrSimDCoarsen.cpp and V3BtrSimDAllocateArgs.cpp).
// Gives the uniform "what (var, wordOffset, wordCount) does this edge's payload
// represent" view this file needs for both reconstructing a real task's inputs
// (walking inEdges()) and emitting its outputs (walking outEdges()), regardless of
// whether the edge is a plain producer/consumer edge, a DTT chunk, or a fan-tree
// aggregate relay. Once allocated, a plain edge's segment always spans
// argSlotCount()+memWordCount() words (both the direct and memory-resident portions,
// which this file's own emitReconstructFromEdge()/emitOutgoingEdge() split back apart
// word-by-word using that same edge's own argSlotCount() directly) - NOT argSlotCount()
// alone, which would silently drop or undercount any memory-resident portion (a real
// bug this exact mismatch caused - see V3BtrSimDAllocateArgs.cpp's matching copy of this
// function for the full account. Kept in sync with that copy by hand, same as
// everything else duplicated between the two files.)
// Slices [startWord, startWord+wordCount) out of a concatenated segment list - mirrors
// V3BtrSimDAllocateArgs.cpp's own sliceSegments(), same duplication rationale as above.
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
// tests/stress/stress.v - see V3BtrSimDAllocateArgs.cpp's matching copy of this function for the
// full account): once an edge that is itself a fan-tree aggregate (segments() non-empty)
// gets allocated with a *cross-tile* split, only its direct portion (argSlotCount()) is
// reflected on the edge itself - the DTT-delivered remainder arrives via separate DTT
// chunk vertices, never via this edge's own memWordCount(). Returning segments() whole
// for such an edge over-counts by that DTT-delivered remainder once this edge is later
// redirected (wrapped by a further fan-tree level) - the redirect only ever copies the
// direct portion forward, so the DTT remainder ends up counted twice (once via this
// edge's stale segments(), once via its own still-existing DTT chunks). Fixed by
// checking "is this edge allocated" *first*, and slicing segments() down to
// argSlotCount()+memWordCount() (the true "still flows through this edge" total) rather
// than returning it whole.
std::vector<BtrSimVarSegment> effectiveSegments(const BtrSimTaskEdge* edgep) {
    if (edgep->isWar()) return {};
    if (!edgep->packedFields().empty()) {
        std::vector<BtrSimVarSegment> out;
        out.reserve(edgep->packedFields().size());
        for (const BtrSimPackedField& f : edgep->packedFields()) {
            out.push_back(BtrSimVarSegment{f.varp, f.varWord, 1});
        }
        return out;
    }
    const bool allocated = edgep->argSlot() != -1 || edgep->memOffset() != -1;
    if (allocated) {
        const int words = edgep->argSlotCount() + edgep->memWordCount();
        if (words <= 0) return {};
        if (!edgep->segments().empty()) return sliceSegments(edgep->segments(), 0, words);
        return {BtrSimVarSegment{edgep->var(), edgep->wordOffset(), words}};
    }
    if (!edgep->segments().empty()) return edgep->segments();
    return {BtrSimVarSegment{edgep->var(), edgep->wordOffset(), wordsForBits(edgep->bitWidth())}};
}

struct PayloadPlace final {
    const AstVar* varp;
    int varWord;  // Word offset within varp's own flattened layout
    int payloadWord;  // Which of the edge's payload words holds this field
    int bitOffset;
    int bitWidth;
    bool isTopOfWord = false;
    bool isWholeWord() const { return bitOffset == 0 && bitWidth >= 64; }
};

std::vector<PayloadPlace> payloadPlaces(const BtrSimTaskEdge* edgep) {
    std::vector<PayloadPlace> places;
    if (!edgep->packedFields().empty()) {
        UASSERT(edgep->packedWordCount() <= edgep->argSlotCount() + edgep->memWordCount(),
                "ButterSim backend: packed payload needs "
                    + cvtToStr(edgep->packedWordCount()) + " words but the edge was allocated "
                    + cvtToStr(edgep->argSlotCount() + edgep->memWordCount()));
        std::unordered_map<int, int> maxEndBit;
        for (const BtrSimPackedField& f : edgep->packedFields()) {
            maxEndBit[f.payloadWord]
                = std::max(maxEndBit[f.payloadWord], f.bitOffset + f.bitWidth);
        }
        for (const BtrSimPackedField& f : edgep->packedFields()) {
            const bool isTop = (f.bitOffset + f.bitWidth == maxEndBit[f.payloadWord]);
            places.push_back(
                PayloadPlace{f.varp, f.varWord, f.payloadWord, f.bitOffset, f.bitWidth, isTop});
        }
        return places;
    }
    int cursor = 0;
    for (const BtrSimVarSegment& seg : effectiveSegments(edgep)) {
        for (int w = 0; w < seg.wordCount; ++w) {
            places.push_back(PayloadPlace{seg.varp, seg.wordOffset + w, cursor, 0, 64, true});
            ++cursor;
        }
    }
    return places;
}

string bitMaskLiteral(int bitWidth) {
    if (bitWidth >= 64) return "0xffffffffffffffffULL";
    return "((1ULL << " + cvtToStr(bitWidth) + ") - 1)";
}

string extractField(const string& wordExpr, const PayloadPlace& pl) {
    if (pl.isWholeWord() || (pl.bitOffset == 0 && pl.isTopOfWord)) return wordExpr;
    if (pl.bitOffset == 0) {
        return "((" + wordExpr + ") & " + bitMaskLiteral(pl.bitWidth) + ")";
    }
    if (pl.isTopOfWord) {
        return "((" + wordExpr + ") >> " + cvtToStr(pl.bitOffset) + ")";
    }
    std::ostringstream out;
    out << "((" << wordExpr << ") >> " << pl.bitOffset << " & " << bitMaskLiteral(pl.bitWidth)
        << ")";
    return out.str();
}

string combineWord(const std::vector<std::pair<PayloadPlace, string>>& fields) {
    if (fields.size() == 1 && fields.front().first.isWholeWord()) return fields.front().second;
    std::ostringstream out;
    bool first = true;
    for (const auto& fieldVal : fields) {
        if (!first) out << " | ";
        first = false;
        const int width = fieldVal.first.bitWidth;
        const int offset = fieldVal.first.bitOffset;
        const string masked = (width >= 64)
                                  ? ("static_cast<uint64_t>(" + fieldVal.second + ")")
                                  : ("(static_cast<uint64_t>(" + fieldVal.second + ") & "
                                     + bitMaskLiteral(width) + ")");
        if (offset == 0) {
            out << masked;
        } else {
            out << "(" << masked << " << " << offset << ")";
        }
    }
    return out.str();
}

// Identifies one fresh-local slot within a real task's generated function: a variable,
// plus (for an array) which element - mirrors V3BtrSimGraph.cpp's own VarKey (again,
// duplicated rather than shared - see the comment above).
struct VarKey {
    const AstVar* varp;
    int elem;
    bool operator==(const VarKey& o) const { return varp == o.varp && elem == o.elem; }
};
struct VarKeyHash {
    size_t operator()(const VarKey& k) const {
        return std::hash<const AstVar*>()(k.varp) ^ (std::hash<int>()(k.elem) << 1);
    }
};

bool isArrayVar(const AstVar* varp) {
    return varp->dtypep() && VN_IS(varp->dtypep()->skipRefp(), UnpackArrayDType);
}

// Words per array element (or words for the whole variable, if not an array) - see
// V3BtrSimGraph.h's BtrSimTaskEdge::wordOffset() comment: an AstUnpackArrayDType's own
// width() is inherited from its element sub-type (Verilator's own "backward
// compatibility" convention - V3AstNodeDType.h's widthFromSub()), so this one
// expression is correct uniformly for both a scalar var and an array var's element.
int wordsPerElement(const AstVar* varp) {
    return wordsForBits(varp->dtypep() ? varp->dtypep()->width() : 64);
}

int elemFromWordOffset(const AstVar* varp, int wordOffset) {
    return isArrayVar(varp) ? (wordOffset / wordsPerElement(varp)) : -1;
}

// Like V3BtrSimTiles.h's btrsimTileMemRef(), but for a *runtime-computed* word index (a
// C++ expression, not a compile-time int) - needed only for a dynamic-array access
// (see emitDynArrayAccessItem() below), where the accessed word depends on a value only
// known once the task actually runs. Kept local to this file (not added to
// V3BtrSimTiles.h) since nothing outside task codegen ever needs a runtime-indexed
// tile-memory reference - every other tile-memory access anywhere in this backend
// (ordinary same-tile spills, DTT chunks, fan-tree relays) has a compile-time-known
// word offset by construction.
string btrsimTileMemRefExpr(int tileId, const string& wordIdxExpr) {
    return btrsimTileMemArrayName(tileId) + "[" + wordIdxExpr + "]";
}

// Tile-memory reference for one word of a memory RELAY (an ordinary edge's memory-resident
// portion, or a DTT chunk's landing area) - not for a dynamic array, which has its own
// barrier-based protection and is addressed elsewhere in this file.
//
// A SAME-CYCLE relay needs one word: the writer fills it earlier in the cycle and the reader,
// which is same-cycle-downstream of the writer by construction, reads it later in that same
// cycle.
//
// A CROSS-CYCLE relay needs TWO, indexed by cycle parity. Its reader wants the value the writer
// produced in the PREVIOUS cycle, but with a single word the writer overwrites it during the
// reader's own cycle, and which value the reader sees comes down to nothing more than which of
// the two sits earlier in the cycle. That is not a race in the threading sense - it is
// deterministic and deterministically wrong. On picorv32 it is how 'mem_state' reached every
// consumer past its commit's position one cycle early (written at offset 8, read at offset 11 of
// the same cycle), which left mem_la_read computed from a next-cycle mem_state and the fetch
// address unable to advance.
//
// A WAR edge cannot fix it. WAR protection means "writer after reader within the cycle", which
// needs the writer's depth raised above the reader's, and V3BtrSimPrioritize's
// finalizeWarCycleClassification() only TESTS existing depths - when the writer already sits
// earlier it demotes the edge to cross-cycle, protecting the next cycle's write instead of this
// one's. Two buffers remove the conflict rather than trying to order around it: the writer uses
// this cycle's parity, the reader the other, so they never touch the same word in one cycle.
// Cycle 0's reader sees the never-written buffer, i.e. zero, which is exactly the zero-filled
// bootstrap descriptor semantics a cross-cycle edge already has.
//
// The two buffers are laid out as [base, base+N) and [base+N, base+2N) for an N-word relay -
// V3BtrSimDAllocateArgs.cpp reserves 2N for exactly this.
string relayMemRef(int tileId, const BtrSimTaskEdge* edgep, int wordIdx, bool isWrite) {
    // The edge's own owning tile, NOT the caller-derived endpoint tile. Offsets are
    // per-tile bump-counter values (see BtrSimTaskEdge::memTileId()'s comment for the
    // seven-word corruption that addressing a copied offset through an endpoint's tile
    // caused on picorv32); the fallback covers only a legacy edge allocated before
    // memTileId existed, which no current path produces.
    const int memTile = edgep->memTileId() >= 0 ? edgep->memTileId() : tileId;
    const int base = edgep->memOffset() + wordIdx;
    const int stride = edgep->memWordCount();
    if (!edgep->isCrossCycle() || stride <= 0) return btrsimTileMemRef(memTile, base);
    // 'btrsim_parity' is hoisted once at the top of any task touching a cross-cycle memory relay.
    const string parity = isWrite ? "btrsim_parity" : "(btrsim_parity ^ 1U)";
    return btrsimTileMemRefExpr(memTile,
                              cvtToStr(base) + " + " + parity + " * " + cvtToStr(stride));
}


// One resolved whole-statement dynamic-array access - see matchWholeDynArrayAccess()'s
// own comment for the exact (deliberately narrow) shape this recognizes. 'idxVarp'
// non-null means a runtime-variable index; null means a compile-time-constant index
// (idxConst) - a "dynamic array" variable's storage is one monolithic tile-memory
// region regardless of which kind a *specific* occurrence happens to use (see
// emitDynArrayAccessItem()), so both must be handled here, not just the
// variable-index case: a design's own constant-indexed writes to such a variable (this
// project's own tests/regfile_small/regfile_small.v: 'arr[0]=in0'), if left to the ordinary per-
// element-scalar path instead, would silently compute into a ordinary local that is
// immediately discarded, never actually persisting anything into the array's real
// tile-memory storage - a real bug, caught by testing this exact shape, not guessed.
struct DynArrayAccess {
    bool isWrite = false;
    AstVar* idxVarp = nullptr;  // Non-null XOR idxConst>=0 XOR idxExprp non-null
    int idxConst = -1;
    // A general index expression (e.g. a bit-extraction the RTL's own index wire was
    // inlined into, once it had no other reader V3Subst/V3Const needed to keep it
    // separate for) - neither a bare variable nor a compile-time constant, but still
    // a fully valid dynamic index. Stored uncloned (matching origs()'s convention);
    // rendered at codegen time (emitDynArrayAccessItem()) via a freshly spliced,
    // real AstAssign into a synthetic local, reusing cloneAndRewire()'s already-
    // general expression-to-C++ rendering rather than hand-parsing the expression's
    // own shape. Found via a real design (tests/rv32i/rv32i.v's own 'regs[rs2]', where
    // 'rs2' - an ordinary bare wire in the RTL - had been inlined by V3Subst/V3Const
    // directly into the AstArraySel's own index position as '(imem_rdata>>20)&0x1f'
    // by the time this pass runs), not anticipated up front.
    AstNode* idxExprp = nullptr;
    AstVar* otherVarp = nullptr;  // Non-null XOR otherExprp non-null
    // A general "other side" expression - e.g. a wide concatenation ('{448'b0,
    // data_in}', a whole-element write-allocate) or any other non-bare-variable
    // value. Stored uncloned (matching origs()'s convention) and rendered at codegen
    // time via cloneAndRewire() into its own fresh, uncached local (mirroring
    // idxExprp's own treatment exactly - same reasoning, same mechanism) - unlike
    // otherVarp, which reuses localFor()'s (varp,elem)-keyed cache since it names a
    // real RTL variable that might be referenced elsewhere in the same task too.
    AstNode* otherExprp = nullptr;
    // -1 (both) means "the whole array element" - the common case, matching every
    // design before tests/cache/cache.v. Otherwise, the constant bit offset/width of a
    // *word-aligned* sub-range of the element that this specific access reads/writes
    // (e.g. 'data_ram[addr_index][511:448]', one 64-bit word of an 8-word/512-bit
    // element) - found on tests/cache/cache.v's own write-hit path, which updates exactly
    // one word of a wide cache line rather than the whole thing. Sub-64-bit word-aligned
    // (32-bit AstWordSel run) and 64-bit-aligned sub-ranges are lowered directly in
    // emitDynArrayAccessItem().
    int sliceLsb = -1;
    int sliceWidth = -1;
    // Read side only (a write-side ternary is a different, not-yet-needed shape - see
    // matchWholeDynArrayAccess()'s own comment): non-null iff this read was matched via
    // the ternary-fallback shape ('otherVar = cond ? fallback : arr[idx]', or the
    // symmetric branch order) rather than a bare 'otherVar = arr[idx]' - condp is the
    // ternary's own (uncloned - see origs()'s convention) condition, fallbackp the
    // OTHER branch's value. Both null for the plain, non-ternary shape.
    AstNode* condp = nullptr;
    AstNode* fallbackp = nullptr;
    // Which branch the array select came from. The matcher accepts both orders, so the
    // emit site must know which one it got: 'cond ? arr[idx] : fallback' (true) needs
    // the tile-memory read in the AstIf's THEN branch, 'cond ? fallback : arr[idx]'
    // (false) in its ELSE. Losing this bit swapped the arms for picorv32's register
    // file ('cpuregs_rs1 = decoded_rs1 ? cpuregs[decoded_rs1] : 0' - x0's hardwired
    // zero puts the array in THEN): every nonzero rs1 read back the fallback 0, so no
    // writeback was ever observable and simple.S looped on its first jal forever.
    // Isolated regression: tests/ternregread/ternregread.v (out_a is this orientation, out_b the
    // mirrored one that always worked).
    bool arrInThen = false;
};

// Recognizes a statement that is *entirely* one dynamic-array access to variable
// 'arrVarp', with a bare-variable, compile-time-constant, or general-expression index
// (see DynArrayAccess::idxExprp's own comment for the last) and either a bare-variable
// or general-expression other side (see DynArrayAccess::otherExprp's own comment):
// 'otherVar = arr[idx]' (a read) or 'arr[idx] = otherExpr' (a write) - optionally with
// the array side wrapped in a constant, word-aligned bit-slice (DynArrayAccess::
// sliceLsb/sliceWidth - e.g. 'arr[idx][511:448] = data_in', tests/cache/cache.v's own
// write-hit path updating one word of a wide cache line). A statement not matching
// this exact shape falls through to the ordinary declareLocalsFromOrigs() path, which
// fails loudly (its own pre-existing UASSERT_OBJ) rather than silently mishandling it -
// the same "document the boundary, don't chase it" precedent already used elsewhere in
// this backend (e.g. the >=40-word --reloop-limit case).
bool matchWholeDynArrayAccess(AstNode* stmtp, const AstVar* arrVarp, DynArrayAccess& out) {
    AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);  // AstAssign or AstAssignDly
    if (!assignp) return false;
    const auto tryMatch = [&](AstArraySel* selp, AstNode* otherSidep, bool isWrite, int sliceLsb,
                               int sliceWidth) -> bool {
        AstVarRef* const arrRefp = VN_CAST(selp->fromp(), VarRef);
        if (!arrRefp || arrRefp->varp() != arrVarp) return false;
        if (AstVarRef* const idxRefp = VN_CAST(selp->bitp(), VarRef)) {
            out.idxVarp = idxRefp->varp();
            out.idxConst = -1;
            out.idxExprp = nullptr;
        } else if (AstConst* const idxConstp = VN_CAST(selp->bitp(), Const)) {
            out.idxVarp = nullptr;
            out.idxConst = static_cast<int>(idxConstp->toSInt());
            out.idxExprp = nullptr;
        } else {
            // General index expression - see DynArrayAccess::idxExprp's own comment.
            out.idxVarp = nullptr;
            out.idxConst = -1;
            out.idxExprp = selp->bitp();
        }
        if (AstVarRef* const otherRefp = VN_CAST(otherSidep, VarRef)) {
            out.otherVarp = otherRefp->varp();
            out.otherExprp = nullptr;
        } else {
            if (!isWrite) return false;
            out.otherVarp = nullptr;
            out.otherExprp = otherSidep;
        }
        out.isWrite = isWrite;
        out.sliceLsb = sliceLsb;
        out.sliceWidth = sliceWidth;
        return true;
    };
    if (AstArraySel* const selp = VN_CAST(assignp->lhsp(), ArraySel)) {
        if (tryMatch(selp, assignp->rhsp(), true, -1, -1)) return true;
    } else if (AstSel* const outerSelp = VN_CAST(assignp->lhsp(), Sel)) {
        // A constant, word-aligned bit-slice wrapping the array select, e.g.
        // 'data_ram[addr_index][511:448] <= data_in' - the slice bounds are always a
        // compile-time constant (a runtime-variable bit-slice offset is a different,
        // not-yet-needed shape - AstSel's own lsbp() would be a non-Const expression,
        // which this deliberately does not match, falling through to the ordinary
        // "not supported" error instead of guessing).
        if (AstArraySel* const selp = VN_CAST(outerSelp->fromp(), ArraySel)) {
            if (AstConst* const lsbp = VN_CAST(outerSelp->lsbp(), Const)) {
                const int lsb = static_cast<int>(lsbp->toSInt());
                const int width = static_cast<int>(outerSelp->width());
                if (tryMatch(selp, assignp->rhsp(), true, lsb, width)) return true;
            }
        }
    }
    if (AstArraySel* const selp = VN_CAST(assignp->rhsp(), ArraySel)) {
        if (tryMatch(selp, assignp->lhsp(), false, -1, -1)) return true;
    }
    // Ternary-gated read: 'otherVar = cond ? fallback : arr[idx]', or the symmetric
    // 'otherVar = cond ? arr[idx] : fallback' - x0's hardwired-zero convention
    // ('(rs1==0) ? 0 : regs[rs1]'), written generally rather than special-cased to
    // that one idiom. Read-only (a write-side ternary, 'arr[idx] <= cond ? a : b;', is
    // a different, not-yet-needed shape - out of scope, matching this function's own
    // "document the boundary" precedent).
    if (AstVarRef* const otherRefp = VN_CAST(assignp->lhsp(), VarRef)) {
        if (AstCond* const condNodep = VN_CAST(assignp->rhsp(), Cond)) {
            AstNodeExpr* arrSidep = condNodep->thenp();
            AstNodeExpr* fallbackp = condNodep->elsep();
            bool arrInThen = true;
            AstArraySel* selp = VN_CAST(arrSidep, ArraySel);
            if (!selp) {
                arrSidep = condNodep->elsep();
                fallbackp = condNodep->thenp();
                arrInThen = false;
                selp = VN_CAST(arrSidep, ArraySel);
            }
            if (selp && tryMatch(selp, otherRefp, false, -1, -1)) {
                out.condp = condNodep->condp();
                out.fallbackp = fallbackp;
                out.arrInThen = arrInThen;
                return true;
            }
        }
    }
    return false;
}

// The Phase 6 counterpart to V3BtrSimGraph.cpp's findGuardedDynArrayWordWriteRunAt() -
// re-derives the same shape independently from an already-coalesced vertex's own
// origs() (this file doesn't share code with V3BtrSimGraph.cpp's Phase 1 detector,
// matching this codebase's established precedent for small, independently-duplicated
// graph-query helpers - e.g. effectiveSegments()/sliceSegments()). Rather than a
// dedicated codegen path, this feeds the exact same emitDynArrayAccessItem() every other
// dynamic-array access already goes through: every statement's RHS in such a run
// reduces, once V3Expand's own word-split is undone, to reading exactly one shared
// variable (V3Delayed's own shadow value - a plain CCAST/SHIFTR-wrapped read for a
// 64-bit-or-narrower shadow, or an AstWordSel-wrapped read for a genuinely wide one -
// either way, always the *same* single underlying AstVar throughout one run), so
// otherVarp already covers this case exactly like an ordinary bare-variable write -
// no new rendering machinery needed, just a new place to plug into the existing one.
bool matchDynArrayWordWriteRun(const std::vector<AstNode*>& origs, const AstVar* arrVarp,
                                DynArrayAccess& out) {
    if (origs.size() < 2) return false;
    AstNode* firstIdxp = nullptr;
    AstVar* otherVarp = nullptr;
    int firstWord = -1;
    int expectedWord = -1;
    for (AstNode* const origp : origs) {
        AstNodeAssign* const assignp = VN_CAST(origp, NodeAssign);
        AstWordSel* const wselp = assignp ? VN_CAST(assignp->lhsp(), WordSel) : nullptr;
        AstArraySel* const aselp = wselp ? VN_CAST(wselp->fromp(), ArraySel) : nullptr;
        AstVarRef* const arrRefp = aselp ? VN_CAST(aselp->fromp(), VarRef) : nullptr;
        AstNode* const idxp = aselp ? aselp->bitp() : nullptr;
        AstConst* const wordp = wselp ? VN_CAST(wselp->bitp(), Const) : nullptr;
        if (!arrRefp || arrRefp->varp() != arrVarp || !idxp || !wordp) return false;
        if (!firstIdxp) {
            firstIdxp = idxp;
        } else if (!idxp->sameTree(firstIdxp)) {
            return false;
        }
        // The RHS must reference exactly one distinct variable - V3Delayed's own
        // shared shadow value, the same one throughout the whole run (see this
        // function's own comment above).
        AstVar* rhsVarp = nullptr;
        bool multipleVars = false;
        assignp->rhsp()->foreach([&](const AstVarRef* refp) {
            if (!rhsVarp) rhsVarp = refp->varp();
            else if (rhsVarp != refp->varp()) multipleVars = true;
        });
        if (!rhsVarp || multipleVars) return false;
        if (!otherVarp) {
            otherVarp = rhsVarp;
        } else if (otherVarp != rhsVarp) {
            return false;
        }
        const int word = static_cast<int>(wordp->toSInt());
        if (firstWord == -1) firstWord = word;
        if (expectedWord == -1) expectedWord = word;
        else if (word != expectedWord) return false;
        ++expectedWord;
    }
    out.isWrite = true;
    if (AstVarRef* const idxRefp = VN_CAST(firstIdxp, VarRef)) {
        out.idxVarp = idxRefp->varp();
        out.idxConst = -1;
        out.idxExprp = nullptr;
    } else if (AstConst* const idxConstp = VN_CAST(firstIdxp, Const)) {
        out.idxVarp = nullptr;
        out.idxConst = static_cast<int>(idxConstp->toSInt());
        out.idxExprp = nullptr;
    } else {
        out.idxVarp = nullptr;
        out.idxConst = -1;
        out.idxExprp = firstIdxp;
    }
    out.otherVarp = otherVarp;
    out.otherExprp = nullptr;
    out.condp = nullptr;
    out.fallbackp = nullptr;
    out.arrInThen = false;
    // Native 32-bit words -> bits, mirroring matchWholeDynArrayAccess()'s own AstSel-
    // based sliceLsb/sliceWidth convention - emitDynArrayAccessItem() lowers the
    // resulting bit range uniformly regardless of which AST shape produced it. -1/-1
    // (the whole element) when the run happens to span the entire element, matching
    // every other whole-element write's own representation exactly.
    const int lsb = firstWord * 32;
    const int width = static_cast<int>(origs.size()) * 32;
    const AstNodeDType* const elemDtp
        = VN_AS(arrVarp->dtypep()->skipRefp(), UnpackArrayDType)->subDTypep()->skipRefp();
    if (lsb == 0 && (width == static_cast<int>(wordsPerElement(arrVarp)) * 64
                     || static_cast<int>(origs.size()) == elemDtp->widthWords())) {
        out.sliceLsb = -1;
        out.sliceWidth = -1;
    } else {
        out.sliceLsb = lsb;
        out.sliceWidth = width;
    }
    return true;
}

// push_args' 4th template argument. Formerly the parent COUNT; now the parent MASK, because
// the merge unit completes a task by comparing expected against received bits rather than by
// counting arrivals - see btrsim_runtime.h. Delegates to the shared naming in V3BtrSimGraph.h so
// this file and V3BtrSimDEmitTask.cpp cannot disagree.
string parentsMaskText(const BtrSimTaskVertex* vtxp) { return btrsimParentsMaskText(vtxp); }

// Maps every dynamic-array variable to its one barrier vertex, scanning 'graph' once -
// used by TaskBodyBuilder::barrierFor() below to resolve a real vertex's
// dynArrayVarp() to the actual barrier object (for arrayTileMemBase()/tileId()),
// without walking edge topology (see the next comment for why that doesn't work in
// general).
std::unordered_map<const AstVar*, BtrSimTaskVertex*> collectBarriersByVar(BtrSimTaskGraph& graph) {
    std::unordered_map<const AstVar*, BtrSimTaskVertex*> out;
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (dvtxp->isArrayBarrier()) out.emplace(dvtxp->barrierVarp(), dvtxp);
    }
    return out;
}

// Largest (argSlot()+argSlotCount()) over 'vtxp's inbound edges - the number of
// uint64_t registers this task's generated function signature needs (r0..r{N-1}).
// A WAR edge (argSlotCount()==0 always, since V3BtrSimDAllocateArgs's allocateOneEdge()
// returns before setting argSlots() for a zero-bitWidth edge) never contributes.
int computeMaxDirectSlot(const BtrSimTaskVertex* vtxp) {
    int maxSlot = 0;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
        if (dedgep->argSlotCount() > 0) {
            maxSlot = std::max(maxSlot, dedgep->argSlot() + dedgep->argSlotCount());
        }
    }
    return maxSlot;
}

//=============================================================================
// Builds one AstCFunc's body (locals + statements) for either a real (AST-backed) task
// or a synthetic DTT/fan-in/fan-out relay task. One instance is used per emitTask() call.

class TaskBodyBuilder final {
    const std::unordered_map<const BtrSimTaskVertex*, string>& m_funcNames;
    AstCFunc* const m_funcp;
    FileLine* const m_fl;
    std::unordered_map<VarKey, AstVar*, VarKeyHash> m_localOf;
    const std::unordered_map<const AstVar*, BtrSimTaskVertex*> m_barrierOfVar;
    // Dedicated monotonic counter for every fresh local's own 'lvN' name, shared by
    // localFor() below and emitDynArrayAccessItem()'s synthetic index-result local
    // (which has no backing AstVar/VarKey to be cached under at all, unlike every
    // other local this class creates) - deriving a name from m_localOf.size() alone
    // (as localFor() used to) would let the two collide on the same name once a
    // vertex needed both, a real, confirmed-if-not-fixed-here duplicate-C++-variable
    // bug waiting to happen, not just a style concern.
    // Hoists repeated/offset tile-memory relay base pointers per task block (W3-2 / S2b) so
    // GCC emits single-instruction ld/sd imm(base) accesses instead of repeating lui+addi+add+sh3add
    // for every word in [anchor, anchor + 250] (<= 2000B < RV64 signed 12-bit offset limit).
    struct RelayMemHoister final {
        struct GroupKey {
            int memTile;
            bool isCrossCycle;
            bool isWrite;
            int stride;
            bool operator<(const GroupKey& o) const {
                return std::tie(memTile, isCrossCycle, isWrite, stride)
                       < std::tie(o.memTile, o.isCrossCycle, o.isWrite, o.stride);
            }
        };
        struct Window {
            int anchor;
            int maxBase;
            string ptrName;
        };
        int nextId = 0;
        std::map<GroupKey, std::vector<Window>> windows;

        void prepareForEdges(std::ostringstream& out, const std::vector<const BtrSimTaskEdge*>& edges,
                             int fallbackTileId, bool isWrite) {
            std::map<GroupKey, std::vector<int>> basesByGroup;
            std::set<std::tuple<int, int, int, bool>> seenWriteSlots;
            for (const BtrSimTaskEdge* const ep : edges) {
                if (!ep || ep->isWar() || ep->memWordCount() <= 0) continue;
                const int memTile
                    = ep->memTileId() >= 0
                          ? ep->memTileId()
                          : (isWrite ? ep->top()->as<BtrSimTaskVertex>()->tileId() : fallbackTileId);
                const int stride = ep->memWordCount();
                const bool isCross = ep->isCrossCycle();
                if (isWrite
                    && !seenWriteSlots.emplace(memTile, ep->memOffset(), stride, isCross).second) {
                    continue;
                }
                const GroupKey gk{memTile, isCross, isWrite, isCross ? stride : 0};
                std::vector<int>& vec = basesByGroup[gk];
                for (int w = 0; w < stride; ++w) vec.push_back(ep->memOffset() + w);
            }
            for (auto& kv : basesByGroup) {
                const GroupKey& gk = kv.first;
                std::vector<int>& bases = kv.second;
                std::sort(bases.begin(), bases.end());
                size_t i = 0;
                while (i < bases.size()) {
                    const int anchor = bases[i];
                    size_t j = i + 1;
                    while (j < bases.size() && (bases[j] - anchor) <= 250) ++j;
                    const size_t accessCount = j - i;
                    const bool shouldHoist
                        = gk.isCrossCycle ? (accessCount >= 2 || anchor >= 256)
                                          : (accessCount >= 2 && anchor >= 256);
                    if (shouldHoist) {
                        const string ptrName = "__btrsim_mb" + cvtToStr(nextId++);
                        if (gk.isCrossCycle) {
                            const string parity = gk.isWrite ? "btrsim_parity" : "(btrsim_parity ^ 1U)";
                            const string idxExpr
                                = (gk.stride == 1)
                                      ? (cvtToStr(anchor) + " + " + parity)
                                      : (cvtToStr(anchor) + " + " + parity + " * "
                                         + cvtToStr(gk.stride));
                            out << (gk.isWrite ? "[[maybe_unused]] uint64_t* const "
                                               : "[[maybe_unused]] const uint64_t* const ")
                                << ptrName << " = &" << btrsimTileMemRefExpr(gk.memTile, idxExpr)
                                << ";\n";
                        } else {
                            out << (gk.isWrite ? "[[maybe_unused]] uint64_t* const "
                                               : "[[maybe_unused]] const uint64_t* const ")
                                << ptrName << " = &" << btrsimTileMemRef(gk.memTile, anchor) << ";\n";
                        }
                        windows[gk].push_back(Window{anchor, bases[j - 1], ptrName});
                    }
                    i = j;
                }
            }
        }

        string ref(int tileId, const BtrSimTaskEdge* edgep, int wordIdx, bool isWrite) const {
            const int memTile = edgep->memTileId() >= 0 ? edgep->memTileId() : tileId;
            const int stride = edgep->memWordCount();
            const bool isCross = edgep->isCrossCycle();
            const int base = edgep->memOffset() + wordIdx;
            const GroupKey gk{memTile, isCross, isWrite, isCross ? stride : 0};
            const auto it = windows.find(gk);
            if (it != windows.end()) {
                for (const Window& w : it->second) {
                    if (base >= w.anchor && base <= w.maxBase) {
                        return w.ptrName + "[" + cvtToStr(base - w.anchor) + "]";
                    }
                }
            }
            return relayMemRef(tileId, edgep, wordIdx, isWrite);
        }
    };

    RelayMemHoister m_memHoister;
    std::set<std::tuple<int, int, int, bool>> m_emittedMemWrites;
    int m_nextLocalId = 0;

    // Gets or creates the fresh local AstVar standing in for (varp, elem) within this
    // function. 'elemDtypep' is the resolved element dtype (from a real AstArraySel
    // occurrence - see forEachVarRef() below) and is required when elem>=0; ignored
    // (varp's own dtype is used instead, via the dtypeFrom()-cloning AstVar ctor) when
    // elem==-1.
    AstVar* localFor(const AstVar* varp, int elem, AstNodeDType* elemDtypep) {
        const VarKey key{varp, elem};
        const auto it = m_localOf.find(key);
        if (it != m_localOf.end()) return it->second;
        const string name = "lv" + cvtToStr(m_nextLocalId++);
        AstVar* freshp;
        if (elem >= 0) {
            UASSERT_OBJ(elemDtypep, m_funcp, "ButterSim backend: no resolved dtype for array element");
            freshp = new AstVar{m_fl, VVarType::BLOCKTEMP, name, elemDtypep};
        } else {
            freshp = new AstVar{m_fl, VVarType::BLOCKTEMP, name, varp};
        }
        freshp->funcLocal(true);
        m_funcp->addVarsp(freshp);
        m_localOf.emplace(key, freshp);
        return freshp;
    }

    // Looks up an already-created local - used when reconstructing/emitting from graph
    // edges, where the local must already exist (created by declareLocalsFromOrigs()
    // below, which runs first over every original statement this task represents).
    AstVar* existingLocalFor(const AstVar* varp, int wordOffset) {
        const int elem = elemFromWordOffset(varp, wordOffset);
        const auto it = m_localOf.find(VarKey{varp, elem});
        UASSERT_OBJ(it != m_localOf.end(), m_funcp,
                    "ButterSim backend: no local declared for edge variable '"
                        << varp->prettyNameQ() << "' - inconsistent with its own origs()");
        return it->second;
    }

    // One resolved AstVarRef occurrence within a statement: which (varp, elem) it maps
    // to, and - when elem>=0 (a resolved constant-indexed AstArraySel) - the select node
    // itself. 'selp' matters to cloneAndRewire() below: once elem>=0, the fresh local
    // standing in for this occurrence is a scalar (the array *element's* own dtype, not
    // the array's - see localFor()), so a surviving AstArraySel wrapper around it would
    // try to array-index a scalar in the generated C++ (e.g. 'lv2[0U] = (lv0[0U] + lv1[1U]);'
    // where lv0/lv1/lv2 are plain uint64_t locals). Callers that mutate the tree therefore
    // replace the *whole* selp (not just refp) when it's non-null.
    struct VarRefOccurrence {
        AstVarRef* refp;
        int elem;
        AstNodeDType* elemDtypep;  // Required (non-null) when elem>=0; unused otherwise
        AstArraySel* selp;  // The occurrence's own enclosing select, or nullptr
        // Non-null iff this ref is the array-side of an AstArraySel whose index is
        // *not* a compile-time constant (mutually exclusive with selp/elem>=0) - e.g.
        // tests/rv32i/rv32i.v's own 'regs[rs1]' nested inside a larger expression, once
        // 'rs1' (an ordinary RTL wire) has been inlined by V3Subst/V3Const directly
        // into the AstArraySel's own index position. Meaningful only to a caller that
        // knows the array is a dynamic-array-barrier variable (declareLocalsFromOrigs()/
        // cloneAndRewire() below, via m_barrierOfVar) - otherwise still an error, same
        // as before this field existed: an *ordinary* array cannot be dynamically
        // indexed by this backend at all.
        AstArraySel* dynSelp;
        // True iff this ref sits *nested inside* some OTHER AstArraySel's own dynamic
        // index expression (mutually exclusive with dynSelp itself being set - that
        // would be this ref's *own* enclosing select, a different relationship).
        // e.g. tests/rv32i/rv32i.v's own 'imem_rdata', nested inside 'regs[(imem_rdata>>15)
        // &0x1f]' once 'rs1' has been inlined into a bit-extraction expression by
        // V3Subst/V3Const. cloneAndRewire() must skip such an occurrence entirely: by
        // the time its own turn in the loop arrives, it has already been deleted as
        // part of the *owning* dynSelp occurrence's own whole-node replacement
        // (dynIndexedReadLocalFor() below independently rediscovers and rewires it via
        // its own, separate clone of just the index expression) - processing it again
        // here would replaceWith() an already-freed node. Confirmed via a real crash
        // (unlinkFrBack() dereferencing corrupted memory), not guessed: a constant
        // index (AstConst) never has a nested AstVarRef at all, so this was never
        // reachable before a design with a *computed* dynamic index existed.
        // declareLocalsFromOrigs() must NOT skip it, though - it still needs its own
        // ordinary local, declared up front like any other externally-sourced input,
        // so the whole-vertex reconstruction-from-edges step (which runs once, before
        // cloneAndRewire()) can find and populate it in time.
        bool nestedInDynIdx;
    };

    // Collects every resolved AstVarRef occurrence within 'nodep' (either an original
    // statement or one of its clones) into a plain list, using the same constant-indexed-
    // AstArraySel convention as V3BtrSimGraph.cpp's makeLeafVertex(), generalized (selp vs.
    // dynSelp - see VarRefOccurrence's own comment) to also flag a *dynamically*-indexed
    // AstArraySel, found anywhere in the tree, not just at its top level - deliberately
    // barrier-agnostic here (this function has no notion of which variables are dynamic-
    // array barriers at all); it is purely a caller's job to decide what a dynSelp
    // occurrence means for a specific varp. Deliberately a discovery-only pass returning a
    // materialized list, not a callback-driven walk: a caller that needs to *mutate* the
    // tree (cloneAndRewire() below, replacing a whole AstArraySel with a scalar ref) must
    // do so only after this discovery fully completes, never while one of this function's
    // own AstNode::foreach() traversals of the same tree is still live - replacing a
    // just-visited node's own *ancestor* mid-traversal (as a select-wrapper replacement
    // requires) has no established-safe precedent in this codebase, unlike replacing a
    // visited leaf node in place (which this file's own previous implementation did, and
    // which remains how a plain, non-array-element occurrence - selp==dynSelp==nullptr -
    // is still handled below).
    std::vector<VarRefOccurrence> collectVarRefOccurrences(AstNode* nodep) {
        struct Resolved {
            int elem;
            AstNodeDType* elemDtypep;
            AstArraySel* selp;
            AstArraySel* dynSelp;
        };
        std::unordered_map<const AstVarRef*, Resolved> resolvedOfRef;
        // Every AstVarRef nested within some dynamically-indexed AstArraySel's own
        // bitp() - see VarRefOccurrence::nestedInDynIdx's own comment for why these
        // need to be tracked and later skipped by cloneAndRewire() specifically.
        std::unordered_set<const AstVarRef*> nestedInDynIdx;
        nodep->foreach([&](AstArraySel* selp) {
            AstVarRef* const refp = VN_CAST(selp->fromp(), VarRef);
            if (!refp) return;
            if (const AstConst* const constp = VN_CAST(selp->bitp(), Const)) {
                resolvedOfRef[refp] = {static_cast<int>(constp->toSInt()), selp->dtypep(), selp,
                                       nullptr};
            } else {
                resolvedOfRef[refp] = {-1, selp->dtypep(), nullptr, selp};
                selp->bitp()->foreach(
                        [&](AstVarRef* nestedp) { nestedInDynIdx.insert(nestedp); });
            }
        });
        std::vector<VarRefOccurrence> out;
        nodep->foreach([&](AstVarRef* refp) {
            const auto it = resolvedOfRef.find(refp);
            const bool isNested = nestedInDynIdx.count(refp) > 0;
            if (it != resolvedOfRef.end()) {
                out.push_back({refp, it->second.elem, it->second.elemDtypep, it->second.selp,
                               it->second.dynSelp, isNested});
            } else {
                out.push_back({refp, -1, nullptr, nullptr, nullptr, isNested});
            }
        });
        return out;
    }

    // First pass over a real task's origs(): declares (but does not initialize) a fresh
    // local for every distinct (varp, elem) referenced anywhere, regardless of whether
    // it turns out to be externally-sourced or purely internal - see emitReconstruction()
    // below, which initializes only those with a real inbound edge. A dynamically-
    // indexed array access (elem resolves to -1 on a var that IS an array) is not
    // supported by code generation - fail loudly rather than silently emit wrong code
    // for a construct neither of this project's target designs exercises (this mirrors
    // an imprecision already documented, but never fixed, in V3BtrSimGraph.cpp itself).
    void declareLocalsFromOrigs(AstNode* origp) {
        for (const VarRefOccurrence& occ : collectVarRefOccurrences(origp)) {
            AstVar* const varp = occ.refp->varp();
            if (occ.dynSelp) {
                // A dynamically-indexed AstArraySel nested in a larger expression - see
                // VarRefOccurrence::dynSelp's own comment. No ordinary local declared
                // for it here at all: it gets its own, per-occurrence local, created
                // later in cloneAndRewire() (dynIndexedReadLocalFor()) - this pass's
                // only job for it is confirming the array is a known barrier variable
                // (still a hard error otherwise, unchanged from before this capability
                // existed - an ordinary array cannot be dynamically indexed at all).
                UASSERT_OBJ(m_barrierOfVar.count(varp) > 0, occ.refp,
                            "ButterSim backend: dynamically-indexed array access in '"
                                << varp->prettyNameQ()
                                << "' is not supported by code generation");
                continue;
            }
            UASSERT_OBJ(occ.elem >= 0 || !isArrayVar(varp), occ.refp,
                        "ButterSim backend: dynamically-indexed array access in '"
                            << varp->prettyNameQ()
                            << "' is not supported by code generation");
            localFor(varp, occ.elem, occ.elemDtypep);
        }
    }

    // Clones one original statement (or, since the write-guard/read-fallback
    // capabilities added a call site passing a bare *expression* rather than always a
    // whole statement, possibly just an expression) and rewires every AstVarRef within
    // the clone to reference this function's own fresh local instead of the original
    // module-level variable - the AST-surgery step (precedent: V3Task.cpp's
    // AstAssignForce handling, 'refp->replaceWith(new AstVarRef{...});
    // VL_DO_DANGLING(refp->deleteTree(), refp);'). For a resolved array-element
    // occurrence (selp non-null), replaces the *whole* AstArraySel with the fresh
    // scalar ref instead - see VarRefOccurrence's own comment for why leaving the
    // select wrapper in place is a real, confirmed bug, not just over-caution.
    //
    // One case replaceWith() can't handle directly: the occurrence *is* the entire
    // cloned tree (e.g. a bare guard expression with no containing operator at all,
    // like 'if (flag) ...' where flag needs substituting) - replaceWith() requires a
    // parent to relink into, and the top-level clone returned by cloneTree() has none.
    // Confirmed a real, reachable case, not a theoretical one: V3Delayed's own array-
    // NBA lowering scheme (V3BtrSimGraph.cpp's makeGuardedWriteVertex() is the first
    // caller to feed an AstIf's own condp here) produces exactly this shape for a
    // write-enable-gated dynamic-array write - '__VdlySet__arr__v0' alone, not wrapped
    // in any comparison - confirmed via a direct crash (a real, not guessed,
    // 'already unlinked' assertion from replaceWith()'s own unlinkFrBack()) and a
    // --dump-tree cross-check of the exact post-V3Subst AST shape. Handled by
    // substituting the *return value* directly instead of relinking in place.
    AstNode* cloneAndRewire(AstNode* origp) {
        AstNode* clonep = origp->cloneTree(false);
        for (const VarRefOccurrence& occ : collectVarRefOccurrences(clonep)) {
            // See VarRefOccurrence::nestedInDynIdx's own comment - this occurrence's
            // own node has already been deleted, as part of whichever *other*
            // occurrence in this same list owns the dynSelp it's nested inside;
            // acting on it here would replaceWith() an already-freed node.
            if (occ.nestedInDynIdx) continue;
            AstVar* localp;
            if (occ.dynSelp) {
                // See VarRefOccurrence::dynSelp's own comment and
                // dynIndexedReadLocalFor()'s below - a per-occurrence local, not one
                // shared via localFor()'s ordinary (varp,elem) keying, since two
                // occurrences of the same barrier variable within one statement can
                // have entirely different index expressions.
                const auto barrierIt = m_barrierOfVar.find(occ.refp->varp());
                UASSERT_OBJ(barrierIt != m_barrierOfVar.end(), occ.refp,
                            "ButterSim backend: dynamically-indexed array access in '"
                                << occ.refp->varp()->prettyNameQ()
                                << "' is not supported by code generation");
                if (occ.refp->access().isWriteOrRW()) {
                    localp = dynIndexedWriteLocalFor(occ.dynSelp, barrierIt->second);
                } else {
                    localp = dynIndexedReadLocalFor(occ.dynSelp, barrierIt->second);
                }
            } else {
                localp = localFor(occ.refp->varp(), occ.elem, occ.elemDtypep);
            }
            AstVarRef* const newRefp = new AstVarRef{occ.refp->fileline(), localp, occ.refp->access()};
            AstNode* const selWrapperp = occ.selp ? occ.selp : occ.dynSelp;
            AstNode* const targetp = selWrapperp ? selWrapperp : static_cast<AstNode*>(occ.refp);
            if (targetp == clonep) {
                VL_DO_DANGLING(targetp->deleteTree(), targetp);
                clonep = newRefp;
            } else {
                targetp->replaceWith(newRefp);
                VL_DO_DANGLING(targetp->deleteTree(), targetp);
            }
        }
        return clonep;
    }

    // Creates a fresh local for one dynamically-indexed READ occurrence of a dynamic-
    // array-barrier variable, found nested within a larger expression rather than as
    // the whole statement's own RHS/LHS (matchWholeDynArrayAccess()'s narrower shape,
    // handled separately by emitDynArrayAccessItem()). Keyed per-occurrence (called fresh
    // for each dynSelp encountered, never cached in m_localOf), not per-(varp,elem),
    // since two occurrences of the same barrier variable within one statement can have
    // entirely different index expressions and must not share a local. Evaluates the
    // index expression into its own synthetic local first (mirroring
    // emitDynArrayAccessItem()'s idxExprp handling - same reasoning, same
    // mechanism, just triggered from a different call site: a real design,
    // tests/rv32i/rv32i.v's own register file, needing both at once - the whole-statement
    // shape for 'debug_regs[gi*32+:32]=regs[gi]'/'regs[rd]<=wb_data', this one for
    // 'regs[rs1]'/'regs[rs2]' once V3Subst/V3Const inline them into alu_a/alu_b/
    // dmem_wdata's own larger expressions), then emits a runtime-indexed tile-memory
    // read into a second fresh local, which the caller (cloneAndRewire()) splices in
    // place of the whole dynSelp node.
    AstVar* dynIndexedReadLocalFor(AstArraySel* dynSelp, BtrSimTaskVertex* barrierp) {
        AstNode* const idxExprp = dynSelp->bitp();
        declareLocalsFromOrigs(idxExprp);
        AstVar* const idxResultLocalp = new AstVar{
                m_fl, VVarType::BLOCKTEMP, "lv" + cvtToStr(m_nextLocalId++), idxExprp->dtypep()};
        idxResultLocalp->funcLocal(true);
        m_funcp->addVarsp(idxResultLocalp);
        AstNodeExpr* const rewiredIdxp = VN_AS(cloneAndRewire(idxExprp), NodeExpr);
        m_funcp->addStmtsp(new AstAssign{
                m_fl, new AstVarRef{m_fl, idxResultLocalp, VAccess::WRITE}, rewiredIdxp});

        AstVar* const resultLocalp = new AstVar{
                m_fl, VVarType::BLOCKTEMP, "lv" + cvtToStr(m_nextLocalId++), dynSelp->dtypep()};
        resultLocalp->funcLocal(true);
        m_funcp->addVarsp(resultLocalp);

        const int wordsPerElem = wordsPerElement(barrierp->barrierVarp());
        const string idxExpr = "static_cast<int>(" + readLocalWord(idxResultLocalp, 0) + ")";
        const string addrExpr = cvtToStr(barrierp->arrayTileMemBase()) + " + (" + idxExpr + ") * "
                                 + cvtToStr(wordsPerElem);
        std::ostringstream mid;
        for (int w = 0; w < wordsPerElem; ++w) {
            const string ref = btrsimTileMemRefExpr(barrierp->tileId(), addrExpr + " + " + cvtToStr(w));
            writeLocalWord(mid, resultLocalp, w, ref);
        }
        m_funcp->addStmtsp(new AstCStmt{m_fl, mid.str()});
        return resultLocalp;
    }

    struct PendingDynArrayWrite {
        AstNode* origIdxExprp;
        AstVar* idxResultLocalp;
        AstVar* resultLocalp;
        BtrSimTaskVertex* barrierp;
    };
    std::vector<PendingDynArrayWrite> m_pendingDynArrayWrites;

    AstVar* dynIndexedWriteLocalFor(AstArraySel* dynSelp, BtrSimTaskVertex* barrierp) {
        AstNode* const idxExprp = dynSelp->bitp();
        for (const PendingDynArrayWrite& pw : m_pendingDynArrayWrites) {
            if (pw.barrierp == barrierp && pw.origIdxExprp->sameTree(idxExprp)) {
                return pw.resultLocalp;
            }
        }
        declareLocalsFromOrigs(idxExprp);
        AstVar* const idxResultLocalp = new AstVar{
                m_fl, VVarType::BLOCKTEMP, "lv" + cvtToStr(m_nextLocalId++), idxExprp->dtypep()};
        idxResultLocalp->funcLocal(true);
        m_funcp->addVarsp(idxResultLocalp);
        AstNodeExpr* const rewiredIdxp = VN_AS(cloneAndRewire(idxExprp), NodeExpr);
        m_funcp->addStmtsp(new AstAssign{
                m_fl, new AstVarRef{m_fl, idxResultLocalp, VAccess::WRITE}, rewiredIdxp});

        AstVar* const resultLocalp = new AstVar{
                m_fl, VVarType::BLOCKTEMP, "lv" + cvtToStr(m_nextLocalId++), dynSelp->dtypep()};
        resultLocalp->funcLocal(true);
        m_funcp->addVarsp(resultLocalp);

        const int wordsPerElem = wordsPerElement(barrierp->barrierVarp());
        const string idxExpr = "static_cast<int>(" + readLocalWord(idxResultLocalp, 0) + ")";
        const string addrExpr = cvtToStr(barrierp->arrayTileMemBase()) + " + (" + idxExpr + ") * "
                                 + cvtToStr(wordsPerElem);
        std::ostringstream mid;
        for (int w = 0; w < wordsPerElem; ++w) {
            const string ref = btrsimTileMemRefExpr(barrierp->tileId(), addrExpr + " + " + cvtToStr(w));
            writeLocalWord(mid, resultLocalp, w, ref);
        }
        m_funcp->addStmtsp(new AstCStmt{m_fl, mid.str()});
        m_pendingDynArrayWrites.push_back(
            {idxExprp->cloneTree(false), idxResultLocalp, resultLocalp, barrierp});
        return resultLocalp;
    }

    // Returns a C++ expression (text) evaluating to the uint64_t value of ButterSim-word
    // 'wordIdx' (0-based) of local variable 'localp'. For a wide (>64-bit) local,
    // Verilator's own native word size is 32 bits (VlWide<N>/EData, N=ceil(width/32)) -
    // see include/verilated_types.h - while every ButterSim word is 64 bits, so ButterSim-word i
    // is the concatenation of native words 2i (low) and 2i+1 (high). This assumes the
    // local's bit width is a multiple of 64 once wider than 64 bits - true for both of
    // this project's target designs (128- and 1024-bit values only); a narrower-than-64,
    // non-multiple-of-64 wide value would need finer-grained conversion not implemented
    // here (an explicitly deferred limitation, not a silent gap).
    string readLocalWord(const AstVar* localp, int wordIdx) {
        const uint32_t width = localp->dtypep() ? localp->dtypep()->width() : 64;
        if (width > 64) {
            const int nWords = localp->dtypep() ? localp->dtypep()->widthWords() : 2;
            std::ostringstream out;
            if (2 * wordIdx + 1 < nWords) {
                out << "reinterpret_cast<const btrsim_alias_u64_t*>(&"
                    << localp->name() << ".m_storage[0])[" << wordIdx << "]";
            } else {
                out << "static_cast<uint64_t>(" << localp->name() << ".at(" << (2 * wordIdx)
                    << "))";
            }
            return out.str();
        }
        UASSERT_OBJ(wordIdx == 0, localp, "ButterSim backend: word index out of range for narrow local");
        return "static_cast<uint64_t>(" + localp->name() + ")";
    }

    // Appends (to 'out') statement(s) writing the uint64_t expression 'srcExpr' into
    // ButterSim-word 'wordIdx' of local variable 'localp' - the mirror image of
    // readLocalWord() above.
    void writeLocalWord(std::ostringstream& out, const AstVar* localp, int wordIdx,
                        const string& srcExpr) {
        const uint32_t width = localp->dtypep() ? localp->dtypep()->width() : 64;
        if (width > 64) {
            const int nWords = localp->dtypep() ? localp->dtypep()->widthWords() : 2;
            if (2 * wordIdx + 1 < nWords) {
                out << "reinterpret_cast<btrsim_alias_u64_t*>(&"
                    << localp->name() << ".m_storage[0])[" << wordIdx << "] = (" << srcExpr
                    << ");\n";
            } else {
                out << localp->name() << ".at(" << (2 * wordIdx) << ") = static_cast<uint32_t>("
                    << srcExpr << ");\n";
            }
        } else {
            UASSERT_OBJ(wordIdx == 0, localp, "ButterSim backend: word index out of range for narrow local");
            out << localp->name() << " = (" << srcExpr << ");\n";
        }
    }

    // Reconstructs whatever portion of a real task's fresh locals come from one inbound
    // edge (a plain producer edge, a DTT sync edge, or a fan-tree aggregate relay -
    // effectiveSegments() gives a uniform view regardless): each word of the edge's
    // payload comes from either a direct register (r0..) or this task's own tile
    // memory, per the edge's own argSlot()/memOffset() split.
    void emitReconstructFromEdge(std::ostringstream& out, const BtrSimTaskEdge* edgep, int myTileId) {
        for (const PayloadPlace& pl : payloadPlaces(edgep)) {
            AstVar* const localp = existingLocalFor(pl.varp, pl.varWord);
            const int localWordIdx
                = isArrayVar(pl.varp) ? (pl.varWord % wordsPerElement(pl.varp)) : pl.varWord;
            const string wordExpr = inboundWordRef(edgep, pl.payloadWord, myTileId);
            writeLocalWord(out, localp, localWordIdx, extractField(wordExpr, pl));
            m_inputLocals.insert(localp);  // for emitValueTrace()'s in:/out: split
        }
    }

    // The expression for one of an inbound edge's payload words: a direct argument register
    // for the first argSlotCount() of them, this task's own tile memory for the rest.
    string inboundWordRef(const BtrSimTaskEdge* edgep, int payloadWord, int myTileId) {
        if (payloadWord < edgep->argSlotCount()) {
            return "r" + cvtToStr(edgep->argSlot() + payloadWord);
        }
        return m_memHoister.ref(myTileId, edgep, payloadWord - edgep->argSlotCount(),
                                /*isWrite:*/ false);
    }

    // Emits whatever portion of a real task's fresh locals must be sent onward via one
    // outgoing edge (direct-arg words, tile-memory writes, or both - e.g. a same-tile
    // spill), followed by exactly one push_args<...> call. Uniform regardless of
    // whether the edge carries real data, is a pure sync/RAW edge (argSlotCount()==0,
    // effectiveSegments() empty), or is a WAR edge (effectiveSegments() empty too) -
    // all three end up as a push_args call with however many direct words apply (zero
    // for the latter two: empty NONE-mask push_args with no argument expressions).
    void emitOutgoingEdge(std::ostringstream& out, const BtrSimTaskEdge* edgep) {
        const auto* const targetp = edgep->top()->as<BtrSimTaskVertex>();
        // Grouped by payload word, because a packed word is assembled from several fields and
        // has to be emitted once, not once per field. std::map keeps word order deterministic.
        std::map<int, std::vector<std::pair<PayloadPlace, string>>> fieldsOfWord;
        for (const PayloadPlace& pl : payloadPlaces(edgep)) {
            AstVar* const localp = existingLocalFor(pl.varp, pl.varWord);
            const int localWordIdx
                = isArrayVar(pl.varp) ? (pl.varWord % wordsPerElement(pl.varp)) : pl.varWord;
            fieldsOfWord[pl.payloadWord].emplace_back(pl, readLocalWord(localp, localWordIdx));
        }
        emitPayloadWords(out, edgep, targetp, fieldsOfWord);
    }

    // Emits an edge's payload - direct-argument expressions collected for the push_args call,
    // tile-memory words written inline - then the push itself. Shared by a real task's own
    // outgoing edges and by a relay task's, which differ only in where the field VALUES come
    // from (this task's locals versus its buffered inbound words).
    void emitPayloadWords(std::ostringstream& out, const BtrSimTaskEdge* edgep,
                          const BtrSimTaskVertex* targetp,
                          const std::map<int, std::vector<std::pair<PayloadPlace, string>>>&
                              fieldsOfWord) {
        const int memTile = edgep->memTileId() >= 0 ? edgep->memTileId() : targetp->tileId();
        const bool skipMemWrite
            = (edgep->memWordCount() > 0)
              && !m_emittedMemWrites
                      .emplace(memTile, edgep->memOffset(), edgep->memWordCount(),
                               edgep->isCrossCycle())
                      .second;
        std::vector<string> directArgs;
        for (const auto& wordFields : fieldsOfWord) {
            const int payloadWord = wordFields.first;
            const string value = combineWord(wordFields.second);
            if (payloadWord < edgep->argSlotCount()) {
                directArgs.push_back(value);
            } else if (!skipMemWrite) {
                out << m_memHoister.ref(targetp->tileId(), edgep,
                                        payloadWord - edgep->argSlotCount(), /*isWrite:*/ true)
                    << " = " << value << ";\n";
            }
        }
        emitPushArgsCall(targetp, edgep, edgep->tsOffset(), directArgs);
    }

    // One not-yet-rendered push_args call. Collected per body and flushed by
    // flushPushArgsCalls() below, so several edges from ONE producer to ONE consumer at
    // ONE timestamp render as a single merged descriptor instead of N.
    struct PendingPush {
        const BtrSimTaskVertex* targetp;
        const BtrSimTaskEdge* edgep;
        int tsOffset;
        std::vector<string> directArgs;
    };
    std::vector<PendingPush> m_pendingPushes;

    // 'edgep' is the edge whose delivery this call represents: it decides which parent bit(s)
    // the descriptor carries, while 'targetp' decides the complete mask being waited for.
    // Deferred (not rendered here) so same-target/same-timestamp deliveries merge - see
    // flushPushArgsCalls(). Deferring pushes behind the tile-memory writes emitted
    // alongside them is safe by construction: it can only move a push LATER relative to
    // this body's memory writes, and the write-before-push ordering is the one that
    // matters (a push is what licenses the consumer to read).
    void emitPushArgsCall(const BtrSimTaskVertex* targetp,
                          const BtrSimTaskEdge* edgep, int tsOffset,
                          const std::vector<string>& directArgs) {
        const auto nameIt = m_funcNames.find(targetp);
        UASSERT_OBJ(nameIt != m_funcNames.end(), m_funcp,
                    "ButterSim backend: push_args target '" << targetp->name()
                        << "' has no assigned function name (source task: '" << m_funcp->name()
                        << "')");
        m_pendingPushes.push_back(PendingPush{targetp, edgep, tsOffset, directArgs});
    }

    // Renders every collected push, merging groups that share {target task, timestamp}
    // into one descriptor: the merge unit ORs each descriptor's delivered bits either
    // way (btrsim_runtime.h), so one send with the union mask is behaviorally identical
    // to N sends and costs N-1 fewer descriptors. Grouping is by (targetp, tsOffset) -
    // same target implies same tile and same complete parent mask, so those never
    // disagree within a group.
    //
    // Merged argument values are ordered by BIT INDEX over the mask's low five bits,
    // matching push_args' own unpack loop exactly (it walks bits 0..4 in ascending
    // order, consuming one variadic value per set bit). That loop is also why an
    // aliased sync bit needs a "0" placeholder once it is merged with real payload:
    // SYNC_WAR3..7/SYNC_RAW3..7 alias bits 4..0 (btrsimSyncBitOrder()), and while a
    // payload-FREE descriptor skips the unpack loop entirely (sizeof...(Args)==0), a
    // merged descriptor with any real value would otherwise let the loop consume a
    // value that was never passed for the sync bit's position. The placeholder lands in
    // an argument register the consumer never reads (assignParentBits() guarantees a
    // sync parent's bit never collides with a real argument slot of the same task).
    void flushPushArgsCalls(std::ostringstream& out) {
        struct ConsolidatedPush {
            const BtrSimTaskVertex* targetp;
            int tsOffset;
            int tileId;
            string name;
            string bits;
            std::map<int, string> valOfLowBit;
            size_t origIdx;
        };
        std::vector<ConsolidatedPush> groups;
        std::vector<bool> done(m_pendingPushes.size(), false);
        for (size_t i = 0; i < m_pendingPushes.size(); ++i) {
            if (done[i]) continue;
            const PendingPush& head = m_pendingPushes[i];
            std::vector<const PendingPush*> group{&head};
            for (size_t j = i + 1; j < m_pendingPushes.size(); ++j) {
                if (done[j]) continue;
                const PendingPush& cand = m_pendingPushes[j];
                if (cand.targetp == head.targetp && cand.tsOffset == head.tsOffset) {
                    group.push_back(&cand);
                    done[j] = true;
                }
            }
            const string name = m_funcNames.at(head.targetp);
            string bits;
            std::map<int, string> valOfLowBit;  // ascending bit order == unpack order
            for (const PendingPush* const pp : group) {
                if (!bits.empty()) bits += "|";
                bits += btrsimParentBitsText(pp->edgep);
                if (pp->edgep->argSlotCount() > 0) {
                    for (size_t a = 0; a < pp->directArgs.size(); ++a) {
                        valOfLowBit[pp->edgep->argSlot() + static_cast<int>(a)]
                            = pp->directArgs[a];
                    }
                } else if (pp->edgep->parentBit() >= 0 && pp->edgep->parentBit() < 5
                           && group.size() > 1) {
                    valOfLowBit[pp->edgep->parentBit()] = "0";  // aliased sync bit, see above
                }
            }
            groups.push_back(ConsolidatedPush{head.targetp, head.tsOffset, head.targetp->tileId(),
                                              name, std::move(bits), std::move(valOfLowBit), i});
        }
        std::sort(groups.begin(), groups.end(),
                  [](const ConsolidatedPush& a, const ConsolidatedPush& b) {
                      if (a.tsOffset != b.tsOffset) return a.tsOffset < b.tsOffset;
                      if (a.valOfLowBit != b.valOfLowBit) return a.valOfLowBit < b.valOfLowBit;
                      if (a.tileId != b.tileId) return a.tileId < b.tileId;
                      return a.origIdx < b.origIdx;
                  });
        bool hasLastTs = false;
        int lastTsOffset = 0;
        bool hasLastPay = false;
        std::map<int, string> lastPayMap;
        for (const ConsolidatedPush& g : groups) {
            const bool emitTset = !hasLastTs || (g.tsOffset != lastTsOffset);
            hasLastTs = true;
            lastTsOffset = g.tsOffset;
            bool reusePay = false;
            if (!g.valOfLowBit.empty()) {
                if (hasLastPay && g.valOfLowBit == lastPayMap) {
                    reusePay = true;
                } else {
                    hasLastPay = true;
                    lastPayMap = g.valOfLowBit;
                }
            }
            out << "push_args_ex<&" << g.name << ", " << g.bits << ", "
                << btrsimTileConstName(g.tileId) << ", "
                << parentsMaskText(g.targetp) << ", " << g.tsOffset << ", "
                << (emitTset ? "true" : "false") << ", "
                << (reusePay ? "true" : "false") << ">(ts";
            for (const auto& bitVal : g.valOfLowBit) out << ", " << bitVal.second;
            out << ");\n";
        }
        m_pendingPushes.clear();
    }



    void emitDynArrayAccessItem(
        BtrSimTaskVertex* vtxp, BtrSimTaskVertex* barrierp, const DynArrayAccess& access,
        AstNode* guardp,
        const std::vector<const BtrSimTaskEdge*>* deferredInEdgesp = nullptr) {
        AstVar* const idxLocalp = access.idxVarp ? localFor(access.idxVarp, -1, nullptr) : nullptr;
        AstVar* const otherLocalp = access.otherVarp ? localFor(access.otherVarp, -1, nullptr) : nullptr;
        AstVar* idxExprResultLocalp = nullptr;
        if (access.idxExprp) {
            idxExprResultLocalp = new AstVar{m_fl, VVarType::BLOCKTEMP,
                                              "lv" + cvtToStr(m_nextLocalId++),
                                              access.idxExprp->dtypep()};
            idxExprResultLocalp->funcLocal(true);
            m_funcp->addVarsp(idxExprResultLocalp);
            AstNodeExpr* const rewiredIdxp = VN_AS(cloneAndRewire(access.idxExprp), NodeExpr);
            m_funcp->addStmtsp(new AstAssign{
                    m_fl, new AstVarRef{m_fl, idxExprResultLocalp, VAccess::WRITE}, rewiredIdxp});
        }
        AstVar* otherExprResultLocalp = nullptr;
        if (access.otherExprp) {
            otherExprResultLocalp = new AstVar{m_fl, VVarType::BLOCKTEMP,
                                                "lv" + cvtToStr(m_nextLocalId++),
                                                access.otherExprp->dtypep()};
            otherExprResultLocalp->funcLocal(true);
            m_funcp->addVarsp(otherExprResultLocalp);
            AstNodeExpr* const rewiredOtherp = VN_AS(cloneAndRewire(access.otherExprp), NodeExpr);
            m_funcp->addStmtsp(new AstAssign{
                    m_fl, new AstVarRef{m_fl, otherExprResultLocalp, VAccess::WRITE}, rewiredOtherp});
        }
        AstVar* const otherValueLocalp = otherLocalp ? otherLocalp : otherExprResultLocalp;
        const int wordsPerElem = wordsPerElement(barrierp->barrierVarp());
        const string idxExpr = idxLocalp ? ("static_cast<int>(" + readLocalWord(idxLocalp, 0) + ")")
                                : idxExprResultLocalp
                                    ? ("static_cast<int>(" + readLocalWord(idxExprResultLocalp, 0) + ")")
                                    : cvtToStr(access.idxConst);
        const string addrExpr
            = cvtToStr(barrierp->arrayTileMemBase()) + " + (" + idxExpr + ") * " + cvtToStr(wordsPerElem);
        int sliceWordStart = 0;
        int sliceWordCount = wordsPerElem;
        if (access.sliceLsb >= 0) {
            UASSERT_OBJ(access.sliceLsb % 64 == 0 && access.sliceWidth % 64 == 0, vtxp,
                        "ButterSim backend: a non-word-aligned bit-slice of a dynamically-"
                        "indexed array element is not supported by code generation");
            sliceWordStart = access.sliceLsb / 64;
            sliceWordCount = access.sliceWidth / 64;
        }
        std::ostringstream mid;
        if (deferredInEdgesp && !deferredInEdgesp->empty()) {
            // W4-4c: Reconstruct guarded VlWide write data only when guard holds, avoiding
            // unconditional tile_mem loads and stack VlWide copies on disabled write cycles.
            m_memHoister.prepareForEdges(mid, *deferredInEdgesp, vtxp->tileId(), /*isWrite:*/ false);
            for (const BtrSimTaskEdge* const ep : *deferredInEdgesp) {
                emitReconstructFromEdge(mid, ep, vtxp->tileId());
            }
        }
        for (int w = 0; w < sliceWordCount; ++w) {
            const string ref = btrsimTileMemRefExpr(
                    barrierp->tileId(), addrExpr + " + " + cvtToStr(sliceWordStart + w));
            if (access.isWrite) {
                mid << ref << " = " << readLocalWord(otherValueLocalp, w) << ";\n";
            } else {
                writeLocalWord(mid, otherValueLocalp, w, ref);
            }
        }
        AstNodeStmt* const tileMemStmtp
            = mid.str().empty() ? nullptr : new AstCStmt{m_fl, mid.str()};
        if (access.isWrite && guardp) {
            AstNodeExpr* const condp = VN_AS(cloneAndRewire(guardp), NodeExpr);
            m_funcp->addStmtsp(new AstIf{m_fl, condp, tileMemStmtp, nullptr});
        } else if (!access.isWrite && access.condp) {
            AstNodeExpr* const condp = VN_AS(cloneAndRewire(access.condp), NodeExpr);
            AstNodeExpr* const fallbackp = VN_AS(cloneAndRewire(access.fallbackp), NodeExpr);
            AstNodeExpr* const otherRefp = new AstVarRef{m_fl, otherLocalp, VAccess::WRITE};
            AstNodeStmt* const fallbackAssignp = new AstAssign{m_fl, otherRefp, fallbackp};
            if (access.arrInThen) {
                m_funcp->addStmtsp(new AstIf{m_fl, condp, tileMemStmtp, fallbackAssignp});
            } else {
                m_funcp->addStmtsp(new AstIf{m_fl, condp, fallbackAssignp, tileMemStmtp});
            }
        } else if (tileMemStmtp) {
            m_funcp->addStmtsp(tileMemStmtp);
        }
    }



    // The read-side counterpart to emitConstIndexArrayWrites() below - initializes the
    // fresh local for every compile-time-constant-indexed READ occurrence of
    // barrierp's own dynamic-array variable found in 'origp', sourcing it from that
    // array's real tile-memory storage. Needed for the same underlying reason as the
    // write-side fix, just the opposite direction: declareLocalsFromOrigs()/
    // cloneAndRewire() already correctly treat a constant-indexed read (elem>=0
    // bypasses their own UASSERT_OBJ, which only guards a genuinely *dynamic*-index
    // occurrence) as an ordinary per-element local - but nothing ever reconstructs it,
    // since a dynamic array's own barrier edge is a pure ordering signal carrying no
    // payload (see V3BtrSimGraph.cpp's m_dynamicArrayVars handling), so it's left
    // uninitialized. Confirmed a real, silent bug this way, not guessed:
    // tests/gatedreg/gatedreg.v's own 'tap[gi*32+:32] = mem[gi]' taps (coalesced in pairs by
    // the pre-existing, unrelated-to-this-feature findWordWriteRun()/
    // makeCoalescedWriteVertex() - already correct at the *graph* level, since
    // resolveStmtDependencies() wires the barrier ordering edge the same way regardless
    // of which "make*Vertex" function calls it) computed into a per-element local for
    // 'mem' that nothing ever populated - direct inspection of the generated code
    // confirmed a plain, never-assigned local feeding the tap write. Called *before*
    // cloneAndRewire() for the same origp (the mirror image of
    // emitConstIndexArrayWrites(), called *after*), so the cloned statement's own read
    // sees the real value rather than whatever garbage the local's storage happens to
    // hold.
    void emitConstIndexArrayReads(AstNode* origp,
                                  std::unordered_set<VarKey, VarKeyHash>& loadedElems) {
        std::ostringstream out;
        for (const VarRefOccurrence& occ : collectVarRefOccurrences(origp)) {
            if (occ.elem < 0) continue;
            const AstVar* const varp = occ.refp->varp();
            const auto barrierIt = m_barrierOfVar.find(varp);
            if (barrierIt == m_barrierOfVar.end()) continue;
            BtrSimTaskVertex* const barrierp = barrierIt->second;
            const int wordsPerElem = wordsPerElement(varp);
            if (!occ.refp->access().isReadOrRW() && wordsPerElem <= 1) continue;
            if (!loadedElems.insert(VarKey{varp, occ.elem}).second) continue;
            AstVar* const localp = localFor(varp, occ.elem, occ.elemDtypep);
            const int base = barrierp->arrayTileMemBase() + occ.elem * wordsPerElem;
            for (int w = 0; w < wordsPerElem; ++w) {
                writeLocalWord(out, localp, w, btrsimTileMemRef(barrierp->tileId(), base + w));
            }
            if (occ.refp->access().isReadOrRW()) m_inputLocals.insert(localp);
        }
        if (!out.str().empty()) m_funcp->addStmtsp(new AstCStmt{m_fl, out.str()});
    }

    // Persists every compile-time-constant-indexed WRITE occurrence of 'barrierp's own
    // dynamic-array variable found in 'origp' into that array's real tile-memory
    // storage - the general-case counterpart to emitDynArrayAccessItem()'s whole-
    // statement shape. declareLocalsFromOrigs()/cloneAndRewire() already
    // correctly compute an arbitrary constant-indexed write's value (elem>=0 bypasses
    // that path's own UASSERT_OBJ, which only guards a *dynamic*-index occurrence) into
    // a per-element scalar local - but a "dynamic array" variable's real storage is its
    // barrier's tile-memory region, not any per-element local, so without this, that
    // local's value is silently computed and then discarded, never actually persisted.
    // Confirmed a real, silent bug this way, not guessed: tests/regfile/regfile.v's own 128
    // 'arr[gi] = base + gi' writes (a computed, non-bare-variable RHS - the exact shape
    // matchWholeDynArrayAccess() documents as out of its own narrow scope) produced
    // zero tile-memory writes at all, direct inspection of the generated code confirmed
    // ('grep _mem\[' matched only the two dynamic *reads*, never a write). Skips any
    // occurrence of a *different* dynamic-array variable than barrierp's own - a single
    // vertex touching two different dynamic arrays is out of scope, matching
    // matchWholeDynArrayAccess()'s own documented scope limit exactly.
    void emitConstIndexArrayWritesForRange(const std::vector<AstNode*>& stmts, AstNode* guardNodep) {
        std::ostringstream out;
        std::unordered_set<VarKey, VarKeyHash> writtenElems;
        for (AstNode* const origp : stmts) {
            for (const VarRefOccurrence& occ : collectVarRefOccurrences(origp)) {
                if (occ.elem < 0 || !occ.refp->access().isWriteOrRW()) continue;
                const AstVar* const varp = occ.refp->varp();
                const auto barrierIt = m_barrierOfVar.find(varp);
                if (barrierIt == m_barrierOfVar.end()) continue;
                BtrSimTaskVertex* const barrierp = barrierIt->second;
                if (!writtenElems.insert(VarKey{varp, occ.elem}).second) continue;
                AstVar* const localp = localFor(varp, occ.elem, occ.elemDtypep);
                const int wordsPerElem = wordsPerElement(varp);
                const int base = barrierp->arrayTileMemBase() + occ.elem * wordsPerElem;
                for (int w = 0; w < wordsPerElem; ++w) {
                    out << btrsimTileMemRef(barrierp->tileId(), base + w) << " = "
                        << readLocalWord(localp, w) << ";\n";
                }
            }
        }
        if (!out.str().empty()) {
            AstNodeStmt* writeStmtp = new AstCStmt{m_fl, out.str()};
            if (guardNodep) {
                AstNodeExpr* const guardp = VN_AS(cloneAndRewire(guardNodep), NodeExpr);
                writeStmtp = new AstIf{m_fl, guardp, writeStmtp, nullptr};
            }
            m_funcp->addStmtsp(writeStmtp);
        }
    }

    void emitDynIndexArrayWritesForGuard(AstNode* guardNodep) {
        if (m_pendingDynArrayWrites.empty()) return;
        std::ostringstream out;
        for (PendingDynArrayWrite& pw : m_pendingDynArrayWrites) {
            if (pw.origIdxExprp) VL_DO_DANGLING(pw.origIdxExprp->deleteTree(), pw.origIdxExprp);
            const int wordsPerElem = wordsPerElement(pw.barrierp->barrierVarp());
            const string idxExpr = "static_cast<int>(" + readLocalWord(pw.idxResultLocalp, 0) + ")";
            const string addrExpr = cvtToStr(pw.barrierp->arrayTileMemBase()) + " + (" + idxExpr
                                    + ") * " + cvtToStr(wordsPerElem);
            for (int w = 0; w < wordsPerElem; ++w) {
                const string ref
                    = btrsimTileMemRefExpr(pw.barrierp->tileId(), addrExpr + " + " + cvtToStr(w));
                out << ref << " = " << readLocalWord(pw.resultLocalp, w) << ";\n";
            }
        }
        m_pendingDynArrayWrites.clear();
        if (!out.str().empty()) {
            AstNodeStmt* writeStmtp = new AstCStmt{m_fl, out.str()};
            if (guardNodep) {
                AstNodeExpr* const guardp = VN_AS(cloneAndRewire(guardNodep), NodeExpr);
                writeStmtp = new AstIf{m_fl, guardp, writeStmtp, nullptr};
            }
            m_funcp->addStmtsp(writeStmtp);
        }
    }

public:
    // Appends a per-firing value trace for this task - see btrsim_runtime.h's own
    // trace_line() comment for why it exists and how it differs from RT_DEBUG.
    //
    // Emitted as an ordinary AstCStmt, exactly like every other piece of raw C this file
    // produces (the outgoing-edge push_args calls, the tile-memory reads/writes), and
    // appended LAST so every local already holds its final value.
    //
    // Wrapped in '#if defined(BTRSIM_SIM) && defined(BTRSIM_TRACE_VALUES)': BTRSIM_SIM because the
    // trace needs <sstream>/<iostream>, which only the simulation build has (the hardware
    // path includes btrsim_hw.h instead), and BTRSIM_TRACE_VALUES so an ordinary simulation build
    // carries no trace at all - not even a runtime branch. This is deliberately a
    // compile-time switch rather than a runtime flag: a task body is the hottest code in the
    // generated program, and this project's tracing convention (see its permanent-debug-trace
    // rule) is a switch that can be left in the source rather than added and removed.
    //
    // Only locals no wider than 64 bits are printed. A wider one is a VlWide, which has no
    // single integral value to stream, and every wide value in a ButterSim task is a register
    // commit whose words are individually visible in the tile-memory/edge traces anyway.
    // Copies every input local into a 'btrsimTraceIn_<local>' the trace line reads later.
    // Necessary because a task that both READS and WRITES a variable reuses ONE local for both
    // (lv9 = r2; ... lv9 = <mux>;), and the trace line is emitted at the END of the body - so
    // without a snapshot an input would report the value the task computed, one cycle ahead of
    // what it actually received. That mislabelling is not cosmetic: it made mem_valid's own
    // writer look like it was reading a cycle early, which reads exactly like the fan-out relay
    // bug that had just been fixed. Emitted right after the reconstruction block, and only
    // under the trace macro, so an ordinary build has none of it.
    void emitInputSnapshot() {
        if (m_inputLocals.empty()) return;
        std::map<string, const AstVar*> ordered;  // by local name, for reproducible output
        for (const AstVar* const localp : m_inputLocals) {
            if (!localp->dtypep()) continue;
            if (VN_IS(localp->dtypep()->skipRefp(), UnpackArrayDType)) continue;
            if (localp->dtypep()->width() > 64) continue;
            ordered.emplace(localp->name(), localp);
        }
        if (ordered.empty()) return;
        std::ostringstream out;
        out << "\n#if defined(BTRSIM_SIM) && defined(BTRSIM_TRACE_VALUES)\n";
        for (const auto& pair : ordered) {
            out << "const uint64_t btrsimTraceIn_" << pair.first << " = static_cast<uint64_t>("
                << pair.first << ");\n";
        }
        out << "#endif\n";
        m_funcp->addStmtsp(new AstCStmt{m_fl, out.str()});
    }

    void emitValueTrace(const BtrSimTaskVertex* vtxp) {
        const auto nameIt = m_funcNames.find(vtxp);
        if (nameIt == m_funcNames.end()) return;  // EXTERN - no function to trace
        // Ordered by local name, because m_localOf is an unordered_map and its iteration
        // order is hash order - this project has already been bitten once by letting that
        // reach generated output (see the SINK-numbering non-determinism fix).
        struct TracedLocal {
            const AstVar* origp;  // the RTL variable this local stands for
            int elem;  // array element, or -1
            const AstVar* localp;  // the generated local itself, for m_inputLocals lookup
        };
        std::map<string, TracedLocal> byLocal;  // "lvN" -> what it is
        for (const auto& pair : m_localOf) {
            const AstVar* const localp = pair.second;
            if (!localp->dtypep()) continue;
            if (VN_IS(localp->dtypep()->skipRefp(), UnpackArrayDType)) continue;
            if (localp->dtypep()->width() > 64) continue;
            byLocal.emplace(localp->name(), TracedLocal{pair.first.varp, pair.first.elem, localp});
        }
        std::ostringstream out;
        out << "\n#if defined(BTRSIM_SIM) && defined(BTRSIM_TRACE_VALUES)\n";
        out << "{\n    std::ostringstream btrsimTraceOs;\n";
        out << "    btrsimTraceOs << \"[VTRACE] " << nameIt->second << " ts=\" << ts";
        // Split into what this task RECEIVED and what it COMPUTED, because the two mean
        // different things in time and mixing them makes the trace unusable for comparison
        // against a reference simulation. An input local is this variable's value DURING this
        // task's own cycle. A computed local, for a register commit, is the value the variable
        // will have NEXT cycle - so a reader and its writer legitimately report different
        // values for the same name in the same cycle, and reading that as a disagreement
        // manufactures dozens of phantom bugs (it did: 116 of them on picorv32, every one an
        // artifact). tests/diff_internals.py compares the 'in:' section only.
        const auto emitGroup = [&](bool wantInputs) {
            for (const auto& pair : byLocal) {
                const TracedLocal& tl = pair.second;
                const bool isInput = m_inputLocals.count(tl.localp) != 0;
                if (isInput != wantInputs) continue;
                out << "\n        << \" " << tl.origp->prettyName();
                if (tl.elem >= 0) out << "[" << tl.elem << "]";
                // Inputs come from the entry snapshot, not the live local - see
                // emitInputSnapshot() for why reading the local here would be wrong.
                out << "=\" << " << (isInput ? "btrsimTraceIn_" : "static_cast<uint64_t>(")
                    << pair.first << (isInput ? "" : ")");
            }
        };
        out << " << \" in:\"";
        emitGroup(/*wantInputs:*/ true);
        out << "\n        << \" out:\"";
        emitGroup(/*wantInputs:*/ false);
        out << " << \"\\n\";\n";
        out << "    btrsim::trace_line(btrsimTraceOs.str());\n}\n";
        out << "#endif\n";
        m_funcp->addStmtsp(new AstCStmt{m_fl, out.str()});
    }

    TaskBodyBuilder(BtrSimTaskGraph& graph,
                    const std::unordered_map<const BtrSimTaskVertex*, string>& funcNames,
                    AstCFunc* funcp, FileLine* fl)
        : m_funcNames{funcNames}
        , m_funcp{funcp}
        , m_fl{fl}
        , m_barrierOfVar{collectBarriersByVar(graph)} {}

    ~TaskBodyBuilder() {
        // Every body-builder path that collects pushes must flush them into its own
        // stream before the builder dies - an unflushed path silently DROPS its
        // pushes (found real, not guessed: buildRelay() was missed when deferred
        // collection first landed, and every fan/DTT body came out with memory writes
        // but no push_args at all - a wedge at run time with nothing locally wrong).
        UASSERT_OBJ(m_pendingPushes.empty(), m_funcp,
                    "ButterSim backend: emitPushArgsCall() collected pushes that were never "
                    "flushed - a body-builder path is missing its flushPushArgsCalls()");
    }

    // Locals that were filled from an incoming argument register or from tile memory, i.e.
    // values this task RECEIVED rather than computed. Populated by emitReconstructFromEdge()
    // and used only by emitValueTrace() - see its own comment on why the distinction matters.
    std::set<const AstVar*> m_inputLocals;

    // The dynamic-array barrier vertex 'vtxp' itself accesses (reads or writes), if
    // any - i.e. is 'vtxp' a dynamic-array accessor at all? Resolved via
    // dynArrayVarp()+m_barrierOfVar (set at Phase 1 creation time and a whole-graph
    // scan, respectively), *not* by walking vtxp's own edges: once a barrier has more
    // than 8 real writers/readers, Phase 4's fan-in/fan-out tree redirects a real
    // vertex's edge onto a synthetic gather/distribute node instead, so the barrier is
    // often no longer a direct neighbor by the time Phase 6 runs - confirmed a real,
    // silent bug this way (tests/regfile/regfile.v's 128 writers all resolved to "no barrier"
    // under the older edge-walking approach, silently skipping this file's own
    // tile-memory-write codegen for every one of them), not guessed.
    BtrSimTaskVertex* barrierFor(BtrSimTaskVertex* vtxp) {
        const AstVar* const varp = vtxp->dynArrayVarp();
        if (!varp) return nullptr;
        const auto it = m_barrierOfVar.find(varp);
        UASSERT_OBJ(it != m_barrierOfVar.end(), vtxp,
                    "ButterSim backend: no barrier vertex found for dynamic-array variable '"
                        << varp->prettyNameQ() << "'");
        return it->second;
    }

    // Real (AST-backed) task: reconstruct externally-sourced locals, clone+rewire this
    // task's own original statements (in their original, dependency-valid order - see
    // BtrSimTaskVertex::absorbAsProducer()), then emit every outgoing edge.
    void buildReal(BtrSimTaskVertex* vtxp) {
        // Dynamic-array access special case, checked *before* the ordinary
        // declareLocalsFromOrigs() path below - that path's own UASSERT_OBJ would
        // otherwise hard-fail on this vertex's own dynamically-indexed AstArraySel.
        // The single-statement case (matchWholeDynArrayAccess()'s own scope) covers
        // every dynamic-array access no wider than 32 bits directly - a dynamic-array
        // variable's occurrences never participate in this file's *other*
        // word-copy/word-write coalescing (those detectors only ever match a bare
        // AstWordSel shape, never one wrapping an AstArraySel), so this is not a
        // short-circuit that could skip a genuine multi-statement vertex coalesced for
        // an unrelated reason - including one whose (arbitrary, per that detector's own
        // design) RHS merely happens to *read* a dynamic array, e.g. tests/gatedreg/gatedreg.v's
        // own 'tap[gi*32+:32] = mem[gi]' taps. The multi-statement case
        // (matchDynArrayWordWriteRun()'s own scope - V3BtrSimGraph.cpp's
        // makeGuardedWordWriteVertex() coalescing V3Expand's own word-split of a value
        // wider than 32 bits, e.g. tests/cache/cache.v's own 'data_ram[idx][511:448] <=
        // data_in;') is a real, separate dynamic-array *write* shape, checked as its own
        // fallback rather than folded into the single-statement check above. barrierp is
        // looked up unconditionally (not just for these two cases) since the fallthrough
        // path below also needs it, for a constant-indexed write whose other side isn't
        // a bare variable, or a constant-indexed read anywhere in a coalesced vertex -
        // see emitConstIndexArrayWrites()'s/emitConstIndexArrayReads()'s own comments.
        struct BuildItem {
            bool isDynAccess = false;
            BtrSimTaskVertex* barrierp = nullptr;
            DynArrayAccess access{};
            std::vector<AstNode*> stmts;
            AstNode* guardp = nullptr;
        };
        std::vector<BuildItem> items;
        const auto& origs = vtxp->origs();
        for (size_t idx = 0; idx < origs.size();) {
            AstNode* const stmtp = origs[idx];
            AstNode* const guardp = vtxp->origGuardAt(idx);
            BtrSimTaskVertex* itemBarrierp = nullptr;
            stmtp->foreach([&](const AstVarRef* refp) {
                if (itemBarrierp) return;
                const auto it = m_barrierOfVar.find(refp->varp());
                if (it != m_barrierOfVar.end()) itemBarrierp = it->second;
            });
            if (!itemBarrierp) itemBarrierp = barrierFor(vtxp);
            if (itemBarrierp) {
                const AstVar* const bVarp = itemBarrierp->barrierVarp();
                if (guardp) {
                    size_t runEnd = idx + 1;
                    while (runEnd < origs.size() && vtxp->origGuardAt(runEnd) == guardp) {
                        std::vector<AstNode*> candSlice(origs.begin() + idx,
                                                        origs.begin() + runEnd + 1);
                        DynArrayAccess tmpAcc;
                        if (!matchDynArrayWordWriteRun(candSlice, bVarp, tmpAcc)) break;
                        ++runEnd;
                    }
                    if (runEnd > idx + 1) {
                        std::vector<AstNode*> runSlice(origs.begin() + idx, origs.begin() + runEnd);
                        DynArrayAccess access;
                        if (matchDynArrayWordWriteRun(runSlice, bVarp, access)) {
                            items.push_back(BuildItem{true, itemBarrierp, access, {}, guardp});
                            idx = runEnd;
                            continue;
                        }
                    }
                }
                DynArrayAccess access;
                if (matchWholeDynArrayAccess(stmtp, bVarp, access)) {
                    items.push_back(BuildItem{true, itemBarrierp, access, {}, guardp});
                    ++idx;
                    continue;
                }
            }
            if (!items.empty() && !items.back().isDynAccess && items.back().guardp == guardp) {
                items.back().stmts.push_back(stmtp);
            } else {
                items.push_back(BuildItem{false, nullptr, {}, {stmtp}, guardp});
            }
            ++idx;
        }
        for (const BuildItem& item : items) {
            if (item.isDynAccess) {
                if (item.access.idxVarp) localFor(item.access.idxVarp, -1, nullptr);
                if (item.access.otherVarp) localFor(item.access.otherVarp, -1, nullptr);
                if (item.guardp) declareLocalsFromOrigs(item.guardp);
                if (item.access.condp) declareLocalsFromOrigs(item.access.condp);
                if (item.access.fallbackp) declareLocalsFromOrigs(item.access.fallbackp);
                if (item.access.idxExprp) declareLocalsFromOrigs(item.access.idxExprp);
                if (item.access.otherExprp) declareLocalsFromOrigs(item.access.otherExprp);
            } else {
                for (AstNode* const s : item.stmts) declareLocalsFromOrigs(s);
                if (item.guardp) declareLocalsFromOrigs(item.guardp);
            }
        }
        // W4-4c: For a task with a single guarded VlWide dynamic-array write (with optional
        // prefix statements computing dim/guard), sink write-data reconstruction inside
        // `if (guard)` when that wide var is unused by any other item/guard/idx/outEdges.
        std::unordered_set<const BtrSimTaskEdge*> deferredSet;
        std::vector<const BtrSimTaskEdge*> deferredInEdges;
        int deferredItemIdx = -1;
        {
            int dynWriteCount = 0;
            for (size_t ii = 0; ii < items.size(); ++ii) {
                if (items[ii].isDynAccess && items[ii].access.isWrite && items[ii].guardp
                    && items[ii].access.otherVarp && !items[ii].access.otherExprp) {
                    deferredItemIdx = static_cast<int>(ii);
                    ++dynWriteCount;
                }
            }
            if (dynWriteCount != 1) deferredItemIdx = -1;
        }
        if (deferredItemIdx >= 0) {
            const BuildItem& wItem = items[deferredItemIdx];
            const AstVar* const wVarp = wItem.access.otherVarp;
            const auto locIt = m_localOf.find(VarKey{wVarp, -1});
            if (locIt != m_localOf.end() && locIt->second->dtypep()
                && locIt->second->dtypep()->width() > 64) {
                bool usedElsewhere = (wItem.access.idxVarp == wVarp);
                auto checkUses = [&](AstNode* np) {
                    if (!np || usedElsewhere) return;
                    for (const VarRefOccurrence& occ : collectVarRefOccurrences(np)) {
                        if (occ.refp->varp() == wVarp) { usedElsewhere = true; break; }
                    }
                };
                checkUses(wItem.guardp);
                checkUses(wItem.access.idxExprp);
                for (size_t ii = 0; ii < items.size() && !usedElsewhere; ++ii) {
                    if (static_cast<int>(ii) == deferredItemIdx) continue;
                    checkUses(items[ii].guardp);
                    if (items[ii].isDynAccess) {
                        if (items[ii].access.idxVarp == wVarp || items[ii].access.otherVarp == wVarp)
                            usedElsewhere = true;
                        checkUses(items[ii].access.condp);
                        checkUses(items[ii].access.fallbackp);
                        checkUses(items[ii].access.idxExprp);
                        checkUses(items[ii].access.otherExprp);
                    } else {
                        for (AstNode* const s : items[ii].stmts) checkUses(s);
                    }
                }
                for (V3GraphEdge& oe : vtxp->outEdges()) {
                    if (usedElsewhere) break;
                    for (const PayloadPlace& pl : payloadPlaces(oe.as<BtrSimTaskEdge>())) {
                        if (pl.varp == wVarp) { usedElsewhere = true; break; }
                    }
                }
                if (!usedElsewhere) {
                    for (V3GraphEdge& ie : vtxp->inEdges()) {
                        const BtrSimTaskEdge* const ep = ie.as<BtrSimTaskEdge>();
                        const auto places = payloadPlaces(ep);
                        if (places.empty()) continue;
                        bool onlyW = true;
                        for (const PayloadPlace& pl : places) {
                            if (pl.varp != wVarp) { onlyW = false; break; }
                        }
                        if (onlyW) {
                            deferredSet.insert(ep);
                            deferredInEdges.push_back(ep);
                        }
                    }
                }
            }
        }
        std::ostringstream pre;
        {
            std::vector<const BtrSimTaskEdge*> inEdgeVec;
            for (const V3GraphEdge& edge : vtxp->inEdges()) {
                const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
                if (!deferredSet.count(ep)) inEdgeVec.push_back(ep);
            }
            m_memHoister.prepareForEdges(pre, inEdgeVec, vtxp->tileId(), /*isWrite:*/ false);
        }
        for (V3GraphEdge& edge : vtxp->inEdges()) {
            const BtrSimTaskEdge* const ep = edge.as<BtrSimTaskEdge>();
            if (!deferredSet.count(ep)) emitReconstructFromEdge(pre, ep, vtxp->tileId());
        }
        if (!pre.str().empty()) m_funcp->addStmtsp(new AstCStmt{m_fl, pre.str()});
        {
            std::unordered_set<VarKey, VarKeyHash> loadedElems;
            for (const BuildItem& item : items) {
                if (item.guardp) emitConstIndexArrayReads(item.guardp, loadedElems);
                if (item.isDynAccess) {
                    if (item.access.condp) emitConstIndexArrayReads(item.access.condp, loadedElems);
                    if (item.access.fallbackp) emitConstIndexArrayReads(item.access.fallbackp, loadedElems);
                    if (item.access.idxExprp) emitConstIndexArrayReads(item.access.idxExprp, loadedElems);
                    if (item.access.otherExprp) emitConstIndexArrayReads(item.access.otherExprp, loadedElems);
                } else {
                    for (AstNode* const s : item.stmts) emitConstIndexArrayReads(s, loadedElems);
                }
            }
        }
        emitInputSnapshot();
        for (size_t ii = 0; ii < items.size(); ++ii) {
            const BuildItem& item = items[ii];
            if (item.isDynAccess) {
                const auto* const defPtr = (static_cast<int>(ii) == deferredItemIdx)
                                               ? &deferredInEdges
                                               : nullptr;
                emitDynArrayAccessItem(vtxp, item.barrierp, item.access, item.guardp, defPtr);
            } else {
                for (AstNode* const s : item.stmts) {
                    m_funcp->addStmtsp(VN_AS(cloneAndRewire(s), NodeStmt));
                }
                emitConstIndexArrayWritesForRange(item.stmts, item.guardp);
                emitDynIndexArrayWritesForGuard(item.guardp);
            }
        }

        std::ostringstream post;
        {
            std::vector<const BtrSimTaskEdge*> outEdgeVec;
            for (const V3GraphEdge& edge : vtxp->outEdges()) outEdgeVec.push_back(edge.as<BtrSimTaskEdge>());
            m_memHoister.prepareForEdges(post, outEdgeVec, vtxp->tileId(), /*isWrite:*/ true);
        }
        for (V3GraphEdge& edge : vtxp->outEdges()) {
            emitOutgoingEdge(post, edge.as<BtrSimTaskEdge>());
        }
        flushPushArgsCalls(post);
        if (!post.str().empty()) m_funcp->addStmtsp(new AstCStmt{m_fl, post.str()});
    }

    // Synthetic DTT or fan-in/fan-out relay task: no origs() to clone - purely
    // mechanical word relaying, blind to original-variable identity (Sec 6: "the Merge
    // Unit is agnostic to whether parents are original RTL producers or auxiliary
    // gatherers"). Builds a (var, wordOffset) -> C++ expression map from every
    // inbound edge's direct/memory words, then looks up each outbound edge's own
    // needed (var, wordOffset) range in that map - keyed lookup, not positional, so
    // neither the order edges happen to be visited in nor whether two different
    // inbound edges happen to (legitimately) carry the same word twice can produce a
    // wrong result. A DTT is just the special case of exactly one real inbound
    // payload edge (plus one empty WAR edge) and one outbound memory-sync edge.
    //
    // Two real bugs found and fixed on tests/stress/stress.v's out_fanout_result (a
    // constant, reproducibly wrong value on every cycle - both root-caused via
    // effectiveSegments() tracing, not guessed), which this design fixes together:
    //
    // 1. This function used to flatten every inbound edge's words into one
    // positional buffer, in raw inEdges() insertion order, then hand out sequential
    // slices of it to outbound edges via a monotonically-advancing cursor - trusting
    // that insertion order always matches the aggregate's true word order. That
    // holds for a relay node's *first* construction (buildFanInTree()/
    // buildFanOutTree() concatenate children in the same order they later iterate
    // them in) but not once V3BtrSimDAllocateArgs.cpp's allocateOneEdge() cross-tile-
    // splits one of a relay node's edges into [a narrowed direct-arg portion, keeping
    // the original edge] + [a new DTT chain with its own sync edge into the same
    // node] - the new DTT sync edge is simply tail-appended to inEdges(), with no
    // relationship enforced between insertion order and the two edges' relative word
    // offsets. Confirmed concretely on btrsim_fan0 (relaying wide_sum's words[0..7] to
    // the wide_hash[] XOR-reduce tasks): one inbound edge (a DTT chunk) carried
    // words[5,6,7], the other (a sibling FANOUT distribute) carried words[0..4] - in
    // that (wrong) insertion order, the old positional buffer read [5,6,7,0,1,2,3,4]
    // instead of [0,1,2,3,4,5,6,7], scrambling which words each downstream task
    // actually received.
    //
    // 2. Deeper and independent: a relay node can legitimately receive the *same*
    // underlying word more than once, when a source vertex serves multiple
    // independent downstream consumer groups that each needed their own >8-way fan-
    // out reduction (tests/stress/stress.v's wide_sum feeds both wide_hash's 17 fine-
    // grained readers *and* its own single register-commit reader; when wide_sum
    // itself later needed re-wrapping - new WAR-sync edges pushed its own child count
    // over 8 - the re-wrap grouped the wide_hash-side and register-commit-side
    // relay nodes as ordinary siblings and summed their word counts as if they were
    // disjoint, producing a 26-"word" aggregate for a value that is only 16 words
    // wide). A purely positional buffer has no way to represent "this word is needed
    // twice, by two different downstream paths" - whichever cursor position a given
    // outbound edge happens to land on, right or wrong, is what it gets. Confirmed
    // via a targeted trace on btrsim_fan7 (wide_sum's own re-wrap point): its inbound
    // edges' effectiveSegments() showed genuinely overlapping wordOffset ranges, not
    // a data-flow bug elsewhere. The keyed lookup this function now uses makes a
    // redundant copy harmless (it just overwrites the same key with the same value)
    // instead of corrupting a monotonic cursor's position for every edge after it.
    void buildRelay(BtrSimTaskVertex* vtxp) {
        std::ostringstream body;
        {
            std::vector<const BtrSimTaskEdge*> inEdgeVec, outEdgeVec;
            for (const V3GraphEdge& edge : vtxp->inEdges()) inEdgeVec.push_back(edge.as<BtrSimTaskEdge>());
            for (const V3GraphEdge& edge : vtxp->outEdges()) outEdgeVec.push_back(edge.as<BtrSimTaskEdge>());
            m_memHoister.prepareForEdges(body, inEdgeVec, vtxp->tileId(), /*isWrite:*/ false);
            m_memHoister.prepareForEdges(body, outEdgeVec, vtxp->tileId(), /*isWrite:*/ true);
        }
        std::map<std::pair<const AstVar*, int>, string> wordAt;
        for (V3GraphEdge& edge : vtxp->inEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            const std::vector<BtrSimVarSegment> segs = effectiveSegments(dedgep);
            UINFO(6, "buildRelay " << vtxp->name() << " IN from="
                      << edge.fromp()->as<BtrSimTaskVertex>()->name()
                      << " argSlotCount=" << dedgep->argSlotCount()
                      << " memWordCount=" << dedgep->memWordCount() << " isWar=" << dedgep->isWar()
                      << " segs=" << segs.size());
            // Keyed by (var, word) exactly as before - what changes with a packed inbound
            // edge is only that several keys resolve into ONE argument register, each with its
            // own shift and mask.
            for (const PayloadPlace& pl : payloadPlaces(dedgep)) {
                wordAt[{pl.varp, pl.varWord}]
                    = extractField(inboundWordRef(dedgep, pl.payloadWord, vtxp->tileId()), pl);
            }
        }
        UINFO(5, "buildRelay " << vtxp->name() << " total distinct words=" << wordAt.size());

        for (V3GraphEdge& edge : vtxp->outEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            const auto* const targetp = dedgep->top()->as<BtrSimTaskVertex>();
            const std::vector<BtrSimVarSegment> segs = effectiveSegments(dedgep);
            UINFO(6, "buildRelay " << vtxp->name() << " OUT to=" << targetp->name()
                      << " argSlotCount=" << dedgep->argSlotCount()
                      << " memWordCount=" << dedgep->memWordCount() << " isWar=" << dedgep->isWar()
                      << " segs=" << segs.size());
            std::map<int, std::vector<std::pair<PayloadPlace, string>>> fieldsOfWord;
            int cursor = 0;
            for (const PayloadPlace& pl : payloadPlaces(dedgep)) {
                {
                    const auto it = wordAt.find({pl.varp, pl.varWord});
                    if (it == wordAt.end()) {
                        // Name the exact missing word and list what *is* buffered - a
                        // bare "has no buffered word" says nothing about which of a
                        // multi-word aggregate desynced, which is the only thing that
                        // localizes this class of bug (see this function's own header
                        // comment for two prior, separately-root-caused instances).
                        std::ostringstream have;
                        for (const auto& pair : wordAt) {
                            have << "\n      have: " << pair.first.first->prettyName() << " word"
                                 << pair.first.second;
                        }
                        vtxp->v3fatalSrc("ButterSim backend: relay task '"
                                         << vtxp->name() << "' has no buffered word for outgoing "
                                         << "edge to '" << targetp->name() << "'"
                                         << "\n      need: " << pl.varp->prettyName() << " word"
                                         << pl.varWord << " (field " << (cursor + 1) << " of "
                                         << segs.size() << ")" << have.str());
                    }
                    fieldsOfWord[pl.payloadWord].emplace_back(pl, it->second);
                    ++cursor;
                }
            }
            emitPayloadWords(body, dedgep, targetp, fieldsOfWord);
        }
        flushPushArgsCalls(body);
        if (!body.str().empty()) m_funcp->addStmtsp(new AstCStmt{m_fl, body.str()});
    }
};

}  // namespace

//=============================================================================

std::unordered_map<const BtrSimTaskVertex*, string>
V3BtrSimDEmitTask::assignFuncNames(BtrSimTaskGraph& graph, BtrSimTaskIdMap* taskIdsp) {
    std::unordered_map<const BtrSimTaskVertex*, string> names;
    int taskIdx = 0, dttIdx = 0, fanIdx = 0, sinkIdx = 0, barrierIdx = 0;
    // The dense id, incremented for every vertex that gets a name. Assigned from this walk
    // rather than a second one on purpose - see BtrSimTaskIdMap's comment in the header.
    uint32_t nextTaskId = 0;
    const auto record = [&](const BtrSimTaskVertex* vtxp) {
        if (taskIdsp) taskIdsp->emplace(vtxp, nextTaskId);
        ++nextTaskId;
    };
    for (V3GraphVertex& vtx : graph.vertices()) {
        BtrSimTaskVertex* const vtxp = vtx.as<BtrSimTaskVertex>();
        if (vtxp->isSynthetic()) {
            const string& label = vtxp->name();
            if (label.rfind("EXTERN", 0) == 0) continue;  // Never a push_args target
            // Checked via the real isArrayBarrier() flag, not name-prefix matching
            // like every other kind below - a barrier gets a real, generated relay
            // body (see emitTask()'s own dispatch), unlike EXTERN/SINK, so it needs
            // its own distinct category rather than falling into the fan-node bucket.
            if (vtxp->isArrayBarrier()) {
                names.emplace(vtxp, "btrsim_barrier" + cvtToStr(barrierIdx++));
            } else if (label.rfind("DTT", 0) == 0) {
                names.emplace(vtxp, "btrsim_dtt" + cvtToStr(dttIdx++));
            } else if (label.rfind("SINK", 0) == 0) {
                names.emplace(vtxp, "btrsim_sink" + cvtToStr(sinkIdx++));
            } else {
                names.emplace(vtxp, "btrsim_fan" + cvtToStr(fanIdx++));
            }
            record(vtxp);
        } else {
            names.emplace(vtxp, "btrsim_task" + cvtToStr(taskIdx++));
            record(vtxp);
        }
    }
    return names;
}

AstCFunc* V3BtrSimDEmitTask::emitTask(
    BtrSimTaskGraph& graph, BtrSimTaskVertex* vtxp,
    const std::unordered_map<const BtrSimTaskVertex*, string>& funcNames, uint32_t depthP) {
    if (vtxp->isSynthetic()) {
        const string& label = vtxp->name();
        // EXTERN (primary input) and SINK (primary output) vertices are non-executing
        // boundary placeholders with no worker function body (driven/popped by runner.cpp
        // via btrsim_io.h and TM_SINK_BASE) - see V3BtrSimGraph.h's BtrSimTaskVertex docs.
        if (label.rfind("EXTERN", 0) == 0 || label.rfind("SINK", 0) == 0) return nullptr;
    }

    const auto nameIt = funcNames.find(vtxp);
    UASSERT_OBJ(nameIt != funcNames.end(), vtxp, "ButterSim backend: vertex has no assigned function name");
    FileLine* const fl = vtxp->isSynthetic() ? v3Global.rootp()->fileline() : vtxp->origp()->fileline();

    AstCFunc* const funcp = new AstCFunc{fl, nameIt->second, nullptr, "void"};
    // isStatic (no 'this'/vlSelf) + isMethod(false) (so isProperMethod()==false too,
    // since isProperMethod()==isMethod()&&!isLoose()) together suppress *every*
    // module/class-scope name-prefixing path in V3EmitCBase.cpp's
    // funcNameProtect()/emitCFuncHeader() - confirmed necessary, not just isStatic()
    // alone: funcNameProtect() prepends "{module}__" for any isLoose() function
    // regardless of isStatic(), and emitCFuncHeader() separately prepends
    // "{module}::" for any isProperMethod() function - this function belongs to no
    // real AstNodeModule at all (deliberately - it is emitted standalone, outside the
    // normal per-module file structure - EmitCImp.cpp's own EmitCFile does the same
    // for a pre-built AstCFile), so EmitCParentModule::get() on it, or on any
    // caller-supplied modp, would be null/meaningless; leaving isLoose() at its
    // default false avoids ever needing a real modp here at all. Found via a real
    // link failure: an earlier isLoose(true) attempt rendered this function's
    // *definition* as 'Vtop___024root__btrsim_task0' while every push_args<&btrsim_task0,
    // ...>/forward-declaration call site (this file's own, using the plain
    // assignFuncNames() name) still said 'btrsim_task0' - two never-matching symbols.
    funcp->isStatic(true);
    funcp->isMethod(false);

    const int maxSlot = computeMaxDirectSlot(vtxp);
    string argTypes = "btrsim_ts_t ts";
    for (int i = 0; i < maxSlot; ++i) argTypes += ", uint64_t r" + cvtToStr(i);
    funcp->argTypes(argTypes);

    bool usesCrossCycleMem = false;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
        if (dedgep->isCrossCycle() && dedgep->memWordCount() > 0) {
            usesCrossCycleMem = true;
            break;
        }
    }
    if (!usesCrossCycleMem) {
        for (const V3GraphEdge& edge : vtxp->outEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->isCrossCycle() && dedgep->memWordCount() > 0) {
                usesCrossCycleMem = true;
                break;
            }
        }
    }
    if (usesCrossCycleMem) {
        if (depthP > 0 && (depthP & (depthP - 1U)) == 0U) {
            uint32_t log2P = 0;
            for (uint32_t tmp = depthP; tmp > 1U; tmp >>= 1U) ++log2P;
            funcp->addStmtsp(new AstCStmt{
                fl, "const uint32_t btrsim_parity = static_cast<uint32_t>((ts >> " + cvtToStr(log2P)
                        + "U) & 1U);\n"});
        } else {
            funcp->addStmtsp(new AstCStmt{
                fl, "const uint32_t btrsim_parity = static_cast<uint32_t>((ts / kBtrSimDepthP) & 1);\n"});
        }
    }

    TaskBodyBuilder builder{graph, funcNames, funcp, fl};
    if (vtxp->isSynthetic()) {
        builder.buildRelay(vtxp);
    } else {
        builder.buildReal(vtxp);
    }
    // Last of all, so every local it prints already holds its final value.
    builder.emitValueTrace(vtxp);
    funcp->addStmtsp(new AstCStmt{fl, "BTRSIM_TASK_END();\n"});
    return funcp;
}
