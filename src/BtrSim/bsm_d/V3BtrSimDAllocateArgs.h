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
//
// Enforces the 5-register (40-byte) direct-argument limit, the 8-parent
// hardware Merge CAM / parents_mask[7:0] limit (kMaxParents = 8), and the
// 64-child outbound fan-out threshold (kMaxChildren = 64, W3-3) on the
// coarsened BtrSimTaskGraph. Sub-64-bit scalar edges are FFD bin-packed into
// shared 64-bit register words (BtrSimPackedField), oversized/cross-tile payloads
// spill to tile-local .bss memory (with allocateSharedSpill reuse on same-tile
// multi-cast) or synthesized Data-Transfer-Tasks (DTTs), non-RAW-implied
// cross-cycle WAR edges are injected selectively, and k-ary fan-in/fan-out
// relay trees resolve any remaining parent, parent-mask-bit, or child overflow.
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMDALLOCATEARGS_H_
#define VERILATOR_V3BTRSIMDALLOCATEARGS_H_

#include "config_build.h"
#include "verilatedos.h"

class BtrSimTaskGraph;

//=============================================================================

// Attribution counters for fan trees built during allocate(). Inbound fan-in is bounded
// independently by kMaxParents (<=8 inbound edges) and kMaxParentBits (<=8 parents_mask
// bits, where multi-word direct edges consume one bit per 64-bit register slot after
// BtrSimPackedField sub-64-bit FFD bin-packing), while outbound fan-out is bounded by
// kMaxChildren (<=64 outbound edges). Recording which bound triggered each tree before
// relays mutate the graph separates true structural arity from wide-payload bit pressure.
struct BtrSimFanTreeCause final {
    int faninByParentCount = 0;  // >8 inbound edges (kMaxParents)
    int faninByBitsOnly = 0;  // <=8 inbound edges but >8 parents_mask bits (kMaxParentBits)
    int fanoutByChildCount = 0;  // >64 outbound edges (kMaxChildren)
};

//=============================================================================

class V3BtrSimDAllocateArgs final {
public:
    static void allocate(BtrSimTaskGraph& graph) VL_MT_DISABLED;
    // Attribution for the trees built by the most recent allocate() call - see
    // BtrSimFanTreeCause above. Reset by each allocate().
    static const BtrSimFanTreeCause& fanTreeCause() VL_MT_DISABLED;
};

#endif  // Guard
