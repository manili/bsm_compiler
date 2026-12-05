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
//
// Assigns edge timestamps and computes the global cycle depth P on the finalized
// post-allocation BtrSimTaskGraph (including synthesized DTTs and fan-tree relays):
//   1. Computes canonical ASAP hop depths and applies W5-1a two-tier non-leaf-
//      before-leaf water-filling Merge declustering (--btrsim-max-merge-per-slot)
//      plus optional power-of-2 P rounding (--btrsim-pow2-depth-p).
//   2. Finalizes each WAR edge's same-cycle vs cross-cycle classification and
//      verifies complete single-hop WAR clobber coverage across all memory edges.
//   3. Assigns every edge its push_args tsOffset() and flags cross-cycle edges
//      that require cycle-0 bootstrap descriptors in btrsim_main.cpp.
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMPRIORITIZE_H_
#define VERILATOR_V3BTRSIMPRIORITIZE_H_

#include "config_build.h"
#include "verilatedos.h"

class BtrSimTaskGraph;

//=============================================================================

class V3BtrSimPrioritize final {
public:
    // Assigns tsOffset()/needsBootstrap() to every edge in 'graph'. Returns the
    // finalized global cycle depth P (Algorithm 6's max Depth).
    static uint32_t prioritize(BtrSimTaskGraph& graph) VL_MT_DISABLED;
};

#endif  // Guard
