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
//
// Multi-phase critical-path- and RTB-bounded task coarsening (Phase 0 wide-bus
// >64b contraction at 1.5x-2x cap, Phase 1 direct producer->consumer fusion,
// Phases 2-3 shared-parent/shared-sink sibling fusion with HarnessReach cycle
// prevention, CritPathTracker, and Brent workBoundBudget). Runs after initial
// V3BtrSimPartition tile placement so merges stay strictly tile-local.
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMDCOARSEN_H_
#define VERILATOR_V3BTRSIMDCOARSEN_H_

#include "config_build.h"
#include "verilatedos.h"

class BtrSimTaskGraph;

//=============================================================================

class V3BtrSimDCoarsen final {
public:
    static void coarsen(BtrSimTaskGraph& graph) VL_MT_DISABLED;
};

#endif  // Guard
