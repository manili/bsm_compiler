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
//
// Assigns BtrSimTaskVertex::tileId() for every vertex of a BtrSimTaskGraph:
//   1. Host/SINK I/O tasks are pinned to TILE_MAIN and excluded from METIS.
//   2. Tasks accessing the same dynamically-indexed unpacked array are united
//      into an atomic MustColocate cluster around that array's barrier vertex.
//   3. When --btrsim-memory-tiles > 0, array clusters meeting
//      --btrsim-mem-tile-threshold-words are placed on virtual TILE_MEMORYs;
//      when --btrsim-memory-tiles == 0 (OPT-D0), all unpinned compute and array
//      clusters enter METIS_PartGraphKway across --btrsim-worker-tiles with a 4x
//      >5-word DTT spill-cliff edge cost and post-METIS cut-first, compute-
//      guarded array-word balancing (--btrsim-balance-array-words).
//   4. After V3BtrSimDCoarsen, rebalancePostCoarsen() runs a 3-pass KL balancer
//      (W3-4 / W5-2: silicon-calibrated R^2=0.968 cycle cost + wide-DTT cost,
//      Merge-slot balance, and cross-tile communication balance) while keeping
//      pinned vertices and MustColocate array clusters atomic.
//
// Requires HAVE_METIS (configured via configure.ac / CMakeLists.txt).
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMPARTITION_H_
#define VERILATOR_V3BTRSIMPARTITION_H_

#include "config_build.h"
#include "verilatedos.h"

class BtrSimTaskGraph;

//=============================================================================

class V3BtrSimPartition final {
public:
    static void partition(BtrSimTaskGraph& graph) VL_MT_DISABLED;
    static void rebalancePostCoarsen(BtrSimTaskGraph& graph) VL_MT_DISABLED;
};

#endif  // Guard
