// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Emit C++ code targeting the ButterSim task-dataflow
//              runtime, in place of the stock V3EmitC backend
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
// Entry point for the ButterSim backend (--btrsim, --btrsim-arch). Invoked from
// Verilator.cpp in place of the V3EmitC::emitcInlines()..emitcImp() sequence. Drives
// the shared graph/partition/prioritize pipeline (common/V3BtrSim{Graph,Partition,
// Prioritize}) and dispatches to the target architecture passes (e.g., BSM-D:
// bsm_d/V3BtrSimD{Coarsen,AllocateArgs,EmitTask}) to emit btrsim_main.cpp,
// btrsim_tasks.h, btrsim_io.h, btrsim_virt_tiles.h, and <prefix>.mk.
//*************************************************************************

#ifndef VERILATOR_V3EMITBTRSIM_H_
#define VERILATOR_V3EMITBTRSIM_H_

#include "config_build.h"
#include "verilatedos.h"

//============================================================================

class V3EmitBtrSim final {
public:
    // Run the full ButterSim pipeline and emit generated C++ sources/headers and
    // host RefSim Makefile for the current netlist (v3Global.rootp()).
    static void emit();
};

#endif  // Guard
