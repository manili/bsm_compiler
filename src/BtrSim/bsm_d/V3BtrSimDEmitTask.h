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
//
// Builds one free-standing AstCFunc per BtrSimTaskVertex: for a real (AST-backed) task,
// by cloning its origs() statements and rewiring every AstVarRef that crosses the new
// function's boundary onto a fresh local variable (initialized from r0..r4/tile-local
// memory for an external input; left as a plain uninitialized local otherwise), then
// emitting one push_args<...>/tile_mem[] write per outgoing edge; for a synthetic
// DTT/fan-in/fan-out node, by synthesizing a body from scratch (there is no origs() to
// clone). Returns nullptr for an EXTERN/SINK placeholder vertex (V3BtrSimGraph.cpp),
// which gets no function body at all - see V3BtrSimGraph.h's BtrSimTaskVertex::name()
// prefix convention.
//
// The resulting AstCFunc is not yet attached to the netlist or emitted as text - the
// caller (V3EmitBtrSim.cpp) is responsible for both, exactly as it already is for
// main().
//
//*************************************************************************

#ifndef VERILATOR_V3BTRSIMDEMITTASK_H_
#define VERILATOR_V3BTRSIMDEMITTASK_H_

#include "config_build.h"
#include "verilatedos.h"

#include <string>
#include <unordered_map>

class BtrSimTaskGraph;
class BtrSimTaskVertex;
class AstCFunc;

//=============================================================================

class V3BtrSimDEmitTask final {
public:
    // Dense 16-bit logical task tag (0..N-1 over every named vertex, assigned in the
    // exact walk order of assignFuncNames()). Not derivable from the C++ function name
    // because per-kind counters (btrsim_taskN/btrsim_dttN/btrsim_fanN/btrsim_sinkN/btrsim_barrierN)
    // each start at 0.
    //
    // Under the Direct-Wire 2-flit descriptor contract, FLIT 1
    // carries the linker-resolved execution entry point fn_ptr[31:0] directly on wire
    // (0 for non-executing Sink descriptors, with fn_ptr[30:26] stamped post-link with
    // exact 64B-line task size for L1I RTB prefetch - zero tile lookup ROMs), while
    // FLIT 0[51:36] carries this orthogonal linker-independent 16-bit task_tag for four
    // hardware/simulation subsystems: (1) Sink FIFO output channel demux (tid when
    // fn_ptr == 0 at TM_SINK_BASE = 0x8000_0000), (2) deterministic 56-bit AQ min-heap
    // tie-breaking prio_key = {eff_ts, pass, task_tag} matching RefSim bit-for-bit
    // regardless of link order, (3) Merge Unit CAM {ts, task_tag} multi-parent
    // rendezvous matching, and (4) hardware watchdog err_tid and golden trace telemetry.
    using BtrSimTaskIdMap = std::unordered_map<const BtrSimTaskVertex*, uint32_t>;

    // Assigns every non-EXTERN vertex in 'graph' (real or synthetic, including SINK)
    // a stable C++ identifier function name. Called once before emitTask() and passed to
    // both emitTask() and V3EmitBtrSim's header/main emission so every push_args<&name, ...>
    // call site and btrsim_tasks.h trait specialization agrees on the exact symbol name.
    //
    // 'taskIdsp', when non-null, receives the dense ids from the SAME walk. Deliberately one
    // function rather than two: a second walk that had to stay in step with this one is
    // exactly the kind of duplicated ordering assumption that produced this backend's
    // sink-numbering non-determinism bug.
    static std::unordered_map<const BtrSimTaskVertex*, std::string>
    assignFuncNames(BtrSimTaskGraph& graph, BtrSimTaskIdMap* taskIdsp = nullptr) VL_MT_DISABLED;

    static AstCFunc* emitTask(BtrSimTaskGraph& graph, BtrSimTaskVertex* vtxp,
                              const std::unordered_map<const BtrSimTaskVertex*, std::string>& funcNames,
                              uint32_t depthP = 0)
        VL_MT_DISABLED;
};

#endif  // Guard
