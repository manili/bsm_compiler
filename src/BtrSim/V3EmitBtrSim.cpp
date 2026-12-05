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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3EmitBtrSim.h"

#include "bsm_d/V3BtrSimDAllocateArgs.h"
#include "bsm_d/V3BtrSimDCoarsen.h"
#include "bsm_d/V3BtrSimDEmitTask.h"
#include "common/V3BtrSimGraph.h"
#include "common/V3BtrSimPartition.h"
#include "common/V3BtrSimPrioritize.h"
#include "common/V3BtrSimTiles.h"
#include "V3EmitCFunc.h"
#include "V3File.h"
#include "V3Global.h"
#include "V3Options.h"

#include <algorithm>
#include <iostream>
#include <map>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//############################################################################

namespace {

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

int numParentsOf(const BtrSimTaskVertex* vtxp) {
    int n = 0;
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        (void)edge;
        ++n;
    }
    return n;
}

// push_args' 4th template argument. Formerly the parent COUNT; now the parent MASK, because
// the merge unit completes a task by comparing expected against received bits rather than by
// counting arrivals - see btrsim_runtime.h. Delegates to the shared naming in V3BtrSimGraph.h so
// this file and V3BtrSimDEmitTask.cpp cannot disagree.
string parentsMaskText(const BtrSimTaskVertex* vtxp) { return btrsimParentsMaskText(vtxp); }

// Total 64-bit-btrsim-word footprint of one dynamic-array variable's full extent - see
// V3BtrSimPartition.cpp's own copy of this exact function for the full derivation and the
// real out-of-bounds bug the widthTotalBytes()-based formula caused (elementCount *
// per-element *word* count - matching V3BtrSimDEmitTask.cpp's own addressing scheme, which
// gives every element a full 64-bit word regardless of its own width). Duplicated
// locally per this backend's own established convention for small single-purpose
// helpers.
uint32_t arrayWordCount(const AstVar* varp) {
    AstNodeDType* const dtypep = varp->dtypep();
    if (!dtypep) return 1;
    const uint32_t elements = dtypep->arrayUnpackedElements();
    const uint32_t perElemWords = (dtypep->width() + 63) / 64;
    return elements * perElemWords;
}

// Highest (memOffset()+memWordCount()) over every memory-writing edge landing in each
// tile - i.e. the tile_mem[] array size that tile's DTT/same-tile-spill/relay writers
// collectively need. Keyed by the edge's own *target* vertex's tile, matching
// V3BtrSimDAllocateArgs.cpp's own TileMemAllocator (memory always lands in the consumer's
// tile - a same-tile spill's producer/consumer share one tile anyway). Also accounts
// for every dynamic-array BARRIER vertex's own whole-array reservation
// (arrayTileMemBase()/arrayWordCount(), V3BtrSimDAllocateArgs.cpp's allocateArrayBarriers())
// - a real, found-by-testing gap otherwise: that reservation is never reflected via any
// edge's own memOffset()/memWordCount() at all (a dynamic array's data moves directly
// between an accessing task's body and tile memory, a side-channel outside the ordinary
// edge-payload model - see V3BtrSimGraph.cpp's own comment on why), so a tile whose *only*
// memory use is one dynamic array's storage would otherwise get a zero-sized (or
// undersized) tile_mem[] array declared - or, for a fresh tile no ordinary edge ever
// lands memory on, no declaration at all, exactly the internal error ('tileworker1_mem'
// undeclared) this fix was written in response to.
std::map<int, int> computeTileMemSizes(BtrSimTaskGraph& graph) {
    std::map<int, int> sizes;
    for (V3GraphVertex& vtx : graph.vertices()) {
        for (V3GraphEdge& edge : vtx.outEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->memWordCount() <= 0) continue;
            const auto* const targetp = edge.top()->as<BtrSimTaskVertex>();
            const int tileId = dedgep->memTileId() >= 0 ? dedgep->memTileId() : targetp->tileId();
            const int span
                = dedgep->isCrossCycle() ? dedgep->memWordCount() * 2 : dedgep->memWordCount();
            int& sz = sizes[tileId];
            sz = std::max(sz, dedgep->memOffset() + span);
        }
        BtrSimTaskVertex* const barrierp = vtx.as<BtrSimTaskVertex>();
        if (!barrierp->isArrayBarrier()) continue;
        int& sz = sizes[barrierp->tileId()];
        sz = std::max(sz, barrierp->arrayTileMemBase()
                              + static_cast<int>(arrayWordCount(barrierp->barrierVarp())));
    }
    return sizes;
}

struct IoPortShape {
    const AstVar* varp = nullptr;
    string name;
    bool isUnpacked = false;
    int numElems = 1;
    int elemBits = 64;
    int wordsPerElem = 1;
    int totalWords() const { return numElems * wordsPerElem; }
};

IoPortShape classifyIoPort(const AstVar* varp) {
    IoPortShape ps;
    ps.varp = varp;
    string rawName = varp->prettyName();
    const size_t dotPos = rawName.find('.');
    if (dotPos != string::npos) rawName = rawName.substr(dotPos + 1);
    for (char& ch : rawName) {
        if (!std::isalnum(static_cast<unsigned char>(ch)) && ch != '_') ch = '_';
    }
    ps.name = rawName;
    const AstNodeDType* const dtp = varp->dtypep() ? varp->dtypep()->skipRefp() : nullptr;
    if (const AstUnpackArrayDType* const udtp = VN_CAST(dtp, UnpackArrayDType)) {
        ps.isUnpacked = true;
        ps.numElems = std::max(1, static_cast<int>(udtp->elementsConst()));
        const AstNodeDType* const subp
            = udtp->subDTypep() ? udtp->subDTypep()->skipRefp() : nullptr;
        ps.elemBits = subp ? std::max(1, subp->width()) : 64;
    } else {
        ps.isUnpacked = false;
        ps.numElems = 1;
        ps.elemBits = dtp ? std::max(1, dtp->width()) : std::max(1, varp->width());
    }
    ps.wordsPerElem = (ps.elemBits + 63) / 64;
    return ps;
}

std::vector<int> edgeWordOffsets(const BtrSimTaskEdge* edgep) {
    const int n = edgep->argSlotCount();
    std::vector<int> out;
    if (n <= 0) return out;
    out.reserve(n);
    if (!edgep->segments().empty()) {
        for (const BtrSimVarSegment& seg : edgep->segments()) {
            const int base = std::max(0, seg.wordOffset);
            for (int w = 0; w < seg.wordCount && static_cast<int>(out.size()) < n; ++w) {
                out.push_back(base + w);
            }
        }
    }
    const int fallbackBase = std::max(0, edgep->wordOffset());
    while (static_cast<int>(out.size()) < n) {
        out.push_back(fallbackBase + static_cast<int>(out.size()));
    }
    return out;
}

string formatPortWordExpr(const IoPortShape& ps, const string& baseExpr, int wordIdx) {
    const int w = std::max(0, std::min(ps.totalWords() - 1, wordIdx));
    if (!ps.isUnpacked && ps.wordsPerElem == 1) return baseExpr;
    if (!ps.isUnpacked && ps.wordsPerElem > 1) return baseExpr + "[" + cvtToStr(w) + "]";
    if (ps.isUnpacked && ps.wordsPerElem == 1) return baseExpr + "[" + cvtToStr(w) + "]";
    return baseExpr + "[" + cvtToStr(w / ps.wordsPerElem) + "]["
           + cvtToStr(w % ps.wordsPerElem) + "]";
}

//=============================================================================
// Emits the generated ButterSim task program across four files (plus <prefix>.mk):
//
//   btrsim_virt_tiles.h - per-design 1-indexed virtual tile constants (TILE_MAIN,
//                       TILE_MEMORY_*, TILE_WORKER_*); firmware builds instead include
//                       the profile-resolved physical tile map btrsim_phy_tiles.h.
//   btrsim_tasks.h      - prototypes for all real/DTT/fan/barrier/SINK tasks, extern
//                       declarations for tile*_mem[], btrsim_task_id::Of<&f> Direct-Wire
//                       compile-time traits, and btrsim_setup()/btrsim_register_task_names().
//   btrsim_io.h         - typed I/O structs and btrsim_io::{push_inputs,apply_sink} helpers
//                       consumed by host RefSim harnesses and Big Core runner.cpp.
//   btrsim_main.cpp     - preamble, alignas(64) tile*_mem[] definitions, kBtrSimDepthP,
//                       btrsim_register_task_names(), btrsim_setup() cycle-0 bootstrap, and
//                       every task's function body (V3BtrSimDEmitTask::emitTask() rendered
//                       via EmitCFunc without an owning AstNodeModule).
//

class BtrSimMainEmitter final : public EmitCFunc {
    BtrSimTaskGraph& m_graph;
    const std::unordered_map<const BtrSimTaskVertex*, string> m_funcNames;
    const V3BtrSimDEmitTask::BtrSimTaskIdMap m_taskIds;
    const uint32_t m_depthP;

    // Tile/depth/parent-count annotation ("// id=..., TILE_..., depth N, parents=...").
    // Useful for inspecting generated tasks and writing drivers without dumping .dot graphs.
    static string forwardDeclText(const BtrSimTaskVertex* vtxp, const string& name, uint32_t taskId) {
        std::ostringstream out;
        out << "void " << name << "(btrsim_ts_t ts";
        for (int i = 0; i < computeMaxDirectSlot(vtxp); ++i) out << ", uint64_t r" << i;
        out << ");  // id=" << taskId << ", " << btrsimTileConstName(vtxp->tileId()) << ", depth "
            << vtxp->depth() << ", parents=" << parentsMaskText(vtxp) << "\n";
        return out.str();
    }

    void emitVirtTilesHeader() {
        V3OutCFile vf{v3Global.opt.makeDir() + "/btrsim_virt_tiles.h"};
        vf.putsHeader();
        vf.puts("// DESCRIPTION: Verilator output: ButterSim virtual tile topology\n");
        vf.puts("//\n");
        vf.puts("// Pure leaf header defining this design's virtual tile topology (--btrsim-memory-tiles "
                + cvtToStr(v3Global.opt.btrsimMemoryTiles()) + " --btrsim-worker-tiles "
                + cvtToStr(v3Global.opt.btrsimWorkerTiles()) + ").\n");
        vf.puts("#ifndef BTRSIM_VIRT_TILES_H_\n");
        vf.puts("#define BTRSIM_VIRT_TILES_H_\n\n");
        const int vmem = v3Global.opt.btrsimMemoryTiles();
        const int vwork = v3Global.opt.btrsimWorkerTiles();
        const int vtotal = 1 + vmem + vwork;
        vf.puts("#define BTRSIM_VIRT_MAIN_TILES   1U\n");
        vf.puts("#define BTRSIM_VIRT_MEMORY_TILES " + cvtToStr(vmem) + "U\n");
        vf.puts("#define BTRSIM_VIRT_WORKER_TILES " + cvtToStr(vwork) + "U\n");
        vf.puts("#define BTRSIM_VIRT_TOTAL_TILES  " + cvtToStr(vtotal) + "U\n\n");
        vf.puts("#define VIRT_TILE_MAIN         0U\n");
        for (int k = 1; k <= vmem; ++k) {
            vf.puts("#define VIRT_TILE_MEMORY_" + cvtToStr(k) + "     " + cvtToStr(k) + "U\n");
        }
        for (int k = 1; k <= vwork; ++k) {
            vf.puts("#define VIRT_TILE_WORKER_" + cvtToStr(k) + "     " + cvtToStr(vmem + k) + "U\n");
        }
        vf.puts("\n#define TILE_MAIN              VIRT_TILE_MAIN\n");
        for (int k = 1; k <= vmem; ++k) {
            vf.puts("#define TILE_MEMORY_" + cvtToStr(k) + "          VIRT_TILE_MEMORY_"
                    + cvtToStr(k) + "\n");
        }
        for (int k = 1; k <= vwork; ++k) {
            vf.puts("#define TILE_WORKER_" + cvtToStr(k) + "          VIRT_TILE_WORKER_"
                    + cvtToStr(k) + "\n");
        }
        vf.puts("\n#endif  // BTRSIM_VIRT_TILES_H_\n");
    }

    // btrsim_tasks.h: the prototypes used to sit inline at the top of btrsim_main.cpp, which
    // left a hand-written harness to REPEAT them by hand - and a repeated prototype goes
    // stale silently when a compiler change moves a task's arity (C++ mangles the
    // argument list into the symbol, so the failure is a link error at best). One
    // generated header, includable from both btrsim_main.cpp and any harness (the
    // generated makefile compiles from the output directory and passes -I. exactly so a
    // harness's own '#include "btrsim_tasks.h"' resolves), keeps one authoritative copy.
    void emitTasksHeader(const std::vector<BtrSimTaskVertex*>& ordered) {
        V3OutCFile hf{v3Global.opt.makeDir() + "/btrsim_tasks.h"};
        hf.putsHeader();
        hf.puts("// DESCRIPTION: Verilator output: ButterSim task prototypes\n");
        hf.puts("//\n");
        hf.puts("// Generated alongside btrsim_main.cpp; included by it and by any hand-written\n");
        hf.puts("// harness that pushes into or defines (SINK) these tasks. Each prototype's\n");
        hf.puts("// comment carries the tile, depth and complete parent mask a push_args call\n");
        hf.puts("// into that task needs (compile-time template arguments, not runtime-\n");
        hf.puts("// discoverable).\n");
        hf.puts("#ifndef BTRSIM_TASKS_H_\n");
        hf.puts("#define BTRSIM_TASKS_H_\n\n");
        hf.puts("#include <cstdint>\n");
        // For the parent-bit macros shared with btrsim_runtime.h and btrsim_hw.h, plus the
        // target-specific leaf tile header (btrsim_virt_tiles.h for simulation, btrsim_phy_tiles.h
        // for hardware firmware).
        hf.puts("#include \"btrsim_proto.h\"\n");
        hf.puts("#ifdef BTRSIM_SIM\n");
        hf.puts("#include \"btrsim_virt_tiles.h\"\n");
        hf.puts("#else\n");
        hf.puts("#include \"btrsim_phy_tiles.h\"\n");
        hf.puts("#endif\n\n");
        // Timestamp type: matches the guarded block carried by btrsim_runtime.h and btrsim_hw.h, so
        // this header stands alone whichever of the two a translation unit pairs it
        // with. The generated makefile's btrsim_main recipe injects the matching
        // -DBTRSIM_TS_TYPE (from --btrsim-ts-width), and a mismatched unit fails at link
        // time since btrsim_ts_t is in every task's mangled signature.
        hf.puts("// Timestamp type, selected by verilator's --btrsim-ts-width (32/64);\n");
        hf.puts("// the generated makefile injects the matching -DBTRSIM_TS_TYPE.\n");
        hf.puts("#ifndef BTRSIM_TS_TYPE\n");
        hf.puts("#define BTRSIM_TS_TYPE " + v3Global.opt.btrsimTsTypeName() + "\n");
        hf.puts("#endif\n");
        hf.puts("typedef BTRSIM_TS_TYPE btrsim_ts_t;\n");
        hf.puts("typedef uint64_t __attribute__((__may_alias__)) btrsim_alias_u64_t;\n\n");
        // Defined in btrsim_main.cpp with external linkage so sharded worker translation
        // units (fw/tools/shard_btrsim_tasks.py) and RefSim harnesses can resolve every
        // tile's .bss scratchpad/array storage directly.
        bool emittedMem = false;
        for (const auto& tileSize : computeTileMemSizes(m_graph)) {
            if (tileSize.second <= 0) continue;
            const int alignedWords = (tileSize.second + 7) & ~7;
            hf.puts("alignas(64) extern uint64_t " + btrsimTileMemArrayName(tileSize.first) + "["
                    + cvtToStr(alignedWords) + "];\n");
            emittedMem = true;
        }
        if (emittedMem) hf.puts("\n");
        for (const BtrSimTaskVertex* const vtxp : ordered) {
            const auto it = m_funcNames.find(vtxp);
            if (it == m_funcNames.end()) continue;
            const auto idIt = m_taskIds.find(vtxp);
            UASSERT_OBJ(idIt != m_taskIds.end(), vtxp,
                        "ButterSim backend: named vertex has no dense task id");
            hf.puts(forwardDeclText(vtxp, it->second, idIt->second));
        }

        // --- Dense task ids (Direct-Wire Dataflow Contract) ---------------------------------
        //
        // Under the Direct-Wire 2-flit packet format (FLIT 0: HDR_ROUTE, FLIT 1: HDR_EXEC),
        // routing destination (dest_tile), dependency mask (parents_mask), and execution
        // entry point (fn_ptr) travel directly on the wire. The dense 16-bit task_tag
        // (FLIT 0[51:36]) provides a linker-independent logical node ID (0 .. kNumTasks-1)
        // for Sink FIFO demux, deterministic AQ min-heap tie-breaking ({eff_ts, pass, task_tag}),
        // Merge Unit CAM multi-parent rendezvous matching ({ts, task_tag}), and telemetry.
        hf.puts("\n// ---------------------------------------------------------------------\n");
        hf.puts("// Dense task tags & Direct-Wire compile-time traits (btrsim_task_id::Of<&f>).\n");
        hf.puts("// Consumed by push_args in both btrsim_runtime.h (simulation) and btrsim_hw.h\n");
        hf.puts("// (hardware) to pack FLIT 0 (HDR_ROUTE) and FLIT 1 (HDR_EXEC) directly.\n");
        hf.puts("// ---------------------------------------------------------------------\n");
        hf.puts("namespace btrsim_task_id {\n");
        hf.puts("template <auto TaskFuncPtr> struct Of;\n");
        size_t numTasks = 0;
        for (const BtrSimTaskVertex* const vtxp : ordered) {
            if (m_funcNames.count(vtxp)) ++numTasks;
        }
        hf.puts("inline constexpr uint32_t kNumTasks = " + cvtToStr(numTasks) + ";\n");
        hf.puts("static_assert(kNumTasks <= (1U << btrsim_isa::kTagW),\n");
        hf.puts("              \"ButterSim: task count exceeds wire task_tag width (16 bits)\");\n\n");
        for (const BtrSimTaskVertex* const vtxp : ordered) {
            const auto it = m_funcNames.find(vtxp);
            if (it == m_funcNames.end()) continue;
            hf.puts("template <> struct Of<&" + it->second + "> {"
                    + " static constexpr uint16_t value = " + cvtToStr(m_taskIds.at(vtxp)) + ";"
                    + " static constexpr uint8_t dest_tile = "
                    + btrsimTileConstName(vtxp->tileId()) + ";"
                    + " static constexpr uint8_t parents_mask = "
                    + cvtToStr(static_cast<int>(btrsimParentsMaskValue(vtxp))) + ";"
                    + " static constexpr bool is_sink = "
                    + (vtxp->isSink() ? "true" : "false") + "; };\n");
        }

        hf.puts("}  // namespace btrsim_task_id\n");

        hf.puts("\nint btrsim_setup();  // Called by a hand-written main() - see btrsim_main.cpp\n");
        hf.puts("#ifdef BTRSIM_SIM\n");
        hf.puts("// Simulation-only debug facility - see its definition in btrsim_main.cpp.\n");
        hf.puts("void btrsim_register_task_names();\n");
        hf.puts("#endif\n");

        hf.puts("\n#endif  // BTRSIM_TASKS_H_\n");
    }

    struct ExternEdgeRef {
        const BtrSimTaskEdge* edgep = nullptr;
        IoPortShape ps;
        string baseExpr;
    };

    struct IoSinkInfo {
        const BtrSimTaskVertex* vtxp = nullptr;
        string funcName;
        uint16_t tid = 0;
        IoPortShape ps;
        uint16_t arrivalOffset = 0;
        int numWords = 0;
        int slotWord[5] = {0, 0, 0, 0, 0};
        bool hasBootstrap = false;
        bool isActive = true;
    };

    static void emitPortStructField(V3OutCFile& f, const IoPortShape& ps) {
        if (!ps.isUnpacked && ps.wordsPerElem == 1) {
            f.puts("    uint64_t " + ps.name + " = 0;\n");
        } else if (!ps.isUnpacked && ps.wordsPerElem > 1) {
            f.puts("    uint64_t " + ps.name + "[" + cvtToStr(ps.wordsPerElem) + "]{};\n");
        } else if (ps.isUnpacked && ps.wordsPerElem == 1) {
            f.puts("    uint64_t " + ps.name + "[" + cvtToStr(ps.numElems) + "]{};\n");
        } else {
            f.puts("    uint64_t " + ps.name + "[" + cvtToStr(ps.numElems) + "]["
                   + cvtToStr(ps.wordsPerElem) + "]{};\n");
        }
    }

    void emitPushCallsForEdges(V3OutCFile& f, const std::vector<BtrSimTaskVertex*>& ordered,
                               const std::vector<ExternEdgeRef>& refs) {
        if (refs.empty()) return;
        f.puts("    const btrsim_ts_t base_ts = static_cast<btrsim_ts_t>(cycle) * kP;\n");
        for (const BtrSimTaskVertex* const targetp : ordered) {
            const auto nameIt = m_funcNames.find(targetp);
            if (nameIt == m_funcNames.end()) continue;
            std::vector<ExternEdgeRef> dataRefs;
            std::vector<ExternEdgeRef> syncRefs;
            for (const ExternEdgeRef& r : refs) {
                if (r.edgep->top()->as<BtrSimTaskVertex>() != targetp) continue;
                if (r.edgep->argSlotCount() > 0) {
                    dataRefs.push_back(r);
                } else {
                    syncRefs.push_back(r);
                }
            }
            if (!dataRefs.empty() || !syncRefs.empty()) {
                std::sort(dataRefs.begin(), dataRefs.end(),
                          [](const ExternEdgeRef& a, const ExternEdgeRef& b) {
                              return a.edgep->argSlot() < b.edgep->argSlot();
                          });
                string bits;
                std::map<int, string> valOfLowBit;
                for (size_t i = 0; i < dataRefs.size(); ++i) {
                    if (!bits.empty()) bits += "|";
                    bits += btrsimParentBitsText(dataRefs[i].edgep);
                    const std::vector<int> woffs = edgeWordOffsets(dataRefs[i].edgep);
                    for (size_t k = 0; k < woffs.size(); ++k) {
                        valOfLowBit[dataRefs[i].edgep->argSlot() + static_cast<int>(k)]
                            = formatPortWordExpr(dataRefs[i].ps, dataRefs[i].baseExpr, woffs[k]);
                    }
                }
                for (size_t i = 0; i < syncRefs.size(); ++i) {
                    if (!bits.empty()) bits += "|";
                    bits += btrsimParentBitsText(syncRefs[i].edgep);
                    const int pbit = syncRefs[i].edgep->parentBit();
                    if (!dataRefs.empty() && pbit >= 0 && pbit < 5) {
                        valOfLowBit[pbit] = "0ULL";
                    }
                }
                std::ostringstream line;
                line << "    push_args<&" << nameIt->second << ", " << bits << ", "
                     << btrsimTileConstName(targetp->tileId()) << ", " << parentsMaskText(targetp)
                     << ">(base_ts + " << targetp->depth();
                for (const auto& kv : valOfLowBit) line << ", " << kv.second;
                line << ");\n";
                f.puts(line.str());
            }
        }
    }

    void collectIoPortsAndSinks(const std::vector<BtrSimTaskVertex*>& ordered,
                                std::vector<IoPortShape>& inputPorts,
                                std::vector<IoPortShape>& outputPorts,
                                std::vector<IoSinkInfo>& sinks) {
        std::unordered_set<const AstVar*> hasExtern;
        std::unordered_set<const AstVar*> seenIn;
        std::unordered_set<const AstVar*> seenOut;
        for (const BtrSimTaskVertex* const vtxp : ordered) {
            if (vtxp->isExtern() && vtxp->externVarp()) hasExtern.insert(vtxp->externVarp());
        }
        v3Global.rootp()->foreach([&](const AstVar* varp) {
            if (!varp->isPrimaryIO()) return;
            if (!varp->isWritable()) {
                if (!hasExtern.count(varp)
                    && (varp->isPrimaryClock() || varp->prettyName() == "clk"
                        || varp->prettyName() == "clk_n")) {
                    return;
                }
                if (seenIn.insert(varp).second) inputPorts.push_back(classifyIoPort(varp));
            } else {
                if (seenOut.insert(varp).second) outputPorts.push_back(classifyIoPort(varp));
            }
        });
        for (const BtrSimTaskVertex* const vtxp : ordered) {
            if (vtxp->isExtern() && vtxp->externVarp()
                && seenIn.insert(vtxp->externVarp()).second) {
                inputPorts.push_back(classifyIoPort(vtxp->externVarp()));
            }
            if (vtxp->isSink() && vtxp->sinkVarp() && seenOut.insert(vtxp->sinkVarp()).second) {
                outputPorts.push_back(classifyIoPort(vtxp->sinkVarp()));
            }
        }
        std::sort(inputPorts.begin(), inputPorts.end(),
                  [](const IoPortShape& a, const IoPortShape& b) { return a.name < b.name; });
        std::sort(outputPorts.begin(), outputPorts.end(),
                  [](const IoPortShape& a, const IoPortShape& b) { return a.name < b.name; });

        for (const BtrSimTaskVertex* const vtxp : ordered) {
            if (!vtxp->isSink() || !vtxp->sinkVarp()) continue;
            const auto nameIt = m_funcNames.find(vtxp);
            const auto idIt = m_taskIds.find(vtxp);
            if (nameIt == m_funcNames.end() || idIt == m_taskIds.end()) continue;
            IoSinkInfo info;
            info.vtxp = vtxp;
            info.funcName = nameIt->second;
            info.tid = static_cast<uint16_t>(idIt->second);
            info.ps = classifyIoPort(vtxp->sinkVarp());
            info.arrivalOffset = static_cast<uint16_t>(vtxp->depth());
            info.numWords = computeMaxDirectSlot(vtxp);
            info.isActive = false;
            for (const V3GraphEdge& edge : vtxp->inEdges()) {
                const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
                if (dedgep->needsBootstrap()) info.hasBootstrap = true;
                const BtrSimTaskVertex* const prodp = dedgep->fromp()->as<BtrSimTaskVertex>();
                if (prodp->isExtern() || numParentsOf(prodp) > 0) info.isActive = true;
                if (dedgep->argSlotCount() > 0) {
                    const std::vector<int> woffs = edgeWordOffsets(dedgep);
                    for (int i = 0; i < dedgep->argSlotCount(); ++i) {
                        const int slot = dedgep->argSlot() + i;
                        if (slot >= 0 && slot < 5 && i < static_cast<int>(woffs.size())) {
                            info.slotWord[slot] = woffs[i];
                        }
                    }
                }
            }
            sinks.push_back(info);
        }
    }

    void emitIoInputsSection(V3OutCFile& iof, const std::vector<BtrSimTaskVertex*>& ordered,
                             const std::vector<IoPortShape>& inputPorts,
                             const std::vector<IoPortShape>& outputPorts,
                             const std::vector<IoSinkInfo>& sinks) {
        uint64_t allMask = 0ULL;
        uint64_t activeMask = 0ULL;
        std::unordered_map<const AstVar*, uint64_t> portMaskOf;
        for (size_t idx = 0; idx < sinks.size() && idx < 64; ++idx) {
            const uint64_t bit = (1ULL << idx);
            allMask |= bit;
            if (sinks[idx].isActive) activeMask |= bit;
            portMaskOf[sinks[idx].ps.varp] |= bit;
        }
        iof.puts("inline constexpr uint32_t kP = " + cvtToStr(m_depthP) + "U;\n");
        iof.puts("inline constexpr uint32_t kNumWorkerTiles = "
                 + cvtToStr(v3Global.opt.btrsimWorkerTiles()) + "U;\n");
        iof.puts("inline constexpr uint32_t kNumMemoryTiles = "
                 + cvtToStr(v3Global.opt.btrsimMemoryTiles()) + "U;\n");
        iof.puts("inline constexpr uint32_t kNumInputs = " + cvtToStr(inputPorts.size()) + "U;\n");
        iof.puts("inline constexpr uint32_t kNumOutputs = " + cvtToStr(outputPorts.size())
                 + "U;\n");
        iof.puts("inline constexpr uint32_t kNumSinks = " + cvtToStr(sinks.size()) + "U;\n");
        iof.puts("inline constexpr uint64_t kAllSinksMask = " + cvtToStr(allMask) + "ULL;\n");
        iof.puts("inline constexpr uint64_t kActiveSinksMask = " + cvtToStr(activeMask)
                 + "ULL;\n\n");

        for (const IoPortShape& ps : outputPorts) {
            const uint64_t pm = portMaskOf[ps.varp];
            iof.puts("inline constexpr uint64_t kPortMask_" + ps.name + " = " + cvtToStr(pm)
                     + "ULL;\n");
            int subIdx = 0;
            for (const IoSinkInfo& s : sinks) {
                if (s.ps.varp != ps.varp) continue;
                if (subIdx == 0) {
                    iof.puts("inline constexpr uint16_t kTid_" + ps.name + " = " + cvtToStr(s.tid)
                             + "U;\n");
                }
                iof.puts("inline constexpr uint16_t kTid_" + ps.name + "_" + cvtToStr(subIdx)
                         + " = " + cvtToStr(s.tid) + "U;\n");
                ++subIdx;
            }
        }

        iof.puts("\nstruct Inputs {\n");
        for (const IoPortShape& ps : inputPorts) emitPortStructField(iof, ps);
        iof.puts("};\n\nstruct Outputs {\n");
        for (const IoPortShape& ps : outputPorts) emitPortStructField(iof, ps);
        iof.puts("};\n\ninline uint32_t bootstrap() {\n");
        iof.puts("#if defined(__riscv) && !defined(BTRSIM_SIM)\n");
        iof.puts("    register uint32_t a0 asm(\"a0\");\n");
        iof.puts("    asm volatile(\"call _Z12btrsim_setupv\"\n");
        iof.puts("                 : \"=r\"(a0)\n");
        iof.puts("                 :\n");
        iof.puts("                 : \"ra\", \"t0\", \"t1\", \"t2\", \"t3\", \"t4\", \"t5\", \"t6\",\n");
        iof.puts("                   \"a1\", \"a2\", \"a3\", \"a4\", \"a5\", \"a6\", \"a7\",\n");
        iof.puts("                   \"s0\", \"s1\", \"s2\", \"s3\", \"s4\", \"s5\", \"s6\", \"s7\","
                 " \"s8\", \"s9\", \"s10\", \"s11\", \"memory\");\n");
        iof.puts("    return a0;\n");
        iof.puts("#else\n");
        iof.puts("    return static_cast<uint32_t>(btrsim_setup());\n");
        iof.puts("#endif\n}\n\n");

        std::vector<ExternEdgeRef> allRefs;
        for (const IoPortShape& ps : inputPorts) {
            std::vector<ExternEdgeRef> portRefs;
            for (const BtrSimTaskVertex* const vtxp : ordered) {
                if (!vtxp->isExtern() || vtxp->externVarp() != ps.varp) continue;
                for (const V3GraphEdge& edge : vtxp->outEdges()) {
                    const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
                    portRefs.push_back(ExternEdgeRef{dedgep, ps, "v"});
                    allRefs.push_back(ExternEdgeRef{dedgep, ps, "in." + ps.name});
                }
            }
            if (!ps.isUnpacked && ps.wordsPerElem == 1) {
                iof.puts("inline void push_" + ps.name + "(uint32_t cycle, uint64_t v) {\n");
            } else if ((!ps.isUnpacked && ps.wordsPerElem > 1)
                       || (ps.isUnpacked && ps.wordsPerElem == 1)) {
                iof.puts("inline void push_" + ps.name
                         + "(uint32_t cycle, const uint64_t* v) {\n");
            } else {
                iof.puts("inline void push_" + ps.name + "(uint32_t cycle, const uint64_t (*v)["
                         + cvtToStr(ps.wordsPerElem) + "]) {\n");
            }
            iof.puts("    (void)cycle; (void)v;\n");
            emitPushCallsForEdges(iof, ordered, portRefs);
            iof.puts("}\n\n");
        }
        iof.puts("inline void push_inputs(uint32_t cycle, const Inputs& in) {\n");
        iof.puts("    (void)cycle; (void)in;\n");
        emitPushCallsForEdges(iof, ordered, allRefs);
        iof.puts("}\n\n");
    }

    void emitIoSinkDecodeAndRingSection(V3OutCFile& iof, const std::vector<IoSinkInfo>& sinks) {
        iof.puts("struct SinkMeta {\n");
        iof.puts("    uint16_t tid;\n    uint16_t arrival_offset;\n    uint8_t num_words;\n");
        iof.puts("    bool has_bootstrap;\n    bool is_active;\n};\n\n");
        iof.puts("inline constexpr SinkMeta kSinkTable["
                 + cvtToStr(std::max<size_t>(1, sinks.size())) + "] = {\n");
        if (sinks.empty()) {
            iof.puts("    {0U, 0U, 0U, false, false}\n");
        } else {
            for (const IoSinkInfo& s : sinks) {
                iof.puts("    {" + cvtToStr(s.tid) + "U, " + cvtToStr(s.arrivalOffset) + "U, "
                         + cvtToStr(s.numWords) + "U, " + (s.hasBootstrap ? "true" : "false")
                         + ", " + (s.isActive ? "true" : "false") + "},\n");
            }
        }
        iof.puts("};\n\n");
        iof.puts("inline constexpr int find_sink_idx(uint16_t tid) {\n");
        iof.puts("    switch (tid) {\n");
        for (size_t idx = 0; idx < sinks.size(); ++idx) {
            iof.puts("    case " + cvtToStr(sinks[idx].tid) + "U: return " + cvtToStr(idx)
                     + ";\n");
        }
        iof.puts("    default: return -1;\n    }\n}\n\n");

        iof.puts("inline constexpr bool decode_sink_ts(size_t idx, btrsim_ts_t ts, uint32_t* cycle,"
                 " int32_t* round = nullptr) {\n");
        iof.puts("    if (idx >= kNumSinks) return false;\n");
        iof.puts("    const uint32_t c = static_cast<uint32_t>(ts) / kP;\n");
        iof.puts("    if (cycle) *cycle = c;\n");
        iof.puts("    if (round) *round = kSinkTable[idx].has_bootstrap ? (static_cast<int32_t>(c)"
                 " - 1) : static_cast<int32_t>(c);\n");
        iof.puts("    return !kSinkTable[idx].has_bootstrap || (c > 0U);\n}\n\n");

        iof.puts("inline void apply_sink_idx(int idx, Outputs& out, uint64_t r0 = 0,"
                 " uint64_t r1 = 0, uint64_t r2 = 0, uint64_t r3 = 0, uint64_t r4 = 0) {\n");
        iof.puts("    (void)out; (void)r0; (void)r1; (void)r2; (void)r3; (void)r4;\n");
        iof.puts("    switch (idx) {\n");
        for (size_t idx = 0; idx < sinks.size(); ++idx) {
            const IoSinkInfo& s = sinks[idx];
            iof.puts("    case " + cvtToStr(idx) + ": {\n");
            for (int slot = 0; slot < s.numWords && slot < 5; ++slot) {
                const string lhs = formatPortWordExpr(s.ps, "out." + s.ps.name, s.slotWord[slot]);
                iof.puts("        " + lhs + " = r" + cvtToStr(slot) + ";\n");
            }
            iof.puts("        break;\n    }\n");
        }
        iof.puts("    default: break;\n    }\n}\n\n");

        iof.puts("inline bool apply_sink(uint16_t tid, btrsim_ts_t ts, Outputs& out, uint32_t*"
                 " cycle = nullptr, uint64_t r0 = 0, uint64_t r1 = 0, uint64_t r2 = 0,"
                 " uint64_t r3 = 0, uint64_t r4 = 0) {\n");
        iof.puts("    const int idx = find_sink_idx(tid);\n    if (idx < 0) return false;\n");
        iof.puts("    decode_sink_ts(static_cast<size_t>(idx), ts, cycle);\n");
        iof.puts("    apply_sink_idx(idx, out, r0, r1, r2, r3, r4);\n    return true;\n}\n\n");

        iof.puts("template <size_t WindowSize = 64>\nclass HwSinkRing {\npublic:\n");
        iof.puts("    struct Slot { uint32_t cycle = 0xFFFFFFFFU; uint64_t seen_mask = 0ULL;"
                 " bool processed = false; Outputs out{}; };\n");
        iof.puts("    void reset() { for (size_t i = 0; i < WindowSize; ++i) m_slots[i] = Slot{};"
                 " }\n");
        iof.puts("    bool record(uint16_t tid, uint32_t ts, uint64_t val, uint32_t* out_cycle ="
                 " nullptr) {\n");
        iof.puts("        const int idx = find_sink_idx(tid); if (idx < 0) return false;\n");
        iof.puts("        const uint32_t c = ts / kP; if (out_cycle) *out_cycle = c;\n");
        iof.puts("        Slot& s = slot_for(c); apply_sink_idx(idx, s.out, val);\n");
        iof.puts("        if (idx < 64) s.seen_mask |= (1ULL << idx);\n");
        iof.puts("        return (s.seen_mask & kActiveSinksMask) == kActiveSinksMask;\n    }\n");
        iof.puts("    bool is_cycle_ready(uint32_t c, uint64_t req = kActiveSinksMask) const {\n");
        iof.puts("        const Slot& s = m_slots[c & (WindowSize - 1)];\n");
        iof.puts("        return s.cycle == c && !s.processed && (s.seen_mask & req) == req;\n"
                 "    }\n");
        iof.puts("    uint64_t seen_mask(uint32_t c) const { const Slot& s = m_slots[c &"
                 " (WindowSize - 1)]; return (s.cycle == c) ? s.seen_mask : 0ULL; }\n");
        iof.puts("    const Outputs& cycle_outputs(uint32_t c) const { return m_slots[c &"
                 " (WindowSize - 1)].out; }\n");
        iof.puts("    void mark_processed(uint32_t c) { Slot& s = m_slots[c & (WindowSize - 1)];"
                 " if (s.cycle == c) s.processed = true; }\n");
        iof.puts("private:\n    Slot& slot_for(uint32_t c) { Slot& s = m_slots[c & (WindowSize -"
                 " 1)]; if (s.cycle != c) { s.cycle = c; s.seen_mask = 0ULL; s.processed = false;"
                 " } return s; }\n");
        iof.puts("    Slot m_slots[WindowSize]{};\n};\n\n");
    }

    static string portCbTypeText(const IoPortShape& ps) {
        if (!ps.isUnpacked && ps.wordsPerElem == 1) {
            return "std::function<void(uint32_t, uint64_t)>";
        }
        if ((!ps.isUnpacked && ps.wordsPerElem > 1) || (ps.isUnpacked && ps.wordsPerElem == 1)) {
            return "std::function<void(uint32_t, const uint64_t*)>";
        }
        return "std::function<void(uint32_t, const uint64_t (*)[" + cvtToStr(ps.wordsPerElem)
               + "])>";
    }

    void emitIoSimCollectorSection(V3OutCFile& iof, const std::vector<IoPortShape>& outputPorts,
                                   const std::vector<IoSinkInfo>& sinks) {
        iof.puts("#ifdef BTRSIM_SIM\n");
        iof.puts("class SimCollector {\npublic:\n");
        iof.puts("    using CycleCb = std::function<void(uint32_t, const Outputs&)>;\n");
        iof.puts("    struct MaskWatch { uint64_t mask = 0ULL; CycleCb cb; };\n");
        iof.puts("    struct State { Outputs out{}; uint64_t seen_mask = 0ULL;"
                 " uint64_t fired_watches = 0ULL; bool fired_all = false; };\n");
        iof.puts("    static SimCollector& instance() { static SimCollector inst; return inst; }\n");
        iof.puts("    void reset() { std::lock_guard<std::recursive_mutex> lk(m_mtx); m_cycles.clear();"
                 " m_rounds.clear(); m_cycle_watches.clear(); m_round_watches.clear();"
                 " m_on_cycle = nullptr; m_on_round = nullptr;\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("        m_on_" + ps.name + " = nullptr;\n");
        }
        iof.puts("    }\n");
        iof.puts("    void on_cycle(CycleCb cb) { std::lock_guard<std::recursive_mutex> lk(m_mtx);"
                 " m_on_cycle = std::move(cb); }\n");
        iof.puts("    void on_round(CycleCb cb) { std::lock_guard<std::recursive_mutex> lk(m_mtx);"
                 " m_on_round = std::move(cb); }\n");
        iof.puts("    void on_ports(uint64_t mask, CycleCb cb) { std::lock_guard<std::recursive_mutex>"
                 " lk(m_mtx); m_cycle_watches.push_back(MaskWatch{mask, std::move(cb)}); }\n");
        iof.puts("    void on_round_ports(uint64_t mask, CycleCb cb) { std::lock_guard<std::recursive_mutex>"
                 " lk(m_mtx); m_round_watches.push_back(MaskWatch{mask, std::move(cb)}); }\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("    void on_" + ps.name + "(" + portCbTypeText(ps)
                     + " cb) { std::lock_guard<std::recursive_mutex> lk(m_mtx); m_on_" + ps.name
                     + " = std::move(cb); }\n");
        }
        iof.puts("    Outputs cycle_outputs(uint32_t c) const { std::lock_guard<std::recursive_mutex>"
                 " lk(m_mtx); auto it = m_cycles.find(c); return (it != m_cycles.end()) ?"
                 " it->second.out : Outputs{}; }\n");
        iof.puts("    Outputs round_outputs(uint32_t r) const { std::lock_guard<std::recursive_mutex>"
                 " lk(m_mtx); auto it = m_rounds.find(r); return (it != m_rounds.end()) ?"
                 " it->second.out : Outputs{}; }\n");
        iof.puts("    bool has_cycle_outputs(uint32_t c, uint64_t req = kActiveSinksMask) const {"
                 " std::lock_guard<std::recursive_mutex> lk(m_mtx); auto it = m_cycles.find(c);"
                 " return (it != m_cycles.end()) && ((it->second.seen_mask & req) == req); }\n");
        iof.puts("    bool has_round_outputs(uint32_t r, uint64_t req = kActiveSinksMask) const {"
                 " std::lock_guard<std::recursive_mutex> lk(m_mtx); auto it = m_rounds.find(r);"
                 " return (it != m_rounds.end()) && ((it->second.seen_mask & req) == req); }\n");

        iof.puts("    void record_sink(size_t idx, btrsim_ts_t ts, uint64_t r0 = 0, uint64_t r1 = 0,"
                 " uint64_t r2 = 0, uint64_t r3 = 0, uint64_t r4 = 0) {\n");
        iof.puts("        uint32_t c = 0; int32_t r = -1;\n");
        iof.puts("        decode_sink_ts(idx, ts, &c, &r);\n");
        iof.puts("        const uint64_t bit = (idx < 64) ? (1ULL << idx) : 0ULL;\n");
        iof.puts("        CycleCb fire_cyc = nullptr, fire_rnd = nullptr;\n");
        iof.puts("        std::vector<CycleCb> fire_c_watches, fire_r_watches;\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("        " + portCbTypeText(ps) + " fire_port_" + ps.name + " = nullptr;\n");
        }
        iof.puts("        Outputs c_snap{}, r_snap{};\n");
        iof.puts("        std::lock_guard<std::recursive_mutex> lk(m_mtx);\n");
        iof.puts("        {\n");
        iof.puts("            State& cs = m_cycles[c];\n");
        iof.puts("            if (cs.seen_mask & bit) return;\n");
        iof.puts("            const uint64_t prev_c = cs.seen_mask;\n            (void)prev_c;\n");
        iof.puts("            apply_sink_idx(static_cast<int>(idx), cs.out, r0, r1, r2, r3, r4);\n");
        iof.puts("            cs.seen_mask |= bit;\n            c_snap = cs.out;\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("            if (kPortMask_" + ps.name + " != 0ULL && (prev_c & kPortMask_"
                     + ps.name + ") != kPortMask_" + ps.name + " && (cs.seen_mask & kPortMask_"
                     + ps.name + ") == kPortMask_" + ps.name + ") fire_port_" + ps.name
                     + " = m_on_" + ps.name + ";\n");
        }
        iof.puts("            for (size_t w = 0; w < m_cycle_watches.size() && w < 64; ++w) {\n");
        iof.puts("                const uint64_t wm = m_cycle_watches[w].mask;\n");
        iof.puts("                if (wm != 0ULL && !(cs.fired_watches & (1ULL << w)) &&"
                 " (cs.seen_mask & wm) == wm) { cs.fired_watches |= (1ULL << w);"
                 " if (m_cycle_watches[w].cb) fire_c_watches.push_back(m_cycle_watches[w].cb);"
                 " }\n            }\n");
        iof.puts("            if (!cs.fired_all && kActiveSinksMask != 0ULL && (cs.seen_mask &"
                 " kActiveSinksMask) == kActiveSinksMask) { cs.fired_all = true; fire_cyc ="
                 " m_on_cycle; if (m_cycles.size() > 4096 && c > 2048) { for (auto it ="
                 " m_cycles.begin(); it != m_cycles.end(); ) { if (it->first + 2048 < c &&"
                 " it->second.fired_all) it = m_cycles.erase(it); else ++it; } } }\n");
        iof.puts("            if (r >= 0) {\n                const uint32_t ur ="
                 " static_cast<uint32_t>(r);\n                State& rs = m_rounds[ur];\n");
        iof.puts("                if (!(rs.seen_mask & bit)) {\n                    apply_sink_idx("
                 "static_cast<int>(idx), rs.out, r0, r1, r2, r3, r4);\n"
                 "                    rs.seen_mask |= bit;\n                    r_snap = rs.out;\n");
        iof.puts("                    for (size_t w = 0; w < m_round_watches.size() && w < 64;"
                 " ++w) {\n                        const uint64_t wm = m_round_watches[w].mask;\n");
        iof.puts("                        if (wm != 0ULL && !(rs.fired_watches & (1ULL << w)) &&"
                 " (rs.seen_mask & wm) == wm) { rs.fired_watches |= (1ULL << w);"
                 " if (m_round_watches[w].cb) fire_r_watches.push_back(m_round_watches[w].cb);"
                 " }\n                    }\n");
        iof.puts("                    if (!rs.fired_all && kActiveSinksMask != 0ULL &&"
                 " (rs.seen_mask & kActiveSinksMask) == kActiveSinksMask) { rs.fired_all = true;"
                 " fire_rnd = m_on_round; if (m_rounds.size() > 4096 && ur > 2048) { for (auto"
                 " it = m_rounds.begin(); it != m_rounds.end(); ) { if (it->first + 2048 < ur &&"
                 " it->second.fired_all) it = m_rounds.erase(it); else ++it; } } }\n");
        iof.puts("                }\n            }\n        }\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("        if (fire_port_" + ps.name + ") fire_port_" + ps.name + "(c, c_snap."
                     + ps.name + ");\n");
        }
        iof.puts("        for (const auto& cb : fire_c_watches) cb(c, c_snap);\n");
        iof.puts("        if (fire_cyc) fire_cyc(c, c_snap);\n");
        iof.puts("        if (r >= 0) {\n            const uint32_t ur = static_cast<uint32_t>(r);\n");
        iof.puts("            for (const auto& cb : fire_r_watches) cb(ur, r_snap);\n");
        iof.puts("            if (fire_rnd) fire_rnd(ur, r_snap);\n        }\n    }\n\n");
        iof.puts("private:\n    mutable std::recursive_mutex m_mtx;\n");
        iof.puts("    std::unordered_map<uint32_t, State> m_cycles;\n"
                 "    std::unordered_map<uint32_t, State> m_rounds;\n");
        iof.puts("    CycleCb m_on_cycle;\n    CycleCb m_on_round;\n");
        iof.puts("    std::vector<MaskWatch> m_cycle_watches;\n"
                 "    std::vector<MaskWatch> m_round_watches;\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("    " + portCbTypeText(ps) + " m_on_" + ps.name + ";\n");
        }
        iof.puts("};\n\n");
        iof.puts("inline void reset() { SimCollector::instance().reset(); }\n");
        iof.puts("inline void on_cycle(SimCollector::CycleCb cb) {"
                 " SimCollector::instance().on_cycle(std::move(cb)); }\n");
        iof.puts("inline void on_round(SimCollector::CycleCb cb) {"
                 " SimCollector::instance().on_round(std::move(cb)); }\n");
        iof.puts("inline void on_ports(uint64_t mask, SimCollector::CycleCb cb) {"
                 " SimCollector::instance().on_ports(mask, std::move(cb)); }\n");
        iof.puts("inline void on_round_ports(uint64_t mask, SimCollector::CycleCb cb) {"
                 " SimCollector::instance().on_round_ports(mask, std::move(cb)); }\n");
        for (const IoPortShape& ps : outputPorts) {
            iof.puts("inline void on_" + ps.name + "(" + portCbTypeText(ps)
                     + " cb) { SimCollector::instance().on_" + ps.name + "(std::move(cb)); }\n");
        }
        iof.puts("inline Outputs cycle_outputs(uint32_t c) { return"
                 " SimCollector::instance().cycle_outputs(c); }\n");
        iof.puts("inline Outputs round_outputs(uint32_t r) { return"
                 " SimCollector::instance().round_outputs(r); }\n");
        iof.puts("inline bool has_cycle_outputs(uint32_t c, uint64_t req = kActiveSinksMask) {"
                 " return SimCollector::instance().has_cycle_outputs(c, req); }\n");
        iof.puts("inline bool has_round_outputs(uint32_t r, uint64_t req = kActiveSinksMask) {"
                 " return SimCollector::instance().has_round_outputs(r, req); }\n");
        iof.puts("#endif  // BTRSIM_SIM\n\n}  // namespace btrsim_io\n\n");

        iof.puts("#ifdef BTRSIM_SIM\n");
        for (size_t idx = 0; idx < sinks.size(); ++idx) {
            const IoSinkInfo& s = sinks[idx];
            std::ostringstream sig, call;
            sig << "__attribute__((weak)) void " << s.funcName << "(btrsim_ts_t ts";
            call << "btrsim_io::SimCollector::instance().record_sink(" << idx << ", ts";
            for (int i = 0; i < s.numWords; ++i) {
                sig << ", uint64_t r" << i;
                call << ", r" << i;
            }
            sig << ") { " << call.str() << "); }\n";
            iof.puts(sig.str());
        }
        iof.puts("#endif  // BTRSIM_SIM\n");
    }

    void emitIoHeader(const std::vector<BtrSimTaskVertex*>& ordered) {
        V3OutCFile iof{v3Global.opt.makeDir() + "/btrsim_io.h"};
        iof.putsHeader();
        iof.puts("// DESCRIPTION: Verilator output: ButterSim I/O & Bootstrap API\n");
        iof.puts("#ifndef BTRSIM_IO_H_\n#define BTRSIM_IO_H_\n\n");
        iof.puts("#include <cstddef>\n#include <cstdint>\n#include \"btrsim_tasks.h\"\n\n");
        iof.puts("#ifdef BTRSIM_SIM\n#include \"btrsim_runtime.h\"\n#include <functional>\n"
                 "#include <mutex>\n#include <unordered_map>\n#include <vector>\n#else\n"
                 "#include \"btrsim_hw.h\"\n#endif\n\nnamespace btrsim_io {\n\n");
        std::vector<IoPortShape> inputPorts, outputPorts;
        std::vector<IoSinkInfo> sinks;
        collectIoPortsAndSinks(ordered, inputPorts, outputPorts, sinks);
        emitIoInputsSection(iof, ordered, inputPorts, outputPorts, sinks);
        emitIoSinkDecodeAndRingSection(iof, sinks);
        emitIoSimCollectorSection(iof, outputPorts, sinks);
        iof.puts("\n#endif  // BTRSIM_IO_H_\n");
    }

    // Algorithm 6 step 3/main(): every edge with needsBootstrap()==true (V3BtrSimPrioritize)
    // needs a dummy cycle-0 descriptor, since no real task exists at the negative
    // timestamp its source would otherwise need to have fired at. A WAR/sync edge's
    // dummy carries no data (NONE mask); a register-commit (or any other real-payload)
    // edge's dummy carries as many zero-valued words as its real mask expects - emitted
    // via push_args<...> from btrsim_setup() before BTRSIM_START().
    void emitBootstrap(std::ostringstream& out) {
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            BtrSimTaskVertex* const vtxp = vtx.as<BtrSimTaskVertex>();
            const auto nameIt = m_funcNames.find(vtxp);
            if (nameIt == m_funcNames.end()) continue;  // EXTERN - never a push_args target
            // A vertex with zero inbound edges (a real leaf statement whose own value
            // never actually depends on anything - e.g. one native word of a multi-arm
            // override that resolved to an unconditional constant across every arm
            // reachable, per synthesizeMultiArmOverride()'s own comment) has no edge for
            // the loop below to ever examine, so it would otherwise never receive a
            // bootstrap descriptor at all and simply never fire - confirmed a real,
            // reproducible deadlock this way on tests/cache/cache.v (a downstream FANIN
            // gather permanently short one contributor), not guessed: every *other*
            // push_args target this compiler emits reaches this function via at least
            // one real or WAR/cross-cycle inbound edge, so this is the one genuinely
            // edge-less case needsBootstrap()'s own per-edge design was never built to
            // cover. Emitted unconditionally, with no payload (NONE) - there is no data
            // to send, only a firing to trigger. Its ParentsMask is NONE too, which is now
            // all it takes: expected == received == 0 on the first descriptor, so it
            // dispatches with no special case in the runtime (the old parent COUNT needed
            // one, since its countdown underflowed at zero).
            if (numParentsOf(vtxp) == 0) {
                out << "push_args<&" << nameIt->second << ", NONE, "
                    << btrsimTileConstName(vtxp->tileId()) << ", NONE>(" << vtxp->depth()
                    << ");\n";
                continue;
            }
            // The bootstrap must deliver the SAME parent bit(s) the real producers would,
            // not a generic no-payload nudge: under mask completion a descriptor that sets
            // no bit satisfies nothing, so a payload-free edge's cycle-0 stand-in has to
            // carry that edge's own SYNC_* bit or its consumer waits forever.
            //
            // One vertex's bootstrap edges all share the same target, tile, timestamp
            // (its own depth) and complete parent mask, so they merge into ONE descriptor
            // - the merge unit ORs delivered bits either way, and one send costs one
            // descriptor where N used to. The value count is dictated by push_args'
            // unpack loop, which consumes one value per set bit in the mask's LOW FIVE
            // bits (ARG0..ARG4's positions): a data slot's zero AND an aliased sync bit's
            // placeholder both count (SYNC_WAR3..7/SYNC_RAW3..7 alias bits 4..0 - see
            // btrsim_runtime.h), while a sync bit in bits 5..7 carries nothing.
            std::vector<string> bitTexts;
            int lowBitValueCount = 0;
            for (V3GraphEdge& edge : vtxp->inEdges()) {
                const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
                if (!dedgep->needsBootstrap()) continue;
                bitTexts.push_back(btrsimParentBitsText(dedgep));
                if (dedgep->argSlotCount() > 0) {
                    lowBitValueCount += dedgep->argSlotCount();
                } else if (dedgep->parentBit() >= 0 && dedgep->parentBit() < 5) {
                    lowBitValueCount += 1;
                }
            }
            if (bitTexts.empty()) continue;
            string bits = bitTexts.front();
            for (size_t i = 1; i < bitTexts.size(); ++i) bits += "|" + bitTexts[i];
            out << "push_args<&" << nameIt->second << ", " << bits << ", "
                << btrsimTileConstName(vtxp->tileId()) << ", " << parentsMaskText(vtxp) << ">("
                << vtxp->depth();
            for (int i = 0; i < lowBitValueCount; ++i) out << ", 0";
            out << ");\n";
        }
    }

    // Deliberately a callable helper, not a literal 'int main(...)' - confirmed
    // necessary, not just a style choice, via a real design gap found while first
    // testing this against even the simplest possible design (a single combinational
    // assign, no registers at all): a purely EXTERN/SINK-sourced design has *nothing*
    // in the generated program that would ever call its own entry task (EXTERN
    // vertices are placeholders with no generated body at all to call push_args from,
    // and needsBootstrap() only ever applies to a *real* graph edge, which an EXTERN
    // source, having none, never contributes) - the workload harness (runner.cpp using
    // btrsim_io.h on both RefSim and Tile 0's Big Core u_big, where stimulus + output
    // verification live outside compiler-generated worker tasks) supplies the per-cycle
    // primary-input push_args calls and owns main() / tm_big_workload(). Naming this
    // btrsim_setup() and leaving BTRSIM_START()/BTRSIM_WAIT() to the caller lets the
    // driver enqueue its own initial descriptors before starting the runtime.
    // Returns the cycle depth P (Algorithm 6) - callers need this to compute their own
    // per-cycle push_args timestamps (cycle N's tasks span [N*P, N*P+P-1]) for
    // whichever primary inputs they drive every cycle; exposed as a return value
    // rather than a separate global so a driver gets it from the same call it already
    // needs to make.
    void emitSetupFunc(const std::vector<BtrSimTaskVertex*>& ordered) {
        std::ostringstream out;
        // Task-name registration is a SIMULATION-ONLY debug facility (the names feed
        // RT_DEBUG/-DBTRSIM_TRACE_VALUES lines and the merge unit's own by-name
        // diagnostics) and it is the one thing that used to keep btrsim_setup() off real
        // hardware: btrsim::Runtime/std::string exist only in the btrsim_runtime.h
        // simulation target. Split into its own #ifdef'd function so btrsim_setup()'s
        // remaining body - cycle-0 bootstrap push_args plus returning P - is exactly
        // the hardware-meaningful part (the non-sim target supplies its own push_args
        // intrinsic via btrsim_hw.h).
        out << "\n#ifdef BTRSIM_SIM\n";
        out << "void btrsim_register_task_names() {\n";
        for (BtrSimTaskVertex* const vtxp : ordered) {
            const auto it = m_funcNames.find(vtxp);
            if (it == m_funcNames.end()) continue;
            // btrsim::task_entry<&f>(), never a cast of &f itself: the name table is keyed on
            // the same pointer descriptors carry, and that is the TaskEntry adapter's address
            // rather than the task's (see btrsim_runtime.h). Registering the raw task here
            // instead would compile and link, then leave every RT_DEBUG line unnamed.
            out << "btrsim::Runtime::get_instance().register_task_name(btrsim::task_entry<&"
                << it->second << ">(), \"" << it->second << "\");\n";
        }
        out << "}\n";
        out << "#endif  // BTRSIM_SIM\n";
        out << "\nint btrsim_setup() {\n";
        out << "#ifdef BTRSIM_SIM\n";
        out << "    btrsim_sim_init(BTRSIM_VIRT_TOTAL_TILES);\n";
        out << "    btrsim_register_task_names();\n";
        out << "#endif\n";
        emitBootstrap(out);
        out << "return " << m_depthP << ";\n";
        out << "}\n";
        puts(out.str());
    }

public:
    BtrSimMainEmitter(BtrSimTaskGraph& graph,
                    std::unordered_map<const BtrSimTaskVertex*, string> funcNames,
                    V3BtrSimDEmitTask::BtrSimTaskIdMap taskIds, uint32_t depthP)
        : m_graph{graph}
        , m_funcNames{std::move(funcNames)}
        , m_taskIds{std::move(taskIds)}
        , m_depthP{depthP} {
        m_modp = v3Global.rootp()->topModulep();

        openNewOutputSourceFile("btrsim_main", /*slow:*/ false, /*support:*/ false,
                                "ButterSim task-dataflow program");
        // Mutually exclusive on BTRSIM_SIM, never both in the same translation unit.
        // BTRSIM_SIM (set by default in emitBtrSimMakefile()'s CXXFLAGS below) selects the
        // host RefSim runtime: verilated.h defines CData/SData/IData/QData/VlWide<N> and
        // VL_DEBUG_IF/VL_DBG_MSGF macros required by generated task bodies, while
        // btrsim_runtime.h provides push_args and task dispatch.
        //
        // The #else branch targets RV64IMCB+Zicond bare-metal hardware/VP firmware via
        // btrsim_hw.h (which provides the freestanding Verilator type aliases and custom-0
        // BSM.ASET/TSET/PUSH/PUSHS/PUSHC intrinsics).
        //
        // btrsim_tasks.h MUST come first in both branches because it carries this compile's
        // --btrsim-ts-width as its '#ifndef BTRSIM_TS_TYPE' default ahead of any fallback
        // in btrsim_runtime.h / btrsim_hw.h.
        puts("#include \"btrsim_tasks.h\"\n");
        puts("#ifdef BTRSIM_SIM\n");
        puts("#include \"verilated.h\"\n");
        puts("#include \"btrsim_runtime.h\"\n");
        puts("#include <iostream>\n");
        puts("#else\n");
        puts("#include \"btrsim_hw.h\"\n");
        puts("#endif\n\n");

        // Deliberately non-static with 64B cache-line alignment: when stage_firmware_workspace.py
        // shards btrsim_main.cpp across multiple parallel RV64IMCB translation units (via
        // shard_btrsim_tasks.py) or links against a separate RefSim harness TU, every shard
        // accesses tile*_mem[] via the extern declarations in btrsim_tasks.h. Note that
        // primary-output SINK vertices themselves never read tile*_mem[] because
        // splitSinkOverflow() splits wide outputs into <=5-register SINK chunks delivered
        // purely in descriptor payload registers (drained from TM_SINK_BASE on hardware or
        // SINK callbacks in RefSim), while all worker scratchpad spills, DTT buffers, and
        // unpacked RTL arrays reside in these per-tile .bss arrays (mapped to dedicated
        // linker sections on RV64 hardware so each physical tile's L2 cache backs its own
        // local state without false sharing).
        for (const auto& tileSize : computeTileMemSizes(m_graph)) {
            if (tileSize.second <= 0) continue;
            const int alignedWords = (tileSize.second + 7) & ~7;
            puts("alignas(64) uint64_t " + btrsimTileMemArrayName(tileSize.first) + "["
                 + cvtToStr(alignedWords) + "];\n");
        }

        // Cycle depth P, so a task body can recover its own cycle number as 'ts / kBtrSimDepthP'.
        // Used by the cross-cycle memory relays' double buffering (V3BtrSimDEmitTask.cpp's
        // relayMemRef()), which needs the cycle's parity and has no other way to get it - a
        // timestamp alone does not say which cycle it belongs to.
        puts("const int kBtrSimDepthP = " + cvtToStr(m_depthP) + ";  // Algorithm 6 cycle depth\n");
        puts("\n");

        std::vector<BtrSimTaskVertex*> ordered;
        for (V3GraphVertex& vtx : m_graph.vertices()) ordered.push_back(vtx.as<BtrSimTaskVertex>());

        emitSetupFunc(ordered);

        std::vector<BtrSimTaskVertex*> emitOrder = ordered;
        std::stable_sort(emitOrder.begin(), emitOrder.end(),
                         [](const BtrSimTaskVertex* ap, const BtrSimTaskVertex* bp) {
                             return ap->tileId() < bp->tileId();
                         });

        for (BtrSimTaskVertex* const vtxp : emitOrder) {
            AstCFunc* const funcp = V3BtrSimDEmitTask::emitTask(m_graph, vtxp, m_funcNames, m_depthP);
            if (funcp) iterateConst(funcp);
        }

        closeOutputFile();
        emitVirtTilesHeader();
        emitTasksHeader(ordered);
        emitIoHeader(ordered);
    }
    ~BtrSimMainEmitter() override = default;
};

// Standalone build-glue: --btrsim's output is one self-contained btrsim_main.cpp linking
// directly against the shipped btrsim_runtime.cpp - deliberately not reusing V3EmitMk's
// own Makefile machinery (that's deeply tied to Verilator's normal multi-file
// VM_CLASSES/hierarchical-build model, a poor fit for a single translation unit with
// no AstNodeModule-driven file list at all), consistent with how V3EmitBtrSim.cpp
// already stands fully parallel to, not on top of, V3EmitC.cpp/V3EmitMk.cpp. No
// -lmetis: that dependency is compile-time-only for the Verilator binary itself (see
// src/Makefile_obj.in) and never appears in a generated program's own link line.
void emitBtrSimMakefile() {
    const string filename = v3Global.opt.makeDir() + "/" + v3Global.opt.prefix() + ".mk";
    V3OutMkFile of{filename};
    of.putsHeader();
    of.puts("# DESCRIPTION: Verilator output: ButterSim build makefile\n");
    of.puts("#\n");
    of.puts("# Run 'make -f " + v3Global.opt.prefix() + ".mk' to build the btrsim_main "
            "executable produced by --btrsim.\n");
    of.puts("#\n");
    of.puts("# btrsim_main.cpp has no main() of its own (see btrsim_setup() doc comment) -\n");
    of.puts("# override HARNESS= below with your driver (using btrsim_io.h to inject\n");
    of.puts("# EXTERN primary inputs and collect SINK primary outputs each cycle).\n\n");
    of.puts(("VERILATOR_ROOT := " + V3Options::getenvVERILATOR_ROOT() + "\n").c_str());
    of.puts("CXX := g++\n");
    // -DBTRSIM_SIM=1: this Makefile builds the host C++ RefSim target against
    // btrsim_runtime.cpp; RV64IMCB+Zicond hardware/VP firmware builds compile the same
    // generated btrsim_main.cpp + headers via fw/tools/stage_firmware_workspace.py
    // without -DBTRSIM_SIM (selecting btrsim_hw.h).
    of.puts("CXXFLAGS := -std=c++17 -O2 -pthread -DBTRSIM_SIM=1\n");
    // EXTRA_CXXFLAGS: appended, never replacing. CXXFLAGS above is routinely overridden
    // wholesale (the regression runner and every by-hand build do), and a caller that only
    // wants to ADD one -D had to re-spell the whole default line to do it - which is how a
    // build silently loses -DBTRSIM_SIM or -pthread. The bounded-fidelity and value-tracing
    // modes are both selected this way, so this is the normal path, not an escape hatch.
    of.puts("EXTRA_CXXFLAGS ?=\n");
    of.puts("HARNESS ?= harness.cpp\n");
    // btrsim_main.cpp is openNewOutputSourceFile()'s fixed 'btrsim_main' base name above,
    // not v3Global.opt.prefix() - the two are unrelated, so this must not use PREFIX.
    // -I. so a harness (compiled from its own directory by absolute path) resolves
    // '#include "btrsim_tasks.h"' against this output directory - make runs from here, so
    // '.' is exactly where emitTasksHeader() wrote it. Deliberately in the recipe rather
    // than CXXFLAGS: callers routinely override CXXFLAGS wholesale (the regression runner
    // and every by-hand build do) and must not lose the include path when they do.
    // Sources are spelled out rather than $^ because btrsim_tasks.h is a real prerequisite
    // (a prototype change must rebuild) but must not appear on the compile line.
    // -DBTRSIM_TS_TYPE: from --btrsim-ts-width; makes btrsim_runtime.h's btrsim_ts_t match what
    // the generated code was emitted against. In the recipe, not CXXFLAGS, for the same
    // override-survival reason as -I. - a width mismatch would otherwise only surface as
    // a link error (or not at all, when a wholesale CXXFLAGS override dropped it).
    of.puts("\nifndef BTRSIM_SIM_DIR\n"
            "  ifneq ($(wildcard $(VERILATOR_ROOT)/../runtime/btrsim_runtime.cpp),)\n"
            "    BTRSIM_SIM_DIR = $(VERILATOR_ROOT)/../runtime\n"
            "  else\n"
            "    BTRSIM_SIM_DIR = $(VERILATOR_ROOT)/include\n"
            "  endif\n"
            "endif\n"
            "ifndef BTRSIM_SPECS_INC\n"
            "  ifneq ($(wildcard $(VERILATOR_ROOT)/../../build/cache/shared/proto_include/bsm_d/btrsim_proto.h),)\n"
            "    BTRSIM_SPECS_INC = $(VERILATOR_ROOT)/../../build/cache/shared/proto_include/bsm_d\n"
            "  else\n"
            "    BTRSIM_SPECS_INC = $(VERILATOR_ROOT)/include\n"
            "  endif\n"
            "endif\n");
    of.puts("\nbtrsim_main: btrsim_main.cpp btrsim_tasks.h btrsim_io.h btrsim_virt_tiles.h $(HARNESS) "
            "$(BTRSIM_SIM_DIR)/btrsim_runtime.cpp\n");
    of.puts(("\t$(CXX) $(CXXFLAGS) $(EXTRA_CXXFLAGS) -DBSM_ARCH_D=1 -DBTRSIM_TS_TYPE="
             + v3Global.opt.btrsimTsTypeName()
             + " -I. -I $(VERILATOR_ROOT)/include -I $(BTRSIM_SIM_DIR) -I $(BTRSIM_SPECS_INC) -include btrsim_tasks.h btrsim_main.cpp $(HARNESS) "
               "$(BTRSIM_SIM_DIR)/btrsim_runtime.cpp -o $@\n")
                .c_str());
}

// --- Cost report ------------------------------------------------------------
//
// One machine-readable line of "what did this design cost", printed at every compile beside
// the per-phase prose summaries above. It exists for the same reason auditWarCoverage() does:
// a claim about the backend is only worth as much as the number that can refute it, and until
// this line existed there was no way to tell an optimization that removed work from one that
// merely moved it. sw/tools/audit/cost_census.sh tabulates it across the suite and diffs against a
// committed baseline, so a change that doubles the relay count announces itself.
//
// Deliberately STATIC, not a runtime counter, and that is not a compromise: in this execution
// model every task fires exactly once per cycle (a task's firing is at ts = cycle*P + depth),
// so the per-cycle dynamic rates ARE these static totals - descriptors sent per cycle, words
// moved per cycle, NoC packets per cycle. A dynamic counter would report the same numbers
// multiplied by the cycle count, at the cost of atomics on the hot path.

// Significant (non-padding) bits in one word of 'varp' - a 1-bit signal contributes 1, not
// 64. This is the whole point of the payload-bits metric: every word of a ButterSim payload
// occupies a full 64-bit argument register or memory word regardless of how few bits of it
// mean anything, so the gap between bits and words IS the packing opportunity.
// The 5-register direct-argument budget (40 bytes / 8 bytes per register, Sec 5), duplicated
// from V3BtrSimDAllocateArgs.cpp's kMaxArgSlots per this codebase's convention for small
// single-purpose constants/helpers. Only used for reporting here, never to decide anything.
constexpr int kBtrSimMaxArgSlots = 5;

uint32_t significantBitsOfWord(const AstVar* varp, int wordOffset) {
    if (!varp || !varp->dtypep()) return 64;  // Unknown provenance: assume nothing can be reclaimed
    const int width = static_cast<int>(varp->width());
    const int wordsPerElem = std::max(1, (width + 63) / 64);
    const bool isArray = varp->dtypep()->arrayUnpackedElements() > 1;
    const int elemWord = isArray ? (wordOffset % wordsPerElem) : wordOffset;
    const int remaining = width - 64 * elemWord;
    if (remaining <= 0) return 0;
    return static_cast<uint32_t>(std::min(64, remaining));
}

// Words this edge really carries, and how many of their bits mean anything. Mirrors
// effectiveSegments()'s own allocated-edge rule (the true total is
// argSlotCount()+memWordCount(), and segments() - when present - describes the first that
// many words) rather than re-deriving it, so this cannot drift from what allocation decided.
void edgePayload(const BtrSimTaskEdge* edgep, int* wordsp, uint32_t* bitsp) {
    const int words = edgep->argSlotCount() + edgep->memWordCount();
    *wordsp = words;
    *bitsp = 0;
    if (words <= 0) return;
    if (!edgep->packedFields().empty()) {
        for (const BtrSimPackedField& f : edgep->packedFields()) {
            *bitsp += static_cast<uint32_t>(f.bitWidth);
        }
        return;
    }
    int counted = 0;
    if (!edgep->segments().empty()) {
        for (const BtrSimVarSegment& seg : edgep->segments()) {
            for (int w = 0; w < seg.wordCount && counted < words; ++w, ++counted) {
                *bitsp += significantBitsOfWord(seg.varp, seg.wordOffset + w);
            }
        }
    }
    // No segments, or fewer segment-words than the edge was allocated: the remainder is
    // described by var()/wordOffset() alone.
    for (int w = counted; w < words; ++w) {
        *bitsp += significantBitsOfWord(edgep->var(), edgep->wordOffset() + w);
    }
}

void emitCostReport(BtrSimTaskGraph& graph, uint32_t depthP, size_t numVerticesFinal, size_t numDtts,
                    size_t numFanNodes, size_t numExterns, size_t numSinks, size_t numDirectEdges,
                    size_t numMemEdges, size_t numWarEdges) {
    size_t numEdges = 0, wordsDirect = 0, wordsMem = 0, wordsIdeal = 0, bitsPayload = 0;
    size_t crossTileEdges = 0;
    // Spills that exist only because of the one-word-per-signal representation: this edge
    // overflowed the 5-register direct budget, but the bits it actually carries would fit
    // inside it. Each such spill costs a memory relay, a WAR release edge (a parent slot and
    // a mask bit on its writer), and - if cross-tile - a DTT task per five words. So this
    // number, not the raw wasted-word count, is what says whether packing narrow signals
    // would remove SCAFFOLDING rather than just move fewer bytes.
    size_t spillsPackable = 0;
    std::map<int, int> memHighWater;  // tile -> first free word, i.e. its footprint
    for (V3GraphVertex& vtx : graph.vertices()) {
        const BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        // A dynamic array's storage is reserved wholesale, outside any edge's payload (see
        // allocateArrayBarriers()), so it has to be added to the footprint separately or a
        // register-file design reports a fraction of the memory it really uses.
        if (dvtxp->isArrayBarrier() && dvtxp->barrierVarp() && dvtxp->arrayTileMemBase() >= 0) {
            const AstNodeDType* const dtypep = dvtxp->barrierVarp()->dtypep();
            const uint32_t elements = dtypep ? dtypep->arrayUnpackedElements() : 1;
            const uint32_t perElem = dtypep ? (dtypep->width() + 63) / 64 : 1;
            int& hw = memHighWater[dvtxp->tileId()];
            hw = std::max(hw, dvtxp->arrayTileMemBase() + static_cast<int>(elements * perElem));
        }
        for (V3GraphEdge& edge : vtx.outEdges()) {
            const BtrSimTaskEdge* const edgep = edge.as<BtrSimTaskEdge>();
            ++numEdges;
            const BtrSimTaskVertex* const top = edgep->top()->as<BtrSimTaskVertex>();
            if (dvtxp->tileId() != top->tileId()) ++crossTileEdges;
            int words = 0;
            uint32_t bits = 0;
            edgePayload(edgep, &words, &bits);
            wordsDirect += static_cast<size_t>(edgep->argSlotCount());
            wordsMem += static_cast<size_t>(edgep->memWordCount());
            bitsPayload += bits;
            // What this edge would need if its own words were packed tightly. Per-edge, not
            // per-design: an edge is already the single merged channel between one producer
            // and one consumer (addOrMergeDataEdge()'s invariant), so it is exactly the scope
            // a packing pass could combine within, and summing the per-edge ideals gives a
            // bound that does not assume unrelated signals can share a word.
            const size_t idealWords = (bits + 63) / 64;
            wordsIdeal += idealWords;
            if (edgep->memWordCount() > 0 && words > kBtrSimMaxArgSlots
                && idealWords <= static_cast<size_t>(kBtrSimMaxArgSlots)) {
                ++spillsPackable;
            }
            if (edgep->memWordCount() > 0 && edgep->memTileId() >= 0) {
                const int span
                    = edgep->isCrossCycle() ? edgep->memWordCount() * 2 : edgep->memWordCount();
                int& hw = memHighWater[edgep->memTileId()];
                hw = std::max(hw, edgep->memOffset() + span);
            }
        }
    }
    const size_t wordsTotal = wordsDirect + wordsMem;
    size_t memWordsTotal = 0, memWordsMax = 0;
    for (const auto& pair : memHighWater) {
        memWordsTotal += static_cast<size_t>(pair.second);
        memWordsMax = std::max(memWordsMax, static_cast<size_t>(pair.second));
    }
    const BtrSimFanTreeCause& cause = V3BtrSimDAllocateArgs::fanTreeCause();
    const size_t tasksReal = numVerticesFinal - numDtts - numFanNodes - numExterns - numSinks;
    std::cout << "- ButterSim cost:"
              << " tasks_total=" << numVerticesFinal << " tasks_real=" << tasksReal
              << " tasks_dtt=" << numDtts << " tasks_fan=" << numFanNodes
              << " tasks_extern=" << numExterns << " tasks_sink=" << numSinks
              << " edges_total=" << numEdges << " edges_direct=" << numDirectEdges
              << " edges_mem=" << numMemEdges << " edges_war=" << numWarEdges
              << " edges_crosstile=" << crossTileEdges << " words_direct=" << wordsDirect
              << " words_mem=" << wordsMem << " words_total=" << wordsTotal
              << " bits_payload=" << bitsPayload << " words_ideal=" << wordsIdeal
              << " words_wasted=" << (wordsTotal >= wordsIdeal ? wordsTotal - wordsIdeal : 0)
              << " spills_packable=" << spillsPackable
              << " mem_words_sum=" << memWordsTotal << " mem_words_max=" << memWordsMax
              << " fanin_by_count=" << cause.faninByParentCount
              << " fanin_by_bits=" << cause.faninByBitsOnly
              << " fanout_by_count=" << cause.fanoutByChildCount << " P=" << depthP << std::endl;
}

}  // namespace

void V3EmitBtrSim::emit() {
    // Full ButterSim compilation pipeline (dispatched on --btrsim-arch):
    //   1. common/V3BtrSimGraph                     : AST extraction, unrolling & fine-grained DAG
    //   2. common/V3BtrSimPartition::partition      : initial METIS + array-balanced tile placement
    //   3. bsm_d/V3BtrSimDCoarsen                   : multi-phase RTB/crit-path-bounded coarsening
    //   4. common/V3BtrSimPartition::rebalancePostCoarsen : 3-pass R^2=0.968 work/Merge/xcyc rebalance
    //   5. bsm_d/V3BtrSimDAllocateArgs              : FFD bit-packing, scratchpad/DTT/WAR & fan trees
    //   6. common/V3BtrSimPrioritize + bsm_d/V3BtrSimDEmitTask : W5-1a Merge declustering & codegen
    //
    UASSERT(v3Global.rootp(), "Null netlist");

    const string& arch = v3Global.opt.btrsimArch();
    if (arch != "d") {
        v3fatal("--btrsim-arch: unsupported ButterSim architecture '" << arch
                << "' in V3EmitBtrSim::emit() (supported: d)");
    }

    const std::unique_ptr<BtrSimTaskGraph> graphp = BtrSimTaskGraph::build();
    const uint64_t totalWork = graphp->totalCost();
    const uint64_t criticalPath = graphp->computeCriticalPath();

    size_t numVertices = 0;
    size_t numRegCommits = 0;
    size_t numIoTasks = 0;
    size_t numNeedsMainTasks = 0;
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        ++numVertices;
        const BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (dvtxp->isRegCommit()) ++numRegCommits;
        if (dvtxp->isIoTask()) ++numIoTasks;
        if (dvtxp->needsMainTile()) ++numNeedsMainTasks;
    }
    size_t numEdges = 0;
    size_t numCrossCycleEdges = 0;
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        for (const V3GraphEdge& edge : vtx.outEdges()) {
            ++numEdges;
            if (edge.as<BtrSimTaskEdge>()->isCrossCycle()) ++numCrossCycleEdges;
        }
    }

    std::cout << "- ButterSim Graph: " << numVertices << " vertices (" << numRegCommits
              << " register commits, " << numIoTasks << " io tasks, " << numNeedsMainTasks
              << " needs-main-tile tasks), " << numEdges << " edges (" << numCrossCycleEdges
              << " cross-cycle)" << std::endl;
    std::cout << "- ButterSim Graph: total work " << totalWork << ", critical path "
              << criticalPath << ", parallelism "
              << (criticalPath ? (static_cast<double>(totalWork) / criticalPath) : 0.0)
              << std::endl;

    V3BtrSimPartition::partition(*graphp);

    std::map<int, std::pair<size_t, uint64_t>> statsByTile;  // tileId -> {count, cost}
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        const BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        auto& stats = statsByTile[dvtxp->tileId()];
        ++stats.first;
        stats.second += dvtxp->instrCost();
    }
    for (const auto& tileStats : statsByTile) {
        std::cout << "- ButterSim Partition: tile " << tileStats.first
                   << (tileStats.first == 0 ? " (MAIN)" : "") << ": " << tileStats.second.first
                   << " vertices, cost " << tileStats.second.second << std::endl;
    }

    V3BtrSimDCoarsen::coarsen(*graphp);

    size_t numVerticesCoarsened = 0;
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        (void)vtx;
        ++numVerticesCoarsened;
    }
    const uint32_t depthP = graphp->computeHopDepths();
    const uint64_t critPathCoarsened = graphp->computeCriticalPath();
    std::cout << "- ButterSim Coarsen: " << numVertices << " -> " << numVerticesCoarsened
              << " vertices, critical path " << critPathCoarsened << " (depth " << depthP
              << "), parallelism "
              << (critPathCoarsened ? (static_cast<double>(totalWork) / critPathCoarsened) : 0.0)
              << std::endl;

    V3BtrSimPartition::rebalancePostCoarsen(*graphp);

    V3BtrSimDAllocateArgs::allocate(*graphp);

    size_t numDtts = 0, numFanNodes = 0, numExterns = 0, numSinks = 0, numDirectEdges = 0,
           numMemEdges = 0, numWarEdges = 0, numVerticesFinal = 0;
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        ++numVerticesFinal;
        const BtrSimTaskVertex* const dvtxp = vtx.as<BtrSimTaskVertex>();
        if (dvtxp->isSynthetic()) {
            // EXTERN/SINK vertices are created in Phase 1 (V3BtrSimGraph), not here, but
            // this is the first point at which every synthetic-vertex kind coexists in
            // the graph, so it's the natural place to categorize all of them together.
            if (dvtxp->name().rfind("DTT", 0) == 0) {
                ++numDtts;
            } else if (dvtxp->name().rfind("EXTERN", 0) == 0) {
                ++numExterns;
            } else if (dvtxp->name().rfind("SINK", 0) == 0) {
                ++numSinks;
            } else {
                ++numFanNodes;
            }
        }
        for (const V3GraphEdge& edge : vtx.outEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->argSlotCount() > 0) ++numDirectEdges;
            if (dedgep->memWordCount() > 0) ++numMemEdges;
            if (dedgep->isWar()) ++numWarEdges;
        }
    }
    std::cout << "- ButterSim AllocateArgs: " << numVerticesCoarsened << " -> " << numVerticesFinal
              << " vertices (" << numDtts << " DTTs, " << numFanNodes << " fan-tree nodes, "
              << numExterns << " EXTERN, " << numSinks << " SINK), " << numDirectEdges
              << " direct-arg edges, " << numMemEdges << " memory edges, " << numWarEdges
              << " WAR edges" << std::endl;

    const uint32_t finalDepthP = V3BtrSimPrioritize::prioritize(*graphp);

    size_t numCrossCycleFinal = 0, numSameCycleWar = 0, numBootstrap = 0;
    for (const V3GraphVertex& vtx : graphp->vertices()) {
        for (const V3GraphEdge& edge : vtx.outEdges()) {
            const BtrSimTaskEdge* const dedgep = edge.as<BtrSimTaskEdge>();
            if (dedgep->isCrossCycle()) ++numCrossCycleFinal;
            if (dedgep->isWar() && !dedgep->isCrossCycle()) ++numSameCycleWar;
            if (dedgep->needsBootstrap()) ++numBootstrap;
        }
    }
    std::cout << "- ButterSim Prioritize: cycle depth P = " << finalDepthP << ", " << numCrossCycleFinal
              << " cross-cycle edges (" << numSameCycleWar << " WAR edges reclassified same-cycle), "
              << numBootstrap << " edges need cycle-0 bootstrap" << std::endl;

    emitCostReport(*graphp, finalDepthP, numVerticesFinal, numDtts, numFanNodes, numExterns,
                   numSinks, numDirectEdges, numMemEdges, numWarEdges);

    if (dumpGraphLevel()) graphp->dumpDotFilePrefixed("btrsim_graph");

    V3BtrSimDEmitTask::BtrSimTaskIdMap taskIds;
    std::unordered_map<const BtrSimTaskVertex*, string> funcNames
        = V3BtrSimDEmitTask::assignFuncNames(*graphp, &taskIds);
    BtrSimMainEmitter{*graphp, std::move(funcNames), std::move(taskIds), finalDepthP};
    emitBtrSimMakefile();
}
