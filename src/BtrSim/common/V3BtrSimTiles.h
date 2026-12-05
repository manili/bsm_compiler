// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: ButterSim tile numbering/naming convention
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
// Shared by V3BtrSimPartition.cpp (assigns BtrSimTaskVertex::tileId()),
// V3EmitBtrSim.cpp and V3BtrSimDEmitTask.cpp (render a tileId() as generated C++
// text - a push_args<...> DestTile argument or a tile-local memory array
// name/reference). Deliberately the one exception to this codebase's usual
// convention of hand-duplicating small per-file graph-query helpers (see
// e.g. V3BtrSimDAllocateArgs.cpp/V3BtrSimDEmitTask.cpp's own effectiveSegments()/
// sliceSegments(), each independently justified as "two algorithms that
// happen to share a shape"): tileConstName()/tileMemArrayName() are not two
// independent algorithms, they are one naming *convention* both files must
// render byte-identically by construction - a future one-sided edit would be
// a real codegen correctness bug (generated code referencing an undefined
// tile constant fails to link), not a style nit. Hoisting just these into
// one header-only file (no .cpp needed - every function here is a pure,
// stateless string computation) removes that risk entirely.
//
// Tile numbering: flat and contiguous across all three virtual tile roles -
// TILE_MAIN is always tileId()==0; virtual TILE_MEMORYs occupy
// 1..btrsimMemoryTiles() (empty when --btrsim-memory-tiles == 0, the OPT-D0 default
// where unpacked arrays colocate into worker-tile .bss shards); virtual
// TILE_WORKERs occupy btrsimMemoryTiles()+1..btrsimMemoryTiles()+btrsimWorkerTiles().
// Ordering TILE_MAIN and any virtual TILE_MEMORYs before TILE_WORKERs is purely
// a deterministic virtual-ID convention emitted into btrsim_virt_tiles.h and mapped
// post-compile to physical mesh coordinates via btrsim_phy_tiles.h. Downstream
// compiler passes (V3BtrSimDCoarsen, V3BtrSimDAllocateArgs, V3BtrSimPrioritize) treat
// tileId() strictly as an opaque partition identifier for equality/map-key
// lookups without assuming a fixed numeric range.

#ifndef VERILATOR_V3BTRSIMTILES_H_
#define VERILATOR_V3BTRSIMTILES_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Global.h"

#include <string>

inline int btrsimTileMain() { return 0; }
inline int btrsimTileFirstMemory() { return 1; }
// One past the last TILE_MEMORY id - also the first TILE_WORKER id, since the
// two ranges are contiguous (see this header's own top comment).
inline int btrsimTileFirstWorker() { return btrsimTileFirstMemory() + v3Global.opt.btrsimMemoryTiles(); }

// Renders a BtrSimTaskVertex::tileId() as the literal C++ identifier generated
// code (a push_args<...> DestTile argument) and btrsim_virt_tiles.h / btrsim_phy_tiles.h both use -
// TILE_MAIN / TILE_MEMORY_<1..M> / TILE_WORKER_<1..W>, matching this header's own
// 1-indexed numbering convention.
inline string btrsimTileConstName(int tileId) {
    if (tileId == btrsimTileMain()) return "TILE_MAIN";
    if (tileId < btrsimTileFirstWorker()) {
        return "TILE_MEMORY_" + std::to_string(tileId - btrsimTileFirstMemory() + 1);
    }
    return "TILE_WORKER_" + std::to_string(tileId - btrsimTileFirstWorker() + 1);
}

// Renders the tile-local C++ array a spilled (memory-resident) value lives in
// for the given tileId() - tilemain_mem / tilememory<1..M>_mem / tileworker<1..W>_mem.
// Purely cosmetic naming (nothing parses these names back - see this header's
// own top comment), kept consistent with btrsimTileConstName()'s own tile-type
// vocabulary for readability of generated code, not for any correctness reason.
inline string btrsimTileMemArrayName(int tileId) {
    if (tileId == btrsimTileMain()) return "tilemain_mem";
    if (tileId < btrsimTileFirstWorker()) {
        return "tilememory" + std::to_string(tileId - btrsimTileFirstMemory() + 1) + "_mem";
    }
    return "tileworker" + std::to_string(tileId - btrsimTileFirstWorker() + 1) + "_mem";
}

inline string btrsimTileMemRef(int tileId, int wordIdx) {
    return btrsimTileMemArrayName(tileId) + "[" + std::to_string(wordIdx) + "]";
}

#endif  // Guard
