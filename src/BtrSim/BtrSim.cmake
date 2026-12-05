#*****************************************************************************
#
# DESCRIPTION: Verilator: ButterSim (BSM) multi-architecture CMake manifest
#
#*****************************************************************************
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Mohammad A. Nili
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
#
#****************************************************************************/

list(APPEND HEADERS
    BtrSim/V3EmitBtrSim.h
    BtrSim/common/V3BtrSimGraph.h
    BtrSim/common/V3BtrSimPartition.h
    BtrSim/common/V3BtrSimPrioritize.h
    BtrSim/common/V3BtrSimTiles.h
    BtrSim/bsm_d/V3BtrSimDAllocateArgs.h
    BtrSim/bsm_d/V3BtrSimDCoarsen.h
    BtrSim/bsm_d/V3BtrSimDEmitTask.h
)

list(APPEND COMMON_SOURCES
    BtrSim/V3EmitBtrSim.cpp
    BtrSim/common/V3BtrSimGraph.cpp
    BtrSim/common/V3BtrSimPartition.cpp
    BtrSim/common/V3BtrSimPrioritize.cpp
    BtrSim/bsm_d/V3BtrSimDAllocateArgs.cpp
    BtrSim/bsm_d/V3BtrSimDCoarsen.cpp
    BtrSim/bsm_d/V3BtrSimDEmitTask.cpp
)
