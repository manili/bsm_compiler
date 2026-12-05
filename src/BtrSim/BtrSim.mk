# -*- Makefile -*-
#*****************************************************************************
#
# DESCRIPTION: Verilator: ButterSim (BSM) multi-architecture backend manifest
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

VPATH += $(srcdir)/BtrSim $(srcdir)/BtrSim/common $(srcdir)/BtrSim/bsm_d
CPPFLAGS += -I$(srcdir)/BtrSim -I$(srcdir)/BtrSim/common -I$(srcdir)/BtrSim/bsm_d

BTRSIM_ROOT_OBJS_PCH_ASTNOMT = \
  V3EmitBtrSim.o \

BTRSIM_COMMON_OBJS_PCH_ASTNOMT = \
  V3BtrSimGraph.o \
  V3BtrSimPartition.o \
  V3BtrSimPrioritize.o \

BTRSIM_BSM_D_OBJS_PCH_ASTNOMT = \
  V3BtrSimDAllocateArgs.o \
  V3BtrSimDCoarsen.o \
  V3BtrSimDEmitTask.o \

BTRSIM_OBJS_PCH_ASTNOMT = \
  $(BTRSIM_ROOT_OBJS_PCH_ASTNOMT) \
  $(BTRSIM_COMMON_OBJS_PCH_ASTNOMT) \
  $(BTRSIM_BSM_D_OBJS_PCH_ASTNOMT) \

ifeq ($(VL_VLCOV),)
  OBJS += $(BTRSIM_OBJS_PCH_ASTNOMT)
endif

define CXX_BTRSIM_ASTNOMT_template
$(1): $(srcdir)/BtrSim/$(2)$(basename $(1)).cpp V3PchAstNoMT.h.gch
	$(OBJCACHE) ${CXX} ${CXXFLAGS} ${CXXFLAGSOBJ} ${CPPFLAGSWALL} ${CFG_CXXFLAGS_PCH_I} V3PchAstNoMT.h${CFG_GCH_IF_CLANG} -c $(srcdir)/BtrSim/$(2)$(basename $(1)).cpp -o $(1)

endef

$(foreach obj,$(BTRSIM_ROOT_OBJS_PCH_ASTNOMT),$(eval $(call CXX_BTRSIM_ASTNOMT_template,$(obj),)))
$(foreach obj,$(BTRSIM_COMMON_OBJS_PCH_ASTNOMT),$(eval $(call CXX_BTRSIM_ASTNOMT_template,$(obj),common/)))
$(foreach obj,$(BTRSIM_BSM_D_OBJS_PCH_ASTNOMT),$(eval $(call CXX_BTRSIM_ASTNOMT_template,$(obj),bsm_d/)))
