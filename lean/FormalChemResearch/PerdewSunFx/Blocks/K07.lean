module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S190
public import FormalChemResearch.PerdewSunFx.Blocks.S191
public import FormalChemResearch.PerdewSunFx.Blocks.S200
public import FormalChemResearch.PerdewSunFx.Blocks.S201

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys07 : List ℕ := [769, 819, 869, 919, 969, 1019, 1069, 1119, 1169, 770, 820, 870, 920, 970, 1020, 1070, 1120, 1170]

theorem known07 : Covered keys07 := by
  refine extend (record checkedR15 checkedA19 mat0_eq checkedM019 s_15_19 769 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA19 mat0_eq checkedM019 s_16_19 819 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA19 mat0_eq checkedM019 s_17_19 869 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA19 mat0_eq checkedM019 s_18_19 919 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA19 mat0_eq checkedM019 s_19_19 969 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA19 mat0_eq checkedM019 s_20_19 1019 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA19 mat0_eq checkedM019 s_21_19 1069 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA19 mat0_eq checkedM019 s_22_19 1119 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA19 mat0_eq checkedM019 s_23_19 1169 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA20 mat0_eq checkedM020 s_15_20 770 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA20 mat0_eq checkedM020 s_16_20 820 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA20 mat0_eq checkedM020 s_17_20 870 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA20 mat0_eq checkedM020 s_18_20 920 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA20 mat0_eq checkedM020 s_19_20 970 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA20 mat0_eq checkedM020 s_20_20 1020 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA20 mat0_eq checkedM020 s_21_20 1070 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA20 mat0_eq checkedM020 s_22_20 1120 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA20 mat0_eq checkedM020 s_23_20 1170 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
