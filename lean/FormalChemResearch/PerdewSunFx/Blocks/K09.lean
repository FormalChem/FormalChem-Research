module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S230
public import FormalChemResearch.PerdewSunFx.Blocks.S231
public import FormalChemResearch.PerdewSunFx.Blocks.S240
public import FormalChemResearch.PerdewSunFx.Blocks.S241

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys09 : List ℕ := [673, 723, 773, 823, 873, 923, 973, 1023, 1073, 1123, 1173, 674, 724, 774, 824, 874, 924, 974, 1024, 1074, 1124, 1174]

theorem known09 : Covered keys09 := by
  refine extend (record checkedR13 checkedA23 mat0_eq checkedM023 s_13_23 673 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA23 mat0_eq checkedM023 s_14_23 723 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA23 mat0_eq checkedM023 s_15_23 773 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA23 mat0_eq checkedM023 s_16_23 823 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA23 mat0_eq checkedM023 s_17_23 873 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA23 mat0_eq checkedM023 s_18_23 923 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA23 mat0_eq checkedM023 s_19_23 973 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA23 mat0_eq checkedM023 s_20_23 1023 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA23 mat0_eq checkedM023 s_21_23 1073 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA23 mat0_eq checkedM023 s_22_23 1123 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA23 mat0_eq checkedM023 s_23_23 1173 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA24 mat0_eq checkedM024 s_13_24 674 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA24 mat0_eq checkedM024 s_14_24 724 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA24 mat0_eq checkedM024 s_15_24 774 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA24 mat0_eq checkedM024 s_16_24 824 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA24 mat0_eq checkedM024 s_17_24 874 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA24 mat0_eq checkedM024 s_18_24 924 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA24 mat0_eq checkedM024 s_19_24 974 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA24 mat0_eq checkedM024 s_20_24 1024 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA24 mat0_eq checkedM024 s_21_24 1074 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA24 mat0_eq checkedM024 s_22_24 1124 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA24 mat0_eq checkedM024 s_23_24 1174 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
