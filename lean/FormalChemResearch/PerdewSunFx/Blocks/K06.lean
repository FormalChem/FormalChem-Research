module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S170
public import FormalChemResearch.PerdewSunFx.Blocks.S171
public import FormalChemResearch.PerdewSunFx.Blocks.S180
public import FormalChemResearch.PerdewSunFx.Blocks.S181

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys06 : List ℕ := [817, 867, 917, 967, 1017, 1067, 1117, 1167, 818, 868, 918, 968, 1018, 1068, 1118, 1168]

theorem known06 : Covered keys06 := by
  refine extend (record checkedR16 checkedA17 mat0_eq checkedM017 s_16_17 817 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA17 mat0_eq checkedM017 s_17_17 867 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA17 mat0_eq checkedM017 s_18_17 917 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA17 mat0_eq checkedM017 s_19_17 967 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA17 mat0_eq checkedM017 s_20_17 1017 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA17 mat0_eq checkedM017 s_21_17 1067 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA17 mat0_eq checkedM017 s_22_17 1117 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA17 mat0_eq checkedM017 s_23_17 1167 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA18 mat0_eq checkedM018 s_16_18 818 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA18 mat0_eq checkedM018 s_17_18 868 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA18 mat0_eq checkedM018 s_18_18 918 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA18 mat0_eq checkedM018 s_19_18 968 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA18 mat0_eq checkedM018 s_20_18 1018 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA18 mat0_eq checkedM018 s_21_18 1068 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA18 mat0_eq checkedM018 s_22_18 1118 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA18 mat0_eq checkedM018 s_23_18 1168 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
