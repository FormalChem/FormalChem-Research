module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S090
public import FormalChemResearch.PerdewSunFx.Blocks.S100
public import FormalChemResearch.PerdewSunFx.Blocks.S110
public import FormalChemResearch.PerdewSunFx.Blocks.S120

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys03 : List ℕ := [959, 1009, 1059, 1109, 1159, 960, 1010, 1060, 1110, 1160, 911, 961, 1011, 1061, 1111, 1161, 912, 962, 1012, 1062, 1112, 1162]

theorem known03 : Covered keys03 := by
  refine extend (record checkedR19 checkedA09 mat0_eq checkedM009 s_19_9 959 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA09 mat0_eq checkedM009 s_20_9 1009 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA09 mat0_eq checkedM009 s_21_9 1059 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA09 mat0_eq checkedM009 s_22_9 1109 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA09 mat0_eq checkedM009 s_23_9 1159 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA10 mat0_eq checkedM010 s_19_10 960 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA10 mat0_eq checkedM010 s_20_10 1010 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA10 mat0_eq checkedM010 s_21_10 1060 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA10 mat0_eq checkedM010 s_22_10 1110 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA10 mat0_eq checkedM010 s_23_10 1160 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA11 mat0_eq checkedM011 s_18_11 911 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA11 mat0_eq checkedM011 s_19_11 961 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA11 mat0_eq checkedM011 s_20_11 1011 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA11 mat0_eq checkedM011 s_21_11 1061 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA11 mat0_eq checkedM011 s_22_11 1111 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA11 mat0_eq checkedM011 s_23_11 1161 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA12 mat0_eq checkedM012 s_18_12 912 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA12 mat0_eq checkedM012 s_19_12 962 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA12 mat0_eq checkedM012 s_20_12 1012 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA12 mat0_eq checkedM012 s_21_12 1062 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA12 mat0_eq checkedM012 s_22_12 1112 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA12 mat0_eq checkedM012 s_23_12 1162 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
