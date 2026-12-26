module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S010
public import FormalChemResearch.PerdewSunFx.Blocks.S020
public import FormalChemResearch.PerdewSunFx.Blocks.S030
public import FormalChemResearch.PerdewSunFx.Blocks.S040

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys01 : List ℕ := [1101, 1151, 1102, 1152, 1053, 1103, 1153, 1054, 1104, 1154]

theorem known01 : Covered keys01 := by
  refine extend (record checkedR22 checkedA01 mat0_eq checkedM001 s_22_1 1101 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA01 mat0_eq checkedM001 s_23_1 1151 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA02 mat0_eq checkedM002 s_22_2 1102 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA02 mat0_eq checkedM002 s_23_2 1152 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA03 mat0_eq checkedM003 s_21_3 1053 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA03 mat0_eq checkedM003 s_22_3 1103 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA03 mat0_eq checkedM003 s_23_3 1153 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA04 mat0_eq checkedM004 s_21_4 1054 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA04 mat0_eq checkedM004 s_22_4 1104 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA04 mat0_eq checkedM004 s_23_4 1154 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
