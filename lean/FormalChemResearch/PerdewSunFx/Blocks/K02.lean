module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S050
public import FormalChemResearch.PerdewSunFx.Blocks.S060
public import FormalChemResearch.PerdewSunFx.Blocks.S070
public import FormalChemResearch.PerdewSunFx.Blocks.S080

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys02 : List ℕ := [1005, 1055, 1105, 1155, 1006, 1056, 1106, 1156, 1007, 1057, 1107, 1157, 958, 1008, 1058, 1108, 1158]

theorem known02 : Covered keys02 := by
  refine extend (record checkedR20 checkedA05 mat0_eq checkedM005 s_20_5 1005 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA05 mat0_eq checkedM005 s_21_5 1055 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA05 mat0_eq checkedM005 s_22_5 1105 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA05 mat0_eq checkedM005 s_23_5 1155 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA06 mat0_eq checkedM006 s_20_6 1006 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA06 mat0_eq checkedM006 s_21_6 1056 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA06 mat0_eq checkedM006 s_22_6 1106 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA06 mat0_eq checkedM006 s_23_6 1156 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA07 mat0_eq checkedM007 s_20_7 1007 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA07 mat0_eq checkedM007 s_21_7 1057 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA07 mat0_eq checkedM007 s_22_7 1107 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA07 mat0_eq checkedM007 s_23_7 1157 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA08 mat0_eq checkedM008 s_19_8 958 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA08 mat0_eq checkedM008 s_20_8 1008 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA08 mat0_eq checkedM008 s_21_8 1058 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA08 mat0_eq checkedM008 s_22_8 1108 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA08 mat0_eq checkedM008 s_23_8 1158 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
