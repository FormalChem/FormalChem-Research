module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S330
public import FormalChemResearch.PerdewSunFx.Blocks.S331
public import FormalChemResearch.PerdewSunFx.Blocks.S332
public import FormalChemResearch.PerdewSunFx.Blocks.S333

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys17 : List ℕ := [33, 83, 133, 183, 233, 283, 333, 383, 433, 483, 533, 583, 633, 683, 733, 783, 833, 883, 933, 983, 1033, 1083, 1133, 1183]

theorem known17 : Covered keys17 := by
  refine extend (record checkedR00 checkedA08 mat1_eq checkedM108 s_0_33 33 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA08 mat1_eq checkedM108 s_1_33 83 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA08 mat1_eq checkedM108 s_2_33 133 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA08 mat1_eq checkedM108 s_3_33 183 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA08 mat1_eq checkedM108 s_4_33 233 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA08 mat1_eq checkedM108 s_5_33 283 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA08 mat1_eq checkedM108 s_6_33 333 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA08 mat1_eq checkedM108 s_7_33 383 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA08 mat1_eq checkedM108 s_8_33 433 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA08 mat1_eq checkedM108 s_9_33 483 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA08 mat1_eq checkedM108 s_10_33 533 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA08 mat1_eq checkedM108 s_11_33 583 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA08 mat1_eq checkedM108 s_12_33 633 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA08 mat1_eq checkedM108 s_13_33 683 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA08 mat1_eq checkedM108 s_14_33 733 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA08 mat1_eq checkedM108 s_15_33 783 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA08 mat1_eq checkedM108 s_16_33 833 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA08 mat1_eq checkedM108 s_17_33 883 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA08 mat1_eq checkedM108 s_18_33 933 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA08 mat1_eq checkedM108 s_19_33 983 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA08 mat1_eq checkedM108 s_20_33 1033 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA08 mat1_eq checkedM108 s_21_33 1083 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA08 mat1_eq checkedM108 s_22_33 1133 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA08 mat1_eq checkedM108 s_23_33 1183 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
