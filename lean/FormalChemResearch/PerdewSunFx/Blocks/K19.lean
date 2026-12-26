module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S350
public import FormalChemResearch.PerdewSunFx.Blocks.S351
public import FormalChemResearch.PerdewSunFx.Blocks.S352
public import FormalChemResearch.PerdewSunFx.Blocks.S353

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys19 : List ℕ := [35, 85, 135, 185, 235, 285, 335, 385, 435, 485, 535, 585, 635, 685, 735, 785, 835, 885, 935, 985, 1035, 1085, 1135, 1185]

theorem known19 : Covered keys19 := by
  refine extend (record checkedR00 checkedA10 mat1_eq checkedM110 s_0_35 35 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA10 mat1_eq checkedM110 s_1_35 85 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA10 mat1_eq checkedM110 s_2_35 135 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA10 mat1_eq checkedM110 s_3_35 185 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA10 mat1_eq checkedM110 s_4_35 235 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA10 mat1_eq checkedM110 s_5_35 285 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA10 mat1_eq checkedM110 s_6_35 335 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA10 mat1_eq checkedM110 s_7_35 385 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA10 mat1_eq checkedM110 s_8_35 435 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA10 mat1_eq checkedM110 s_9_35 485 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA10 mat1_eq checkedM110 s_10_35 535 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA10 mat1_eq checkedM110 s_11_35 585 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA10 mat1_eq checkedM110 s_12_35 635 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA10 mat1_eq checkedM110 s_13_35 685 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA10 mat1_eq checkedM110 s_14_35 735 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA10 mat1_eq checkedM110 s_15_35 785 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA10 mat1_eq checkedM110 s_16_35 835 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA10 mat1_eq checkedM110 s_17_35 885 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA10 mat1_eq checkedM110 s_18_35 935 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA10 mat1_eq checkedM110 s_19_35 985 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA10 mat1_eq checkedM110 s_20_35 1035 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA10 mat1_eq checkedM110 s_21_35 1085 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA10 mat1_eq checkedM110 s_22_35 1135 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA10 mat1_eq checkedM110 s_23_35 1185 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
