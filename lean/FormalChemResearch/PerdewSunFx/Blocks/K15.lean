module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S310
public import FormalChemResearch.PerdewSunFx.Blocks.S311
public import FormalChemResearch.PerdewSunFx.Blocks.S312
public import FormalChemResearch.PerdewSunFx.Blocks.S313

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys15 : List ℕ := [31, 81, 131, 181, 231, 281, 331, 381, 431, 481, 531, 581, 631, 681, 731, 781, 831, 881, 931, 981, 1031, 1081, 1131, 1181]

theorem known15 : Covered keys15 := by
  refine extend (record checkedR00 checkedA06 mat1_eq checkedM106 s_0_31 31 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA06 mat1_eq checkedM106 s_1_31 81 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA06 mat1_eq checkedM106 s_2_31 131 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA06 mat1_eq checkedM106 s_3_31 181 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA06 mat1_eq checkedM106 s_4_31 231 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA06 mat1_eq checkedM106 s_5_31 281 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA06 mat1_eq checkedM106 s_6_31 331 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA06 mat1_eq checkedM106 s_7_31 381 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA06 mat1_eq checkedM106 s_8_31 431 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA06 mat1_eq checkedM106 s_9_31 481 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA06 mat1_eq checkedM106 s_10_31 531 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA06 mat1_eq checkedM106 s_11_31 581 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA06 mat1_eq checkedM106 s_12_31 631 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA06 mat1_eq checkedM106 s_13_31 681 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA06 mat1_eq checkedM106 s_14_31 731 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA06 mat1_eq checkedM106 s_15_31 781 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA06 mat1_eq checkedM106 s_16_31 831 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA06 mat1_eq checkedM106 s_17_31 881 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA06 mat1_eq checkedM106 s_18_31 931 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA06 mat1_eq checkedM106 s_19_31 981 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA06 mat1_eq checkedM106 s_20_31 1031 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA06 mat1_eq checkedM106 s_21_31 1081 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA06 mat1_eq checkedM106 s_22_31 1131 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA06 mat1_eq checkedM106 s_23_31 1181 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
