module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S280
public import FormalChemResearch.PerdewSunFx.Blocks.S281
public import FormalChemResearch.PerdewSunFx.Blocks.S282
public import FormalChemResearch.PerdewSunFx.Blocks.S283

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys12 : List ℕ := [28, 78, 128, 178, 228, 278, 328, 378, 428, 478, 528, 578, 628, 678, 728, 778, 828, 878, 928, 978, 1028, 1078, 1128, 1178]

theorem known12 : Covered keys12 := by
  refine extend (record checkedR00 checkedA03 mat1_eq checkedM103 s_0_28 28 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA03 mat1_eq checkedM103 s_1_28 78 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA03 mat1_eq checkedM103 s_2_28 128 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA03 mat1_eq checkedM103 s_3_28 178 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA03 mat1_eq checkedM103 s_4_28 228 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA03 mat1_eq checkedM103 s_5_28 278 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA03 mat1_eq checkedM103 s_6_28 328 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA03 mat1_eq checkedM103 s_7_28 378 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA03 mat1_eq checkedM103 s_8_28 428 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA03 mat1_eq checkedM103 s_9_28 478 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA03 mat1_eq checkedM103 s_10_28 528 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA03 mat1_eq checkedM103 s_11_28 578 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA03 mat1_eq checkedM103 s_12_28 628 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA03 mat1_eq checkedM103 s_13_28 678 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA03 mat1_eq checkedM103 s_14_28 728 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA03 mat1_eq checkedM103 s_15_28 778 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA03 mat1_eq checkedM103 s_16_28 828 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA03 mat1_eq checkedM103 s_17_28 878 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA03 mat1_eq checkedM103 s_18_28 928 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA03 mat1_eq checkedM103 s_19_28 978 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA03 mat1_eq checkedM103 s_20_28 1028 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA03 mat1_eq checkedM103 s_21_28 1078 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA03 mat1_eq checkedM103 s_22_28 1128 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA03 mat1_eq checkedM103 s_23_28 1178 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
