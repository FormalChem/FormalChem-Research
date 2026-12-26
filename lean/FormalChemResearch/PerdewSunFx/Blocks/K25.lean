module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S410
public import FormalChemResearch.PerdewSunFx.Blocks.S411
public import FormalChemResearch.PerdewSunFx.Blocks.S412
public import FormalChemResearch.PerdewSunFx.Blocks.S420

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys25 : List ℕ := [341, 391, 441, 491, 541, 591, 641, 691, 741, 791, 841, 891, 941, 991, 1041, 1091, 1141, 1191, 392, 442, 492, 542, 592, 642]

theorem known25 : Covered keys25 := by
  refine extend (record checkedR06 checkedA16 mat1_eq checkedM116 s_6_41 341 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA16 mat1_eq checkedM116 s_7_41 391 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA16 mat1_eq checkedM116 s_8_41 441 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA16 mat1_eq checkedM116 s_9_41 491 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA16 mat1_eq checkedM116 s_10_41 541 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA16 mat1_eq checkedM116 s_11_41 591 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA16 mat1_eq checkedM116 s_12_41 641 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA16 mat1_eq checkedM116 s_13_41 691 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA16 mat1_eq checkedM116 s_14_41 741 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA16 mat1_eq checkedM116 s_15_41 791 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA16 mat1_eq checkedM116 s_16_41 841 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA16 mat1_eq checkedM116 s_17_41 891 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA16 mat1_eq checkedM116 s_18_41 941 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA16 mat1_eq checkedM116 s_19_41 991 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA16 mat1_eq checkedM116 s_20_41 1041 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA16 mat1_eq checkedM116 s_21_41 1091 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA16 mat1_eq checkedM116 s_22_41 1141 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA16 mat1_eq checkedM116 s_23_41 1191 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA17 mat1_eq checkedM117 s_7_42 392 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA17 mat1_eq checkedM117 s_8_42 442 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA17 mat1_eq checkedM117 s_9_42 492 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA17 mat1_eq checkedM117 s_10_42 542 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA17 mat1_eq checkedM117 s_11_42 592 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA17 mat1_eq checkedM117 s_12_42 642 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
