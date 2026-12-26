module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S270
public import FormalChemResearch.PerdewSunFx.Blocks.S271
public import FormalChemResearch.PerdewSunFx.Blocks.S272
public import FormalChemResearch.PerdewSunFx.Blocks.S273

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys11 : List ℕ := [27, 77, 127, 177, 227, 277, 327, 377, 427, 477, 527, 577, 627, 677, 727, 777, 827, 877, 927, 977, 1027, 1077, 1127, 1177]

theorem known11 : Covered keys11 := by
  refine extend (record checkedR00 checkedA02 mat1_eq checkedM102 s_0_27 27 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA02 mat1_eq checkedM102 s_1_27 77 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA02 mat1_eq checkedM102 s_2_27 127 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA02 mat1_eq checkedM102 s_3_27 177 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA02 mat1_eq checkedM102 s_4_27 227 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA02 mat1_eq checkedM102 s_5_27 277 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA02 mat1_eq checkedM102 s_6_27 327 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA02 mat1_eq checkedM102 s_7_27 377 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA02 mat1_eq checkedM102 s_8_27 427 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA02 mat1_eq checkedM102 s_9_27 477 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA02 mat1_eq checkedM102 s_10_27 527 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA02 mat1_eq checkedM102 s_11_27 577 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA02 mat1_eq checkedM102 s_12_27 627 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA02 mat1_eq checkedM102 s_13_27 677 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA02 mat1_eq checkedM102 s_14_27 727 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA02 mat1_eq checkedM102 s_15_27 777 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA02 mat1_eq checkedM102 s_16_27 827 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA02 mat1_eq checkedM102 s_17_27 877 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA02 mat1_eq checkedM102 s_18_27 927 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA02 mat1_eq checkedM102 s_19_27 977 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA02 mat1_eq checkedM102 s_20_27 1027 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA02 mat1_eq checkedM102 s_21_27 1077 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA02 mat1_eq checkedM102 s_22_27 1127 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA02 mat1_eq checkedM102 s_23_27 1177 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
