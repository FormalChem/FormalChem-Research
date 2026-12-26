module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S290
public import FormalChemResearch.PerdewSunFx.Blocks.S291
public import FormalChemResearch.PerdewSunFx.Blocks.S292
public import FormalChemResearch.PerdewSunFx.Blocks.S293

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys13 : List ℕ := [29, 79, 129, 179, 229, 279, 329, 379, 429, 479, 529, 579, 629, 679, 729, 779, 829, 879, 929, 979, 1029, 1079, 1129, 1179]

theorem known13 : Covered keys13 := by
  refine extend (record checkedR00 checkedA04 mat1_eq checkedM104 s_0_29 29 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA04 mat1_eq checkedM104 s_1_29 79 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA04 mat1_eq checkedM104 s_2_29 129 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA04 mat1_eq checkedM104 s_3_29 179 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA04 mat1_eq checkedM104 s_4_29 229 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA04 mat1_eq checkedM104 s_5_29 279 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA04 mat1_eq checkedM104 s_6_29 329 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA04 mat1_eq checkedM104 s_7_29 379 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA04 mat1_eq checkedM104 s_8_29 429 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA04 mat1_eq checkedM104 s_9_29 479 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA04 mat1_eq checkedM104 s_10_29 529 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA04 mat1_eq checkedM104 s_11_29 579 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA04 mat1_eq checkedM104 s_12_29 629 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA04 mat1_eq checkedM104 s_13_29 679 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA04 mat1_eq checkedM104 s_14_29 729 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA04 mat1_eq checkedM104 s_15_29 779 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA04 mat1_eq checkedM104 s_16_29 829 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA04 mat1_eq checkedM104 s_17_29 879 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA04 mat1_eq checkedM104 s_18_29 929 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA04 mat1_eq checkedM104 s_19_29 979 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA04 mat1_eq checkedM104 s_20_29 1029 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA04 mat1_eq checkedM104 s_21_29 1079 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA04 mat1_eq checkedM104 s_22_29 1129 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA04 mat1_eq checkedM104 s_23_29 1179 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
