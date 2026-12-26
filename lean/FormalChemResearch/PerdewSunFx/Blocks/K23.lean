module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S390
public import FormalChemResearch.PerdewSunFx.Blocks.S391
public import FormalChemResearch.PerdewSunFx.Blocks.S392
public import FormalChemResearch.PerdewSunFx.Blocks.S393

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys23 : List ℕ := [39, 89, 139, 189, 239, 289, 339, 389, 439, 489, 539, 589, 639, 689, 739, 789, 839, 889, 939, 989, 1039, 1089, 1139, 1189]

theorem known23 : Covered keys23 := by
  refine extend (record checkedR00 checkedA14 mat1_eq checkedM114 s_0_39 39 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA14 mat1_eq checkedM114 s_1_39 89 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA14 mat1_eq checkedM114 s_2_39 139 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA14 mat1_eq checkedM114 s_3_39 189 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA14 mat1_eq checkedM114 s_4_39 239 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA14 mat1_eq checkedM114 s_5_39 289 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA14 mat1_eq checkedM114 s_6_39 339 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA14 mat1_eq checkedM114 s_7_39 389 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA14 mat1_eq checkedM114 s_8_39 439 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA14 mat1_eq checkedM114 s_9_39 489 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA14 mat1_eq checkedM114 s_10_39 539 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA14 mat1_eq checkedM114 s_11_39 589 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA14 mat1_eq checkedM114 s_12_39 639 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA14 mat1_eq checkedM114 s_13_39 689 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA14 mat1_eq checkedM114 s_14_39 739 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA14 mat1_eq checkedM114 s_15_39 789 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA14 mat1_eq checkedM114 s_16_39 839 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA14 mat1_eq checkedM114 s_17_39 889 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA14 mat1_eq checkedM114 s_18_39 939 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA14 mat1_eq checkedM114 s_19_39 989 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA14 mat1_eq checkedM114 s_20_39 1039 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA14 mat1_eq checkedM114 s_21_39 1089 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA14 mat1_eq checkedM114 s_22_39 1139 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA14 mat1_eq checkedM114 s_23_39 1189 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
