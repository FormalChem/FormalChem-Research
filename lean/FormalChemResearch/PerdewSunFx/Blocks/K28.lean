module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S450
public import FormalChemResearch.PerdewSunFx.Blocks.S451
public import FormalChemResearch.PerdewSunFx.Blocks.S452
public import FormalChemResearch.PerdewSunFx.Blocks.S460

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys28 : List ℕ := [595, 645, 695, 745, 795, 845, 895, 945, 995, 1045, 1095, 1145, 1195, 596, 646, 696, 746, 796, 846]

theorem known28 : Covered keys28 := by
  refine extend (record checkedR11 checkedA20 mat1_eq checkedM120 s_11_45 595 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA20 mat1_eq checkedM120 s_12_45 645 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA20 mat1_eq checkedM120 s_13_45 695 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA20 mat1_eq checkedM120 s_14_45 745 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA20 mat1_eq checkedM120 s_15_45 795 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA20 mat1_eq checkedM120 s_16_45 845 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA20 mat1_eq checkedM120 s_17_45 895 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA20 mat1_eq checkedM120 s_18_45 945 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA20 mat1_eq checkedM120 s_19_45 995 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA20 mat1_eq checkedM120 s_20_45 1045 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA20 mat1_eq checkedM120 s_21_45 1095 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA20 mat1_eq checkedM120 s_22_45 1145 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA20 mat1_eq checkedM120 s_23_45 1195 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA21 mat1_eq checkedM121 s_11_46 596 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA21 mat1_eq checkedM121 s_12_46 646 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA21 mat1_eq checkedM121 s_13_46 696 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA21 mat1_eq checkedM121 s_14_46 746 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA21 mat1_eq checkedM121 s_15_46 796 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA21 mat1_eq checkedM121 s_16_46 846 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
