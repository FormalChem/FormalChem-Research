module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S461
public import FormalChemResearch.PerdewSunFx.Blocks.S462
public import FormalChemResearch.PerdewSunFx.Blocks.S470
public import FormalChemResearch.PerdewSunFx.Blocks.S471

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys29 : List ℕ := [896, 946, 996, 1046, 1096, 1146, 1196, 647, 697, 747, 797, 847, 897, 947, 997, 1047, 1097, 1147, 1197]

theorem known29 : Covered keys29 := by
  refine extend (record checkedR17 checkedA21 mat1_eq checkedM121 s_17_46 896 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA21 mat1_eq checkedM121 s_18_46 946 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA21 mat1_eq checkedM121 s_19_46 996 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA21 mat1_eq checkedM121 s_20_46 1046 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA21 mat1_eq checkedM121 s_21_46 1096 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA21 mat1_eq checkedM121 s_22_46 1146 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA21 mat1_eq checkedM121 s_23_46 1196 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA22 mat1_eq checkedM122 s_12_47 647 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA22 mat1_eq checkedM122 s_13_47 697 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA22 mat1_eq checkedM122 s_14_47 747 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA22 mat1_eq checkedM122 s_15_47 797 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA22 mat1_eq checkedM122 s_16_47 847 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA22 mat1_eq checkedM122 s_17_47 897 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA22 mat1_eq checkedM122 s_18_47 947 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA22 mat1_eq checkedM122 s_19_47 997 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA22 mat1_eq checkedM122 s_20_47 1047 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA22 mat1_eq checkedM122 s_21_47 1097 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA22 mat1_eq checkedM122 s_22_47 1147 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA22 mat1_eq checkedM122 s_23_47 1197 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
