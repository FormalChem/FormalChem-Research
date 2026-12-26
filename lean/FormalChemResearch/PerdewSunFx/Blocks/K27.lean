module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S432
public import FormalChemResearch.PerdewSunFx.Blocks.S440
public import FormalChemResearch.PerdewSunFx.Blocks.S441
public import FormalChemResearch.PerdewSunFx.Blocks.S442

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys27 : List ℕ := [1093, 1143, 1193, 544, 594, 644, 694, 744, 794, 844, 894, 944, 994, 1044, 1094, 1144, 1194]

theorem known27 : Covered keys27 := by
  refine extend (record checkedR21 checkedA18 mat1_eq checkedM118 s_21_43 1093 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA18 mat1_eq checkedM118 s_22_43 1143 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA18 mat1_eq checkedM118 s_23_43 1193 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA19 mat1_eq checkedM119 s_10_44 544 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA19 mat1_eq checkedM119 s_11_44 594 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA19 mat1_eq checkedM119 s_12_44 644 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA19 mat1_eq checkedM119 s_13_44 694 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA19 mat1_eq checkedM119 s_14_44 744 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA19 mat1_eq checkedM119 s_15_44 794 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA19 mat1_eq checkedM119 s_16_44 844 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA19 mat1_eq checkedM119 s_17_44 894 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA19 mat1_eq checkedM119 s_18_44 944 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA19 mat1_eq checkedM119 s_19_44 994 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA19 mat1_eq checkedM119 s_20_44 1044 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA19 mat1_eq checkedM119 s_21_44 1094 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA19 mat1_eq checkedM119 s_22_44 1144 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA19 mat1_eq checkedM119 s_23_44 1194 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
