module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S360
public import FormalChemResearch.PerdewSunFx.Blocks.S361
public import FormalChemResearch.PerdewSunFx.Blocks.S362
public import FormalChemResearch.PerdewSunFx.Blocks.S363

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys20 : List ℕ := [36, 86, 136, 186, 236, 286, 336, 386, 436, 486, 536, 586, 636, 686, 736, 786, 836, 886, 936, 986, 1036, 1086, 1136, 1186]

theorem known20 : Covered keys20 := by
  refine extend (record checkedR00 checkedA11 mat1_eq checkedM111 s_0_36 36 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA11 mat1_eq checkedM111 s_1_36 86 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA11 mat1_eq checkedM111 s_2_36 136 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA11 mat1_eq checkedM111 s_3_36 186 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA11 mat1_eq checkedM111 s_4_36 236 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA11 mat1_eq checkedM111 s_5_36 286 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA11 mat1_eq checkedM111 s_6_36 336 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA11 mat1_eq checkedM111 s_7_36 386 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA11 mat1_eq checkedM111 s_8_36 436 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA11 mat1_eq checkedM111 s_9_36 486 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA11 mat1_eq checkedM111 s_10_36 536 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA11 mat1_eq checkedM111 s_11_36 586 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA11 mat1_eq checkedM111 s_12_36 636 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA11 mat1_eq checkedM111 s_13_36 686 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA11 mat1_eq checkedM111 s_14_36 736 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA11 mat1_eq checkedM111 s_15_36 786 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA11 mat1_eq checkedM111 s_16_36 836 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA11 mat1_eq checkedM111 s_17_36 886 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA11 mat1_eq checkedM111 s_18_36 936 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA11 mat1_eq checkedM111 s_19_36 986 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA11 mat1_eq checkedM111 s_20_36 1036 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA11 mat1_eq checkedM111 s_21_36 1086 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA11 mat1_eq checkedM111 s_22_36 1136 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA11 mat1_eq checkedM111 s_23_36 1186 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
