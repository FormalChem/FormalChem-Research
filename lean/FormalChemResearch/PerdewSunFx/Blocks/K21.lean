module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S370
public import FormalChemResearch.PerdewSunFx.Blocks.S371
public import FormalChemResearch.PerdewSunFx.Blocks.S372
public import FormalChemResearch.PerdewSunFx.Blocks.S373

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys21 : List ℕ := [37, 87, 137, 187, 237, 287, 337, 387, 437, 487, 537, 587, 637, 687, 737, 787, 837, 887, 937, 987, 1037, 1087, 1137, 1187]

theorem known21 : Covered keys21 := by
  refine extend (record checkedR00 checkedA12 mat1_eq checkedM112 s_0_37 37 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA12 mat1_eq checkedM112 s_1_37 87 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA12 mat1_eq checkedM112 s_2_37 137 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA12 mat1_eq checkedM112 s_3_37 187 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA12 mat1_eq checkedM112 s_4_37 237 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA12 mat1_eq checkedM112 s_5_37 287 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA12 mat1_eq checkedM112 s_6_37 337 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA12 mat1_eq checkedM112 s_7_37 387 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA12 mat1_eq checkedM112 s_8_37 437 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA12 mat1_eq checkedM112 s_9_37 487 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA12 mat1_eq checkedM112 s_10_37 537 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA12 mat1_eq checkedM112 s_11_37 587 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA12 mat1_eq checkedM112 s_12_37 637 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA12 mat1_eq checkedM112 s_13_37 687 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA12 mat1_eq checkedM112 s_14_37 737 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA12 mat1_eq checkedM112 s_15_37 787 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA12 mat1_eq checkedM112 s_16_37 837 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA12 mat1_eq checkedM112 s_17_37 887 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA12 mat1_eq checkedM112 s_18_37 937 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA12 mat1_eq checkedM112 s_19_37 987 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA12 mat1_eq checkedM112 s_20_37 1037 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA12 mat1_eq checkedM112 s_21_37 1087 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA12 mat1_eq checkedM112 s_22_37 1137 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA12 mat1_eq checkedM112 s_23_37 1187 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
