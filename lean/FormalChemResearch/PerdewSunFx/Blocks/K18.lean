module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S340
public import FormalChemResearch.PerdewSunFx.Blocks.S341
public import FormalChemResearch.PerdewSunFx.Blocks.S342
public import FormalChemResearch.PerdewSunFx.Blocks.S343

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys18 : List ℕ := [34, 84, 134, 184, 234, 284, 334, 384, 434, 484, 534, 584, 634, 684, 734, 784, 834, 884, 934, 984, 1034, 1084, 1134, 1184]

theorem known18 : Covered keys18 := by
  refine extend (record checkedR00 checkedA09 mat1_eq checkedM109 s_0_34 34 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA09 mat1_eq checkedM109 s_1_34 84 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA09 mat1_eq checkedM109 s_2_34 134 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA09 mat1_eq checkedM109 s_3_34 184 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA09 mat1_eq checkedM109 s_4_34 234 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA09 mat1_eq checkedM109 s_5_34 284 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA09 mat1_eq checkedM109 s_6_34 334 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA09 mat1_eq checkedM109 s_7_34 384 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA09 mat1_eq checkedM109 s_8_34 434 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA09 mat1_eq checkedM109 s_9_34 484 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA09 mat1_eq checkedM109 s_10_34 534 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA09 mat1_eq checkedM109 s_11_34 584 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA09 mat1_eq checkedM109 s_12_34 634 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA09 mat1_eq checkedM109 s_13_34 684 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA09 mat1_eq checkedM109 s_14_34 734 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA09 mat1_eq checkedM109 s_15_34 784 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA09 mat1_eq checkedM109 s_16_34 834 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA09 mat1_eq checkedM109 s_17_34 884 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA09 mat1_eq checkedM109 s_18_34 934 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA09 mat1_eq checkedM109 s_19_34 984 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA09 mat1_eq checkedM109 s_20_34 1034 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA09 mat1_eq checkedM109 s_21_34 1084 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA09 mat1_eq checkedM109 s_22_34 1134 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA09 mat1_eq checkedM109 s_23_34 1184 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
