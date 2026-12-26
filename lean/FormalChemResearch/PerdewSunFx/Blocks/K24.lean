module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S400
public import FormalChemResearch.PerdewSunFx.Blocks.S401
public import FormalChemResearch.PerdewSunFx.Blocks.S402
public import FormalChemResearch.PerdewSunFx.Blocks.S403

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys24 : List ℕ := [140, 190, 240, 290, 340, 390, 440, 490, 540, 590, 640, 690, 740, 790, 840, 890, 940, 990, 1040, 1090, 1140, 1190]

theorem known24 : Covered keys24 := by
  refine extend (record checkedR02 checkedA15 mat1_eq checkedM115 s_2_40 140 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA15 mat1_eq checkedM115 s_3_40 190 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA15 mat1_eq checkedM115 s_4_40 240 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA15 mat1_eq checkedM115 s_5_40 290 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA15 mat1_eq checkedM115 s_6_40 340 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA15 mat1_eq checkedM115 s_7_40 390 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA15 mat1_eq checkedM115 s_8_40 440 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA15 mat1_eq checkedM115 s_9_40 490 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA15 mat1_eq checkedM115 s_10_40 540 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA15 mat1_eq checkedM115 s_11_40 590 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA15 mat1_eq checkedM115 s_12_40 640 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA15 mat1_eq checkedM115 s_13_40 690 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA15 mat1_eq checkedM115 s_14_40 740 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA15 mat1_eq checkedM115 s_15_40 790 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA15 mat1_eq checkedM115 s_16_40 840 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA15 mat1_eq checkedM115 s_17_40 890 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA15 mat1_eq checkedM115 s_18_40 940 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA15 mat1_eq checkedM115 s_19_40 990 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA15 mat1_eq checkedM115 s_20_40 1040 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA15 mat1_eq checkedM115 s_21_40 1090 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA15 mat1_eq checkedM115 s_22_40 1140 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA15 mat1_eq checkedM115 s_23_40 1190 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
