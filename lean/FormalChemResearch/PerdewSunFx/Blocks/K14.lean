module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S300
public import FormalChemResearch.PerdewSunFx.Blocks.S301
public import FormalChemResearch.PerdewSunFx.Blocks.S302
public import FormalChemResearch.PerdewSunFx.Blocks.S303

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys14 : List ℕ := [30, 80, 130, 180, 230, 280, 330, 380, 430, 480, 530, 580, 630, 680, 730, 780, 830, 880, 930, 980, 1030, 1080, 1130, 1180]

theorem known14 : Covered keys14 := by
  refine extend (record checkedR00 checkedA05 mat1_eq checkedM105 s_0_30 30 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA05 mat1_eq checkedM105 s_1_30 80 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA05 mat1_eq checkedM105 s_2_30 130 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA05 mat1_eq checkedM105 s_3_30 180 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA05 mat1_eq checkedM105 s_4_30 230 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA05 mat1_eq checkedM105 s_5_30 280 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA05 mat1_eq checkedM105 s_6_30 330 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA05 mat1_eq checkedM105 s_7_30 380 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA05 mat1_eq checkedM105 s_8_30 430 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA05 mat1_eq checkedM105 s_9_30 480 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA05 mat1_eq checkedM105 s_10_30 530 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA05 mat1_eq checkedM105 s_11_30 580 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA05 mat1_eq checkedM105 s_12_30 630 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA05 mat1_eq checkedM105 s_13_30 680 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA05 mat1_eq checkedM105 s_14_30 730 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA05 mat1_eq checkedM105 s_15_30 780 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA05 mat1_eq checkedM105 s_16_30 830 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA05 mat1_eq checkedM105 s_17_30 880 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA05 mat1_eq checkedM105 s_18_30 930 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA05 mat1_eq checkedM105 s_19_30 980 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA05 mat1_eq checkedM105 s_20_30 1030 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA05 mat1_eq checkedM105 s_21_30 1080 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA05 mat1_eq checkedM105 s_22_30 1130 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA05 mat1_eq checkedM105 s_23_30 1180 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
