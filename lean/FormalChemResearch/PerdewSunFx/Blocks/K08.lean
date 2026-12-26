module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S210
public import FormalChemResearch.PerdewSunFx.Blocks.S211
public import FormalChemResearch.PerdewSunFx.Blocks.S220
public import FormalChemResearch.PerdewSunFx.Blocks.S221

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys08 : List ℕ := [721, 771, 821, 871, 921, 971, 1021, 1071, 1121, 1171, 722, 772, 822, 872, 922, 972, 1022, 1072, 1122, 1172]

theorem known08 : Covered keys08 := by
  refine extend (record checkedR14 checkedA21 mat0_eq checkedM021 s_14_21 721 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA21 mat0_eq checkedM021 s_15_21 771 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA21 mat0_eq checkedM021 s_16_21 821 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA21 mat0_eq checkedM021 s_17_21 871 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA21 mat0_eq checkedM021 s_18_21 921 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA21 mat0_eq checkedM021 s_19_21 971 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA21 mat0_eq checkedM021 s_20_21 1021 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA21 mat0_eq checkedM021 s_21_21 1071 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA21 mat0_eq checkedM021 s_22_21 1121 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA21 mat0_eq checkedM021 s_23_21 1171 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA22 mat0_eq checkedM022 s_14_22 722 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA22 mat0_eq checkedM022 s_15_22 772 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA22 mat0_eq checkedM022 s_16_22 822 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA22 mat0_eq checkedM022 s_17_22 872 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA22 mat0_eq checkedM022 s_18_22 922 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA22 mat0_eq checkedM022 s_19_22 972 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA22 mat0_eq checkedM022 s_20_22 1022 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA22 mat0_eq checkedM022 s_21_22 1072 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA22 mat0_eq checkedM022 s_22_22 1122 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA22 mat0_eq checkedM022 s_23_22 1172 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
