module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S150
public import FormalChemResearch.PerdewSunFx.Blocks.S151
public import FormalChemResearch.PerdewSunFx.Blocks.S160
public import FormalChemResearch.PerdewSunFx.Blocks.S161

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys05 : List ℕ := [865, 915, 965, 1015, 1065, 1115, 1165, 816, 866, 916, 966, 1016, 1066, 1116, 1166]

theorem known05 : Covered keys05 := by
  refine extend (record checkedR17 checkedA15 mat0_eq checkedM015 s_17_15 865 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA15 mat0_eq checkedM015 s_18_15 915 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA15 mat0_eq checkedM015 s_19_15 965 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA15 mat0_eq checkedM015 s_20_15 1015 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA15 mat0_eq checkedM015 s_21_15 1065 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA15 mat0_eq checkedM015 s_22_15 1115 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA15 mat0_eq checkedM015 s_23_15 1165 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA16 mat0_eq checkedM016 s_16_16 816 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA16 mat0_eq checkedM016 s_17_16 866 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA16 mat0_eq checkedM016 s_18_16 916 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA16 mat0_eq checkedM016 s_19_16 966 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA16 mat0_eq checkedM016 s_20_16 1016 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA16 mat0_eq checkedM016 s_21_16 1066 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA16 mat0_eq checkedM016 s_22_16 1116 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA16 mat0_eq checkedM016 s_23_16 1166 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
