module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S130
public import FormalChemResearch.PerdewSunFx.Blocks.S131
public import FormalChemResearch.PerdewSunFx.Blocks.S140
public import FormalChemResearch.PerdewSunFx.Blocks.S141

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys04 : List ℕ := [863, 913, 963, 1013, 1063, 1113, 1163, 864, 914, 964, 1014, 1064, 1114, 1164]

theorem known04 : Covered keys04 := by
  refine extend (record checkedR17 checkedA13 mat0_eq checkedM013 s_17_13 863 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA13 mat0_eq checkedM013 s_18_13 913 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA13 mat0_eq checkedM013 s_19_13 963 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA13 mat0_eq checkedM013 s_20_13 1013 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA13 mat0_eq checkedM013 s_21_13 1063 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA13 mat0_eq checkedM013 s_22_13 1113 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA13 mat0_eq checkedM013 s_23_13 1163 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA14 mat0_eq checkedM014 s_17_14 864 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA14 mat0_eq checkedM014 s_18_14 914 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA14 mat0_eq checkedM014 s_19_14 964 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA14 mat0_eq checkedM014 s_20_14 1014 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA14 mat0_eq checkedM014 s_21_14 1064 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA14 mat0_eq checkedM014 s_22_14 1114 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA14 mat0_eq checkedM014 s_23_14 1164 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
