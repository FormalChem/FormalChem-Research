module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S421
public import FormalChemResearch.PerdewSunFx.Blocks.S422
public import FormalChemResearch.PerdewSunFx.Blocks.S430
public import FormalChemResearch.PerdewSunFx.Blocks.S431

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys26 : List ℕ := [692, 742, 792, 842, 892, 942, 992, 1042, 1092, 1142, 1192, 493, 543, 593, 643, 693, 743, 793, 843, 893, 943, 993, 1043]

theorem known26 : Covered keys26 := by
  refine extend (record checkedR13 checkedA17 mat1_eq checkedM117 s_13_42 692 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA17 mat1_eq checkedM117 s_14_42 742 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA17 mat1_eq checkedM117 s_15_42 792 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA17 mat1_eq checkedM117 s_16_42 842 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA17 mat1_eq checkedM117 s_17_42 892 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA17 mat1_eq checkedM117 s_18_42 942 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA17 mat1_eq checkedM117 s_19_42 992 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA17 mat1_eq checkedM117 s_20_42 1042 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA17 mat1_eq checkedM117 s_21_42 1092 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA17 mat1_eq checkedM117 s_22_42 1142 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA17 mat1_eq checkedM117 s_23_42 1192 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA18 mat1_eq checkedM118 s_9_43 493 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA18 mat1_eq checkedM118 s_10_43 543 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA18 mat1_eq checkedM118 s_11_43 593 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA18 mat1_eq checkedM118 s_12_43 643 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA18 mat1_eq checkedM118 s_13_43 693 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA18 mat1_eq checkedM118 s_14_43 743 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA18 mat1_eq checkedM118 s_15_43 793 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA18 mat1_eq checkedM118 s_16_43 843 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA18 mat1_eq checkedM118 s_17_43 893 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA18 mat1_eq checkedM118 s_18_43 943 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA18 mat1_eq checkedM118 s_19_43 993 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA18 mat1_eq checkedM118 s_20_43 1043 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
