module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S250
public import FormalChemResearch.PerdewSunFx.Blocks.S251
public import FormalChemResearch.PerdewSunFx.Blocks.S260
public import FormalChemResearch.PerdewSunFx.Blocks.S261

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys00 : List ℕ := [25, 75, 125, 175, 225, 275, 325, 375, 425, 475, 525, 575, 26, 76, 126, 176, 226, 276, 326, 376, 426, 476, 526, 576]

theorem known00 : Covered keys00 := by
  refine extend (record checkedR00 checkedA00 mat1_eq checkedM100 s_0_25 25 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA00 mat1_eq checkedM100 s_1_25 75 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA00 mat1_eq checkedM100 s_2_25 125 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA00 mat1_eq checkedM100 s_3_25 175 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA00 mat1_eq checkedM100 s_4_25 225 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA00 mat1_eq checkedM100 s_5_25 275 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA00 mat1_eq checkedM100 s_6_25 325 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA00 mat1_eq checkedM100 s_7_25 375 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA00 mat1_eq checkedM100 s_8_25 425 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA00 mat1_eq checkedM100 s_9_25 475 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA00 mat1_eq checkedM100 s_10_25 525 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA00 mat1_eq checkedM100 s_11_25 575 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR00 checkedA01 mat1_eq checkedM101 s_0_26 26 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA01 mat1_eq checkedM101 s_1_26 76 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA01 mat1_eq checkedM101 s_2_26 126 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA01 mat1_eq checkedM101 s_3_26 176 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA01 mat1_eq checkedM101 s_4_26 226 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA01 mat1_eq checkedM101 s_5_26 276 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA01 mat1_eq checkedM101 s_6_26 326 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA01 mat1_eq checkedM101 s_7_26 376 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA01 mat1_eq checkedM101 s_8_26 426 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA01 mat1_eq checkedM101 s_9_26 476 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA01 mat1_eq checkedM101 s_10_26 526 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA01 mat1_eq checkedM101 s_11_26 576 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
