module

public import FormalChemResearch.PerdewSunFx.CurveRoot
public import FormalChemResearch.PerdewSunFx.Blocks.Q0
public import FormalChemResearch.PerdewSunFx.Blocks.Q1
public import FormalChemResearch.PerdewSunFx.Blocks.Q2
public import FormalChemResearch.PerdewSunFx.Blocks.Q3
public import FormalChemResearch.PerdewSunFx.Blocks.Q4
public import FormalChemResearch.PerdewSunFx.Blocks.Q5
public import FormalChemResearch.PerdewSunFx.Blocks.Q6
public import FormalChemResearch.PerdewSunFx.Blocks.Q7
public import FormalChemResearch.PerdewSunFx.Blocks.Q8
public import FormalChemResearch.PerdewSunFx.Blocks.Q9

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
open Partition
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def varied : List ℕ := [40, 90, 291, 443, 494, 545, 648, 649, 768, 910]

theorem varied_ok : Covered varied := by
  refine extend (curve_record checkedR00 checkedA15 mat1_eq checkedM115
    curve0_valid 40 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR01 checkedA15 mat1_eq checkedM115
    curve1_valid 90 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR05 checkedA16 mat1_eq checkedM116
    curve2_valid 291 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR08 checkedA18 mat1_eq checkedM118
    curve3_valid 443 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR09 checkedA19 mat1_eq checkedM119
    curve4_valid 494 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR10 checkedA20 mat1_eq checkedM120
    curve5_valid 545 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR12 checkedA23 mat1_eq checkedM123
    curve6_valid 648 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR12 checkedA24 mat1_eq checkedM124
    curve7_valid 649 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR15 checkedA18 mat0_eq checkedM018
    curve8_valid 768 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (curve_record checkedR18 checkedA10 mat0_eq checkedM010
    curve9_valid 910 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
