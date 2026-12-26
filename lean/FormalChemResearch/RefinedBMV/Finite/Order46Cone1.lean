module

public import FormalChemResearch.RefinedBMV.Finite.Upper
public import FormalChemResearch.RefinedBMV.Finite.Grid10
public import FormalChemResearch.RefinedBMV.Finite.Grid11
public import FormalChemResearch.RefinedBMV.Finite.Grid12
public import FormalChemResearch.RefinedBMV.Finite.Grid13
public import FormalChemResearch.RefinedBMV.Finite.Grid14
public import FormalChemResearch.RefinedBMV.Finite.Grid15

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed1_46_0 : Clearing.ClearedBound 46 1 0 := by
  apply wide_sound g10_identity (k := 10) (f := ⟨368,53,103⟩) (d := 2) (e := 2) (by decide)
  decide +kernel

theorem fixed1_46_1 : Clearing.ClearedBound 46 1 1 := by
  apply wide_sound g11_identity (k := 10) (f := ⟨368,53,103⟩) (d := 2) (e := 2) (by decide)
  decide +kernel

theorem fixed1_46_2 : Clearing.ClearedBound 46 1 2 := by
  apply wide_sound g12_identity (k := 10) (f := ⟨368,53,103⟩) (d := 3) (e := 3) (by decide)
  decide +kernel

theorem fixed1_46_3 : Clearing.ClearedBound 46 1 3 := by
  apply wide_sound g13_identity (k := 10) (f := ⟨368,53,103⟩) (d := 3) (e := 3) (by decide)
  decide +kernel

theorem fixed1_46_4 : Clearing.ClearedBound 46 1 4 := by
  apply wide_sound g14_identity (k := 10) (f := ⟨368,53,103⟩) (d := 4) (e := 4) (by decide)
  decide +kernel

theorem fixed1_46_5 : Clearing.ClearedBound 46 1 5 := by
  apply wide_sound g15_identity (k := 10) (f := ⟨368,53,103⟩) (d := 5) (e := 5) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
