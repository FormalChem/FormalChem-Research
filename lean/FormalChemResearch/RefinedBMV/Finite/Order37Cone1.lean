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

theorem fixed1_37_0 : Clearing.ClearedBound 37 1 0 := by
  apply wide_sound g10_identity (k := 8) (f := ⟨341,44,84⟩) (d := 2) (e := 2) (by decide)
  decide +kernel

theorem fixed1_37_1 : Clearing.ClearedBound 37 1 1 := by
  apply wide_sound g11_identity (k := 8) (f := ⟨341,44,84⟩) (d := 2) (e := 2) (by decide)
  decide +kernel

theorem fixed1_37_2 : Clearing.ClearedBound 37 1 2 := by
  apply wide_sound g12_identity (k := 8) (f := ⟨341,44,84⟩) (d := 2) (e := 2) (by decide)
  decide +kernel

theorem fixed1_37_3 : Clearing.ClearedBound 37 1 3 := by
  apply wide_sound g13_identity (k := 8) (f := ⟨341,44,84⟩) (d := 3) (e := 3) (by decide)
  decide +kernel

theorem fixed1_37_4 : Clearing.ClearedBound 37 1 4 := by
  apply wide_sound g14_identity (k := 8) (f := ⟨341,44,84⟩) (d := 3) (e := 3) (by decide)
  decide +kernel

theorem fixed1_37_5 : Clearing.ClearedBound 37 1 5 := by
  apply wide_sound g15_identity (k := 8) (f := ⟨341,44,84⟩) (d := 5) (e := 5) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
