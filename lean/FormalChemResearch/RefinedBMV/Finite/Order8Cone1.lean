module

public import FormalChemResearch.RefinedBMV.Finite.Grid10
public import FormalChemResearch.RefinedBMV.Finite.Grid11
public import FormalChemResearch.RefinedBMV.Finite.Grid12
public import FormalChemResearch.RefinedBMV.Finite.Grid13
public import FormalChemResearch.RefinedBMV.Finite.Grid14
public import FormalChemResearch.RefinedBMV.Finite.Grid15

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed1_8_0 : Clearing.ClearedBound 8 1 0 := by
  apply certify_sound (g10_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

theorem fixed1_8_1 : Clearing.ClearedBound 8 1 1 := by
  apply certify_sound (g11_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

theorem fixed1_8_2 : Clearing.ClearedBound 8 1 2 := by
  apply certify_sound (g12_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

theorem fixed1_8_3 : Clearing.ClearedBound 8 1 3 := by
  apply certify_sound (g13_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

theorem fixed1_8_4 : Clearing.ClearedBound 8 1 4 := by
  apply certify_sound (g14_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

theorem fixed1_8_5 : Clearing.ClearedBound 8 1 5 := by
  apply certify_sound (g15_identity) (f := ⟨215,66,106⟩) (d := 2) (e := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
