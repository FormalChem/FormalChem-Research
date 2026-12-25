module

public import FormalChemResearch.RefinedBMV.Finite.Grid20
public import FormalChemResearch.RefinedBMV.Finite.Grid21
public import FormalChemResearch.RefinedBMV.Finite.Grid22
public import FormalChemResearch.RefinedBMV.Finite.Grid23
public import FormalChemResearch.RefinedBMV.Finite.Grid24
public import FormalChemResearch.RefinedBMV.Finite.Grid25

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed2_15_0 : Clearing.ClearedBound 15 2 0 := by
  apply certify_sound (g20_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

theorem fixed2_15_1 : Clearing.ClearedBound 15 2 1 := by
  apply certify_sound (g21_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

theorem fixed2_15_2 : Clearing.ClearedBound 15 2 2 := by
  apply certify_sound (g22_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

theorem fixed2_15_3 : Clearing.ClearedBound 15 2 3 := by
  apply certify_sound (g23_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

theorem fixed2_15_4 : Clearing.ClearedBound 15 2 4 := by
  apply certify_sound (g24_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

theorem fixed2_15_5 : Clearing.ClearedBound 15 2 5 := by
  apply certify_sound (g25_identity) (f := ⟨396,131,206⟩) (d := 4) (e := 4)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
