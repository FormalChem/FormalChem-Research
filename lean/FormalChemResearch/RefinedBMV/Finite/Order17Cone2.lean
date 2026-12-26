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

theorem fixed2_17_0 : Clearing.ClearedBound 17 2 0 := by
  apply certify_sound (g20_identity) (f := ⟨426,141,226⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed2_17_1 : Clearing.ClearedBound 17 2 1 := by
  apply certify_sound (g21_identity) (f := ⟨426,141,226⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed2_17_2 : Clearing.ClearedBound 17 2 2 := by
  apply certify_sound (g22_identity) (f := ⟨426,141,226⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed2_17_3 : Clearing.ClearedBound 17 2 3 := by
  apply certify_sound (g23_identity) (f := ⟨426,141,226⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed2_17_4 : Clearing.ClearedBound 17 2 4 := by
  apply certify_sound (g24_identity) (f := ⟨426,141,226⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed2_17_5 : Clearing.ClearedBound 17 2 5 := by
  apply certify_sound (g25_identity) (f := ⟨426,141,226⟩) (d := 4) (e := 4)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
