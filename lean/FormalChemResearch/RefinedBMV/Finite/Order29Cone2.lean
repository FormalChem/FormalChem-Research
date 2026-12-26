module

public import FormalChemResearch.RefinedBMV.Finite.Upper
public import FormalChemResearch.RefinedBMV.Finite.Grid20
public import FormalChemResearch.RefinedBMV.Finite.Grid21
public import FormalChemResearch.RefinedBMV.Finite.Grid22
public import FormalChemResearch.RefinedBMV.Finite.Grid23
public import FormalChemResearch.RefinedBMV.Finite.Grid24
public import FormalChemResearch.RefinedBMV.Finite.Grid25

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed2_29_0 : Clearing.ClearedBound 29 2 0 := by
  apply wide_sound g20_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

theorem fixed2_29_1 : Clearing.ClearedBound 29 2 1 := by
  apply wide_sound g21_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

theorem fixed2_29_2 : Clearing.ClearedBound 29 2 2 := by
  apply wide_sound g22_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

theorem fixed2_29_3 : Clearing.ClearedBound 29 2 3 := by
  apply wide_sound g23_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

theorem fixed2_29_4 : Clearing.ClearedBound 29 2 4 := by
  apply wide_sound g24_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

theorem fixed2_29_5 : Clearing.ClearedBound 29 2 5 := by
  apply wide_sound g25_identity (k := 6) (f := ⟨317,41,71⟩) (d := 8) (e := 8) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
