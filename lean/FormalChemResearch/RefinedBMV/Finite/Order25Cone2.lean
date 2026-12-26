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

theorem fixed2_25_0 : Clearing.ClearedBound 25 2 0 := by
  apply wide_sound g20_identity (k := 5) (f := ⟨305,37,62⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed2_25_1 : Clearing.ClearedBound 25 2 1 := by
  apply wide_sound g21_identity (k := 5) (f := ⟨305,37,62⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed2_25_2 : Clearing.ClearedBound 25 2 2 := by
  apply wide_sound g22_identity (k := 5) (f := ⟨305,37,62⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed2_25_3 : Clearing.ClearedBound 25 2 3 := by
  apply wide_sound g23_identity (k := 5) (f := ⟨305,37,62⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed2_25_4 : Clearing.ClearedBound 25 2 4 := by
  apply wide_sound g24_identity (k := 5) (f := ⟨305,37,62⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed2_25_5 : Clearing.ClearedBound 25 2 5 := by
  apply wide_sound g25_identity (k := 5) (f := ⟨305,37,62⟩) (d := 6) (e := 6) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
