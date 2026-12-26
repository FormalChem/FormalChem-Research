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

theorem fixed2_39_0 : Clearing.ClearedBound 39 2 0 := by
  apply wide_sound g20_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed2_39_1 : Clearing.ClearedBound 39 2 1 := by
  apply wide_sound g21_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed2_39_2 : Clearing.ClearedBound 39 2 2 := by
  apply wide_sound g22_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed2_39_3 : Clearing.ClearedBound 39 2 3 := by
  apply wide_sound g23_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed2_39_4 : Clearing.ClearedBound 39 2 4 := by
  apply wide_sound g24_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed2_39_5 : Clearing.ClearedBound 39 2 5 := by
  apply wide_sound g25_identity (k := 8) (f := ⟨347,51,91⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
