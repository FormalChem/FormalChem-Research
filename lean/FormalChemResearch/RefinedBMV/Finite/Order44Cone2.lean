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

theorem fixed2_44_0 : Clearing.ClearedBound 44 2 0 := by
  apply wide_sound g20_identity (k := 9) (f := ⟨362,56,101⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_44_1 : Clearing.ClearedBound 44 2 1 := by
  apply wide_sound g21_identity (k := 9) (f := ⟨362,56,101⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_44_2 : Clearing.ClearedBound 44 2 2 := by
  apply wide_sound g22_identity (k := 9) (f := ⟨362,56,101⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_44_3 : Clearing.ClearedBound 44 2 3 := by
  apply wide_sound g23_identity (k := 9) (f := ⟨362,56,101⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_44_4 : Clearing.ClearedBound 44 2 4 := by
  apply wide_sound g24_identity (k := 9) (f := ⟨362,56,101⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_44_5 : Clearing.ClearedBound 44 2 5 := by
  apply wide_sound g25_identity (k := 9) (f := ⟨362,56,101⟩) (d := 11) (e := 11) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
