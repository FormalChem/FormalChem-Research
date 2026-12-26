module

public import FormalChemResearch.RefinedBMV.Finite.Upper
public import FormalChemResearch.RefinedBMV.Finite.Grid00
public import FormalChemResearch.RefinedBMV.Finite.Grid01
public import FormalChemResearch.RefinedBMV.Finite.Grid02
public import FormalChemResearch.RefinedBMV.Finite.Grid03
public import FormalChemResearch.RefinedBMV.Finite.Grid04
public import FormalChemResearch.RefinedBMV.Finite.Grid05

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed0_29_0 : Clearing.ClearedBound 29 0 0 := by
  apply wide_sound g00_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 1) (by decide)
  decide +kernel

theorem fixed0_29_1 : Clearing.ClearedBound 29 0 1 := by
  apply wide_sound g01_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_29_2 : Clearing.ClearedBound 29 0 2 := by
  apply wide_sound g02_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_29_3 : Clearing.ClearedBound 29 0 3 := by
  apply wide_sound g03_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_29_4 : Clearing.ClearedBound 29 0 4 := by
  apply wide_sound g04_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 3) (by decide)
  decide +kernel

theorem fixed0_29_5 : Clearing.ClearedBound 29 0 5 := by
  apply wide_sound g05_identity (k := 6) (f := ⟨317,36,66⟩) (d := 0) (e := 4) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
