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

theorem fixed0_28_0 : Clearing.ClearedBound 28 0 0 := by
  apply wide_sound g00_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 1) (by decide)
  decide +kernel

theorem fixed0_28_1 : Clearing.ClearedBound 28 0 1 := by
  apply wide_sound g01_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_28_2 : Clearing.ClearedBound 28 0 2 := by
  apply wide_sound g02_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_28_3 : Clearing.ClearedBound 28 0 3 := by
  apply wide_sound g03_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_28_4 : Clearing.ClearedBound 28 0 4 := by
  apply wide_sound g04_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 3) (by decide)
  decide +kernel

theorem fixed0_28_5 : Clearing.ClearedBound 28 0 5 := by
  apply wide_sound g05_identity (k := 6) (f := ⟨314,35,65⟩) (d := 0) (e := 4) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
