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

theorem fixed0_47_0 : Clearing.ClearedBound 47 0 0 := by
  apply wide_sound g00_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_47_1 : Clearing.ClearedBound 47 0 1 := by
  apply wide_sound g01_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_47_2 : Clearing.ClearedBound 47 0 2 := by
  apply wide_sound g02_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 2) (by decide)
  decide +kernel

theorem fixed0_47_3 : Clearing.ClearedBound 47 0 3 := by
  apply wide_sound g03_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 3) (by decide)
  decide +kernel

theorem fixed0_47_4 : Clearing.ClearedBound 47 0 4 := by
  apply wide_sound g04_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 3) (by decide)
  decide +kernel

theorem fixed0_47_5 : Clearing.ClearedBound 47 0 5 := by
  apply wide_sound g05_identity (k := 10) (f := ⟨371,54,104⟩) (d := 0) (e := 5) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
