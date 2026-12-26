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

theorem fixed2_47_0 : Clearing.ClearedBound 47 2 0 := by
  apply wide_sound g20_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_47_1 : Clearing.ClearedBound 47 2 1 := by
  apply wide_sound g21_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_47_2 : Clearing.ClearedBound 47 2 2 := by
  apply wide_sound g22_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_47_3 : Clearing.ClearedBound 47 2 3 := by
  apply wide_sound g23_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_47_4 : Clearing.ClearedBound 47 2 4 := by
  apply wide_sound g24_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

theorem fixed2_47_5 : Clearing.ClearedBound 47 2 5 := by
  apply wide_sound g25_identity (k := 10) (f := ⟨371,59,109⟩) (d := 12) (e := 12) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
