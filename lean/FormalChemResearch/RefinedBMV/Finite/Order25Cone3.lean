module

public import FormalChemResearch.RefinedBMV.Finite.Upper
public import FormalChemResearch.RefinedBMV.Finite.Grid30
public import FormalChemResearch.RefinedBMV.Finite.Grid31
public import FormalChemResearch.RefinedBMV.Finite.Grid32
public import FormalChemResearch.RefinedBMV.Finite.Grid33
public import FormalChemResearch.RefinedBMV.Finite.Grid34
public import FormalChemResearch.RefinedBMV.Finite.Grid35

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed3_25_0 : Clearing.ClearedBound 25 3 0 := by
  apply wide_sound g30_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed3_25_1 : Clearing.ClearedBound 25 3 1 := by
  apply wide_sound g31_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed3_25_2 : Clearing.ClearedBound 25 3 2 := by
  apply wide_sound g32_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed3_25_3 : Clearing.ClearedBound 25 3 3 := by
  apply wide_sound g33_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed3_25_4 : Clearing.ClearedBound 25 3 4 := by
  apply wide_sound g34_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

theorem fixed3_25_5 : Clearing.ClearedBound 25 3 5 := by
  apply wide_sound g35_identity (k := 5) (f := ⟨305,32,32⟩) (d := 7) (e := 7) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
