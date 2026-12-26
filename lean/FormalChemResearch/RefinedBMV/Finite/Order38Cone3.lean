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

theorem fixed3_38_0 : Clearing.ClearedBound 38 3 0 := by
  apply wide_sound g30_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed3_38_1 : Clearing.ClearedBound 38 3 1 := by
  apply wide_sound g31_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed3_38_2 : Clearing.ClearedBound 38 3 2 := by
  apply wide_sound g32_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed3_38_3 : Clearing.ClearedBound 38 3 3 := by
  apply wide_sound g33_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed3_38_4 : Clearing.ClearedBound 38 3 4 := by
  apply wide_sound g34_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

theorem fixed3_38_5 : Clearing.ClearedBound 38 3 5 := by
  apply wide_sound g35_identity (k := 8) (f := ⟨344,45,45⟩) (d := 10) (e := 10) (by decide)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
