module

public import FormalChemResearch.RefinedBMV.Finite.Grid30
public import FormalChemResearch.RefinedBMV.Finite.Grid31
public import FormalChemResearch.RefinedBMV.Finite.Grid32
public import FormalChemResearch.RefinedBMV.Finite.Grid33
public import FormalChemResearch.RefinedBMV.Finite.Grid34
public import FormalChemResearch.RefinedBMV.Finite.Grid35

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed3_18_0 : Clearing.ClearedBound 18 3 0 := by
  apply certify_sound (g30_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed3_18_1 : Clearing.ClearedBound 18 3 1 := by
  apply certify_sound (g31_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed3_18_2 : Clearing.ClearedBound 18 3 2 := by
  apply certify_sound (g32_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed3_18_3 : Clearing.ClearedBound 18 3 3 := by
  apply certify_sound (g33_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed3_18_4 : Clearing.ClearedBound 18 3 4 := by
  apply certify_sound (g34_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

theorem fixed3_18_5 : Clearing.ClearedBound 18 3 5 := by
  apply certify_sound (g35_identity) (f := ⟨283,116,116⟩) (d := 5) (e := 5)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
