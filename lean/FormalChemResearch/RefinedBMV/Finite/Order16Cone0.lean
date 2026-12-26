module

public import FormalChemResearch.RefinedBMV.Finite.Grid00
public import FormalChemResearch.RefinedBMV.Finite.Grid01
public import FormalChemResearch.RefinedBMV.Finite.Grid02
public import FormalChemResearch.RefinedBMV.Finite.Grid03
public import FormalChemResearch.RefinedBMV.Finite.Grid04
public import FormalChemResearch.RefinedBMV.Finite.Grid05

public section
namespace FormalChemResearch.RefinedBMV.Finite

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem fixed0_16_0 : Clearing.ClearedBound 16 0 0 := by
  apply certify_sound (g00_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 1)
  decide +kernel

theorem fixed0_16_1 : Clearing.ClearedBound 16 0 1 := by
  apply certify_sound (g01_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 1)
  decide +kernel

theorem fixed0_16_2 : Clearing.ClearedBound 16 0 2 := by
  apply certify_sound (g02_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 2)
  decide +kernel

theorem fixed0_16_3 : Clearing.ClearedBound 16 0 3 := by
  apply certify_sound (g03_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 2)
  decide +kernel

theorem fixed0_16_4 : Clearing.ClearedBound 16 0 4 := by
  apply certify_sound (g04_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 2)
  decide +kernel

theorem fixed0_16_5 : Clearing.ClearedBound 16 0 5 := by
  apply certify_sound (g05_identity) (f := ⟨335,106,186⟩) (d := 0) (e := 3)
  decide +kernel

end FormalChemResearch.RefinedBMV.Finite
