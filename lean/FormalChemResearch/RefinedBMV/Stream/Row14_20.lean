module

public import FormalChemResearch.RefinedBMV.Stream.Ready14
meta import FormalChemResearch.RefinedBMV.Stream.Ready14
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table14.Row20
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 7 => ⟨1,2,2,false⟩
  | 8 => ⟨1,2,2,false⟩
  | 9 => ⟨1,2,2,false⟩
  | 10 => ⟨1,2,2,false⟩
  | 11 => ⟨1,2,2,false⟩
  | 12 => ⟨1,4,3,false⟩
  | 13 => ⟨1,4,3,false⟩
  | 14 => ⟨1,4,3,false⟩
  | 15 => ⟨1,4,3,false⟩
  | 16 => ⟨1,4,3,false⟩
  | 17 => ⟨1,4,3,false⟩
  | 18 => ⟨1,4,3,false⟩
  | 19 => ⟨1,4,3,false⟩
  | 20 => ⟨1,4,3,false⟩
  | 21 => ⟨1,4,3,false⟩
  | 22 => ⟨1,4,3,false⟩
  | 23 => ⟨1,4,3,false⟩
  | 24 => ⟨1,4,3,false⟩
  | 25 => ⟨1,4,3,false⟩
  | 26 => ⟨1,4,3,false⟩
  | 27 => ⟨1,4,3,false⟩
  | 28 => ⟨1,4,3,false⟩
  | 29 => ⟨1,4,3,false⟩
  | 30 => ⟨1,2,2,false⟩
  | 31 => ⟨1,2,2,false⟩
  | 32 => ⟨1,2,2,false⟩
  | 33 => ⟨1,2,2,false⟩
  | 34 => ⟨1,2,2,false⟩
  | 35 => ⟨1,2,2,false⟩
  | 36 => ⟨1,2,2,false⟩
  | 37 => ⟨1,2,2,false⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates4 panel14Y 20 data

private theorem snapshot : (materialize rates4 panel14Y 20 data == batch) = true := by decide +kernel

theorem closed : Done rates4 panel14Y panel14 (fun _ _ => false) 20 :=
  prepared.finish (plan := plan) snapshot (by decide +kernel)

end FormalChemResearch.RefinedBMV.Stream.Table14.Row20
