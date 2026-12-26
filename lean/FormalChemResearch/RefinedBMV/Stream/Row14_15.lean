module

public import FormalChemResearch.RefinedBMV.Stream.Cache
public import FormalChemResearch.RefinedBMV.Stream.Ready14
meta import FormalChemResearch.RefinedBMV.Stream.Ready14
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table14.Row15
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 10 => ⟨1,2,2,false⟩
  | 11 => ⟨1,2,2,false⟩
  | 12 => ⟨1,2,2,false⟩
  | 13 => ⟨1,2,2,false⟩
  | 14 => ⟨1,2,2,false⟩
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
  | 30 => ⟨1,4,3,false⟩
  | 31 => ⟨1,4,3,false⟩
  | 32 => ⟨1,4,3,false⟩
  | 33 => ⟨1,2,2,false⟩
  | 34 => ⟨1,2,2,false⟩
  | 35 => ⟨1,2,2,false⟩
  | 36 => ⟨1,2,2,false⟩
  | 37 => ⟨1,2,2,false⟩
  | 38 => ⟨1,2,2,false⟩
  | 39 => ⟨1,2,2,false⟩
  | 40 => ⟨1,2,2,false⟩
  | 41 => ⟨1,2,2,false⟩
  | 42 => ⟨1,2,2,false⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates4 panel14Y 15 data

private theorem snapshot : (materialize rates4 panel14Y 15 data == batch) = true := by decide +kernel

private theorem part0 : part rates4 panel14Y 15 16 (partition batch)[0]! = true := by decide +kernel
private theorem part1 : part rates4 panel14Y 15 16 (partition batch)[1]! = true := by decide +kernel
private theorem part2 : part rates4 panel14Y 15 16 (partition batch)[2]! = true := by decide +kernel
private theorem part3 : part rates4 panel14Y 15 16 (partition batch)[3]! = true := by decide +kernel
private theorem part4 : part rates4 panel14Y 15 16 (partition batch)[4]! = true := by decide +kernel
private theorem part5 : part rates4 panel14Y 15 16 (partition batch)[5]! = true := by decide +kernel

theorem closed : Done rates4 panel14Y panel14 (fun _ _ => false) 15 :=
  prepared.partitioned (k := 16) (plan := plan) snapshot rfl (by decide +kernel) <|
    parts.cons part0 <|
    parts.cons part1 <|
    parts.cons part2 <|
    parts.cons part3 <|
    parts.cons part4 <|
    parts.cons part5 <|
    (show parts rates4 panel14Y 15 16 [] = true from rfl)

end FormalChemResearch.RefinedBMV.Stream.Table14.Row15
