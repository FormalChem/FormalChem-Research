module

public import FormalChemResearch.RefinedBMV.Stream.Cache
public import FormalChemResearch.RefinedBMV.Stream.Ready15
meta import FormalChemResearch.RefinedBMV.Stream.Ready15
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table15.Row17
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 9 => ⟨1,2,2,false⟩
  | 10 => ⟨1,2,2,false⟩
  | 11 => ⟨1,2,2,false⟩
  | 12 => ⟨1,3,2,false⟩
  | 13 => ⟨1,4,3,false⟩
  | 14 => ⟨1,4,3,false⟩
  | 15 => ⟨1,4,3,false⟩
  | 16 => ⟨1,4,3,false⟩
  | 17 => ⟨1,5,4,false⟩
  | 18 => ⟨1,5,4,false⟩
  | 19 => ⟨1,5,4,false⟩
  | 20 => ⟨1,7,6,false⟩
  | 21 => ⟨1,7,6,false⟩
  | 22 => ⟨1,7,6,false⟩
  | 23 => ⟨1,7,6,false⟩
  | 24 => ⟨1,7,6,false⟩
  | 25 => ⟨1,7,6,false⟩
  | 26 => ⟨1,7,6,false⟩
  | 27 => ⟨1,7,6,false⟩
  | 28 => ⟨1,7,6,false⟩
  | 29 => ⟨1,7,6,false⟩
  | 30 => ⟨1,5,4,false⟩
  | 31 => ⟨1,5,4,false⟩
  | 32 => ⟨1,5,4,false⟩
  | 33 => ⟨1,5,4,false⟩
  | 34 => ⟨1,5,4,false⟩
  | 35 => ⟨1,5,4,false⟩
  | 36 => ⟨1,5,4,false⟩
  | 37 => ⟨1,4,3,false⟩
  | 38 => ⟨1,4,3,false⟩
  | 39 => ⟨1,4,3,false⟩
  | 40 => ⟨1,4,3,false⟩
  | 41 => ⟨1,4,3,false⟩
  | 42 => ⟨1,4,3,false⟩
  | 43 => ⟨1,2,2,false⟩
  | 44 => ⟨1,2,2,false⟩
  | 45 => ⟨1,2,2,false⟩
  | 46 => ⟨1,2,2,false⟩
  | 47 => ⟨1,2,2,false⟩
  | 48 => ⟨1,2,2,false⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates5 panel15Y 17 data

private theorem snapshot : (materialize rates5 panel15Y 17 data == batch) = true := by decide +kernel

private theorem part0 : part rates5 panel15Y 17 17 (partition batch)[0]! = true := by decide +kernel
private theorem part1 : part rates5 panel15Y 17 17 (partition batch)[1]! = true := by decide +kernel
private theorem part2 : part rates5 panel15Y 17 17 (partition batch)[2]! = true := by decide +kernel
private theorem part3 : part rates5 panel15Y 17 17 (partition batch)[3]! = true := by decide +kernel
private theorem part4 : part rates5 panel15Y 17 17 (partition batch)[4]! = true := by decide +kernel
private theorem part5 : part rates5 panel15Y 17 17 (partition batch)[5]! = true := by decide +kernel

theorem closed : Done rates5 panel15Y panel15 (fun _ _ => false) 17 :=
  prepared.partitioned (k := 17) (plan := plan) snapshot rfl (by decide +kernel) <|
    parts.cons part0 <|
    parts.cons part1 <|
    parts.cons part2 <|
    parts.cons part3 <|
    parts.cons part4 <|
    parts.cons part5 <|
    (show parts rates5 panel15Y 17 17 [] = true from rfl)

end FormalChemResearch.RefinedBMV.Stream.Table15.Row17
