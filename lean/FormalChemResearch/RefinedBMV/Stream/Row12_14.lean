module

public import FormalChemResearch.RefinedBMV.Stream.Cache
public import FormalChemResearch.RefinedBMV.Stream.Ready12
meta import FormalChemResearch.RefinedBMV.Stream.Ready12
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table12.Row14
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 11 => ⟨1,2,2,false⟩
  | 12 => ⟨1,2,2,false⟩
  | 13 => ⟨1,2,2,false⟩
  | 14 => ⟨1,2,2,false⟩
  | 15 => ⟨1,2,2,false⟩
  | 16 => ⟨1,2,2,false⟩
  | 17 => ⟨1,2,2,false⟩
  | 18 => ⟨1,2,2,false⟩
  | 19 => ⟨1,2,2,false⟩
  | 20 => ⟨1,2,2,false⟩
  | 21 => ⟨1,2,2,false⟩
  | 22 => ⟨1,2,2,false⟩
  | 23 => ⟨1,2,2,false⟩
  | 24 => ⟨1,2,2,false⟩
  | 25 => ⟨1,2,2,false⟩
  | 26 => ⟨1,2,2,false⟩
  | 27 => ⟨1,2,2,false⟩
  | 28 => ⟨1,2,2,false⟩
  | 29 => ⟨1,2,2,false⟩
  | 30 => ⟨1,2,2,false⟩
  | 31 => ⟨1,2,2,false⟩
  | 32 => ⟨1,2,2,false⟩
  | 33 => ⟨1,2,2,false⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates0 panel12Y 14 data

private theorem snapshot : (materialize rates0 panel12Y 14 data == batch) = true := by decide +kernel

private theorem part0 : part rates0 panel12Y 14 17 (partition batch)[0]! = true := by decide +kernel
private theorem part1 : part rates0 panel12Y 14 17 (partition batch)[1]! = true := by decide +kernel
private theorem part2 : part rates0 panel12Y 14 17 (partition batch)[2]! = true := by decide +kernel
private theorem part3 : part rates0 panel12Y 14 17 (partition batch)[3]! = true := by decide +kernel
private theorem part4 : part rates0 panel12Y 14 17 (partition batch)[4]! = true := by decide +kernel
private theorem part5 : part rates0 panel12Y 14 17 (partition batch)[5]! = true := by decide +kernel

theorem closed : Done rates0 panel12Y panel12 (fun _ _ => false) 14 :=
  prepared.partitioned (k := 17) (plan := plan) snapshot rfl (by decide +kernel) <|
    parts.cons part0 <|
    parts.cons part1 <|
    parts.cons part2 <|
    parts.cons part3 <|
    parts.cons part4 <|
    parts.cons part5 <|
    (show parts rates0 panel12Y 14 17 [] = true from rfl)

end FormalChemResearch.RefinedBMV.Stream.Table12.Row14
