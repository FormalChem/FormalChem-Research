module

public import FormalChemResearch.RefinedBMV.Stream.Cache
public import FormalChemResearch.RefinedBMV.Stream.Ready10
meta import FormalChemResearch.RefinedBMV.Stream.Ready10
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table10.Row47
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 6 => ⟨1,2,2,false⟩
  | 7 => ⟨1,2,2,false⟩
  | 8 => ⟨1,2,2,false⟩
  | 9 => ⟨1,2,2,false⟩
  | 10 => ⟨1,2,2,false⟩
  | 11 => ⟨1,2,2,false⟩
  | 12 => ⟨1,2,2,false⟩
  | 13 => ⟨1,2,2,false⟩
  | 14 => ⟨1,2,2,false⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates0 panel10Y 47 data

private theorem snapshot : (materialize rates0 panel10Y 47 data == batch) = true := by decide +kernel

private theorem part0 : part rates0 panel10Y 47 8 (partition batch)[0]! = true := by decide +kernel
private theorem part1 : part rates0 panel10Y 47 8 (partition batch)[1]! = true := by decide +kernel
private theorem part2 : part rates0 panel10Y 47 8 (partition batch)[2]! = true := by decide +kernel
private theorem part3 : part rates0 panel10Y 47 8 (partition batch)[3]! = true := by decide +kernel
private theorem part4 : part rates0 panel10Y 47 8 (partition batch)[4]! = true := by decide +kernel
private theorem part5 : part rates0 panel10Y 47 8 (partition batch)[5]! = true := by decide +kernel

theorem closed : Done rates0 panel10Y panel10 (fun _ _ => false) 47 :=
  prepared.partitioned (k := 8) (plan := plan) snapshot rfl (by decide +kernel) <|
    parts.cons part0 <|
    parts.cons part1 <|
    parts.cons part2 <|
    parts.cons part3 <|
    parts.cons part4 <|
    parts.cons part5 <|
    (show parts rates0 panel10Y 47 8 [] = true from rfl)

end FormalChemResearch.RefinedBMV.Stream.Table10.Row47
