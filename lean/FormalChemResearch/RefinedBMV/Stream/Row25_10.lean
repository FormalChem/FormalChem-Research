module

public import FormalChemResearch.RefinedBMV.Stream.Suffix
public import FormalChemResearch.RefinedBMV.Stream.Ready25
meta import FormalChemResearch.RefinedBMV.Stream.Ready25
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table25.Row10
open Newton Sweep Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 48000
set_option Elab.async false

private def plan : ℕ → Cut
  | 10 => ⟨1,1,1,true⟩
  | 11 => ⟨1,1,1,true⟩
  | 12 => ⟨1,1,1,true⟩
  | 13 => ⟨1,1,1,true⟩
  | 14 => ⟨1,1,1,true⟩
  | 15 => ⟨1,1,1,true⟩
  | 16 => ⟨1,1,1,true⟩
  | 17 => ⟨1,1,1,true⟩
  | 18 => ⟨1,1,1,true⟩
  | 19 => ⟨1,1,1,true⟩
  | 20 => ⟨1,1,1,true⟩
  | 21 => ⟨1,1,1,true⟩
  | 22 => ⟨1,1,1,true⟩
  | 23 => ⟨1,1,1,true⟩
  | _ => ⟨1,1,1,false⟩

private noncomputable def batch : Batch := eval% materialize rates11 panel25Y 10 data

private theorem snapshot : (materialize rates11 panel25Y 10 data == batch) = true := by decide +kernel

private theorem tail0 : straight rates11 panel25Y 10 24 batch[0]! = true := by decide +kernel
private theorem tail1 : straight rates11 panel25Y 10 24 batch[1]! = true := by decide +kernel
private theorem tail2 : straight rates11 panel25Y 10 24 batch[2]! = true := by decide +kernel
private theorem tail3 : straight rates11 panel25Y 10 24 batch[3]! = true := by decide +kernel
private theorem tail4 : straight rates11 panel25Y 10 24 batch[4]! = true := by decide +kernel
private theorem tail5 : straight rates11 panel25Y 10 24 batch[5]! = true := by decide +kernel
private theorem tail6 : straight rates11 panel25Y 10 24 batch[6]! = true := by decide +kernel
private theorem tail7 : straight rates11 panel25Y 10 24 batch[7]! = true := by decide +kernel
private theorem tail8 : straight rates11 panel25Y 10 24 batch[8]! = true := by decide +kernel
private theorem tail9 : straight rates11 panel25Y 10 24 batch[9]! = true := by decide +kernel
private theorem tail10 : straight rates11 panel25Y 10 24 batch[10]! = true := by decide +kernel
private theorem tail11 : straight rates11 panel25Y 10 24 batch[11]! = true := by decide +kernel
private theorem tail12 : straight rates11 panel25Y 10 24 batch[12]! = true := by decide +kernel
private theorem tail13 : straight rates11 panel25Y 10 24 batch[13]! = true := by decide +kernel
private theorem tail14 : straight rates11 panel25Y 10 24 batch[14]! = true := by decide +kernel
private theorem tail15 : straight rates11 panel25Y 10 24 batch[15]! = true := by decide +kernel
private theorem tail16 : straight rates11 panel25Y 10 24 batch[16]! = true := by decide +kernel
private theorem tail17 : straight rates11 panel25Y 10 24 batch[17]! = true := by decide +kernel
private theorem tail18 : straight rates11 panel25Y 10 24 batch[18]! = true := by decide +kernel
private theorem tail19 : straight rates11 panel25Y 10 24 batch[19]! = true := by decide +kernel
private theorem tail20 : straight rates11 panel25Y 10 24 batch[20]! = true := by decide +kernel

theorem closed : Done rates11 panel25Y panel25 Special25.touched 10 :=
  prepared.split (k := 24) (plan := plan) snapshot (by decide +kernel) <|
    strong.cons tail0 <|
    strong.cons tail1 <|
    strong.cons tail2 <|
    strong.cons tail3 <|
    strong.cons tail4 <|
    strong.cons tail5 <|
    strong.cons tail6 <|
    strong.cons tail7 <|
    strong.cons tail8 <|
    strong.cons tail9 <|
    strong.cons tail10 <|
    strong.cons tail11 <|
    strong.cons tail12 <|
    strong.cons tail13 <|
    strong.cons tail14 <|
    strong.cons tail15 <|
    strong.cons tail16 <|
    strong.cons tail17 <|
    strong.cons tail18 <|
    strong.cons tail19 <|
    strong.cons tail20 <|
    (show strong rates11 panel25Y 10 24 [] = true from rfl)

end FormalChemResearch.RefinedBMV.Stream.Table25.Row10
