module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W006
public import FormalChemResearch.PerdewSunFx.Blocks.W007
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W006
meta import FormalChemResearch.PerdewSunFx.Blocks.W007
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_15 : ℕ := eval% propose (71538049024, 142740553728) (583511572480, 630152232960) false word1_15
theorem good1_15 : approve (71538049024, 142740553728) (583511572480, 630152232960) false word1_15 base1_15 = true := by decide +kernel

@[expose] def base1_16 : ℕ := eval% propose (71538049024, 142740553728) (630152232960, 678604832768) false word1_16
theorem good1_16 : approve (71538049024, 142740553728) (630152232960, 678604832768) false word1_16 base1_16 = true := by decide +kernel

@[expose] def base1_17 : ℕ := eval% propose (71538049024, 142740553728) (678604832768, 729070698496) false word1_17
theorem good1_17 : approve (71538049024, 142740553728) (678604832768, 729070698496) false word1_17 base1_17 = true := by decide +kernel

@[expose] def base1_18 : ℕ := eval% propose (71538049024, 142740553728) (729070698496, 781751156736) false word1_18
theorem good1_18 : approve (71538049024, 142740553728) (729070698496, 781751156736) false word1_18 base1_18 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
