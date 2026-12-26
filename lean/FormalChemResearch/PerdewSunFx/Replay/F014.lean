module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W007
public import FormalChemResearch.PerdewSunFx.Blocks.W008
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W007
meta import FormalChemResearch.PerdewSunFx.Blocks.W008
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_23 : ℕ := eval% propose (71538049024, 142740553728) (1020725821440, 1089445298176) false word1_23
theorem good1_23 : approve (71538049024, 142740553728) (1020725821440, 1089445298176) false word1_23 base1_23 = true := by decide +kernel

@[expose] def base1_41 : ℕ := eval% propose (71538049024, 142740553728) (630152232960, 678604832768) true word1_41
theorem good1_41 : approve (71538049024, 142740553728) (630152232960, 678604832768) true word1_41 base1_41 = true := by decide +kernel

@[expose] def base1_42 : ℕ := eval% propose (71538049024, 142740553728) (678604832768, 729070698496) true word1_42
theorem good1_42 : approve (71538049024, 142740553728) (678604832768, 729070698496) true word1_42 base1_42 = true := by decide +kernel

@[expose] def base1_43 : ℕ := eval% propose (71538049024, 142740553728) (729070698496, 781751156736) true word1_43
theorem good1_43 : approve (71538049024, 142740553728) (729070698496, 781751156736) true word1_43 base1_43 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
