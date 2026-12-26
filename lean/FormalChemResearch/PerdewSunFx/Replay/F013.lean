module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W007
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W007
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_19 : ℕ := eval% propose (71538049024, 142740553728) (781751156736, 836914642944) false word1_19
theorem good1_19 : approve (71538049024, 142740553728) (781751156736, 836914642944) false word1_19 base1_19 = true := by decide +kernel

@[expose] def base1_20 : ℕ := eval% propose (71538049024, 142740553728) (836914642944, 894896701440) false word1_20
theorem good1_20 : approve (71538049024, 142740553728) (836914642944, 894896701440) false word1_20 base1_20 = true := by decide +kernel

@[expose] def base1_21 : ℕ := eval% propose (71538049024, 142740553728) (894896701440, 956032876544) false word1_21
theorem good1_21 : approve (71538049024, 142740553728) (894896701440, 956032876544) false word1_21 base1_21 = true := by decide +kernel

@[expose] def base1_22 : ℕ := eval% propose (71538049024, 142740553728) (956032876544, 1020725821440) false word1_22
theorem good1_22 : approve (71538049024, 142740553728) (956032876544, 1020725821440) false word1_22 base1_22 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
