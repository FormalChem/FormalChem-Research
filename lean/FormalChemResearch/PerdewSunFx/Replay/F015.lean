module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W008
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W008
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_44 : ℕ := eval% propose (71538049024, 142740553728) (781751156736, 836914642944) true word1_44
theorem good1_44 : approve (71538049024, 142740553728) (781751156736, 836914642944) true word1_44 base1_44 = true := by decide +kernel

@[expose] def base1_45 : ℕ := eval% propose (71538049024, 142740553728) (836914642944, 894896701440) true word1_45
theorem good1_45 : approve (71538049024, 142740553728) (836914642944, 894896701440) true word1_45 base1_45 = true := by decide +kernel

@[expose] def base1_46 : ℕ := eval% propose (71538049024, 142740553728) (894896701440, 956032876544) true word1_46
theorem good1_46 : approve (71538049024, 142740553728) (894896701440, 956032876544) true word1_46 base1_46 = true := by decide +kernel

@[expose] def base1_47 : ℕ := eval% propose (71538049024, 142740553728) (956032876544, 1020725821440) true word1_47
theorem good1_47 : approve (71538049024, 142740553728) (956032876544, 1020725821440) true word1_47 base1_47 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
