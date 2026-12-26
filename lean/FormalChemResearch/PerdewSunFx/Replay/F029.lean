module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W015
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W015
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_17 : ℕ := eval% propose (213339078656, 283065188352) (678604832768, 729070698496) false word3_17
theorem good3_17 : approve (213339078656, 283065188352) (678604832768, 729070698496) false word3_17 base3_17 = true := by decide +kernel

@[expose] def base3_18 : ℕ := eval% propose (213339078656, 283065188352) (729070698496, 781751156736) false word3_18
theorem good3_18 : approve (213339078656, 283065188352) (729070698496, 781751156736) false word3_18 base3_18 = true := by decide +kernel

@[expose] def base3_19 : ℕ := eval% propose (213339078656, 283065188352) (781751156736, 836914642944) false word3_19
theorem good3_19 : approve (213339078656, 283065188352) (781751156736, 836914642944) false word3_19 base3_19 = true := by decide +kernel

@[expose] def base3_20 : ℕ := eval% propose (213339078656, 283065188352) (836914642944, 894896701440) false word3_20
theorem good3_20 : approve (213339078656, 283065188352) (836914642944, 894896701440) false word3_20 base3_20 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
