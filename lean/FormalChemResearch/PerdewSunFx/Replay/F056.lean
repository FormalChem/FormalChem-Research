module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W029
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W029
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_42 : ℕ := eval% propose (418625093632, 483854909440) (678604832768, 729070698496) true word6_42
theorem good6_42 : approve (418625093632, 483854909440) (678604832768, 729070698496) true word6_42 base6_42 = true := by decide +kernel

@[expose] def base6_43 : ℕ := eval% propose (418625093632, 483854909440) (729070698496, 781751156736) true word6_43
theorem good6_43 : approve (418625093632, 483854909440) (729070698496, 781751156736) true word6_43 base6_43 = true := by decide +kernel

@[expose] def base6_44 : ℕ := eval% propose (418625093632, 483854909440) (781751156736, 836914642944) true word6_44
theorem good6_44 : approve (418625093632, 483854909440) (781751156736, 836914642944) true word6_44 base6_44 = true := by decide +kernel

@[expose] def base6_45 : ℕ := eval% propose (418625093632, 483854909440) (836914642944, 894896701440) true word6_45
theorem good6_45 : approve (418625093632, 483854909440) (836914642944, 894896701440) true word6_45 base6_45 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
