module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W027
public import FormalChemResearch.PerdewSunFx.Blocks.W028
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W027
meta import FormalChemResearch.PerdewSunFx.Blocks.W028
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_16 : ℕ := eval% propose (418625093632, 483854909440) (630152232960, 678604832768) false word6_16
theorem good6_16 : approve (418625093632, 483854909440) (630152232960, 678604832768) false word6_16 base6_16 = true := by decide +kernel

@[expose] def base6_18 : ℕ := eval% propose (418625093632, 483854909440) (729070698496, 781751156736) false word6_18
theorem good6_18 : approve (418625093632, 483854909440) (729070698496, 781751156736) false word6_18 base6_18 = true := by decide +kernel

@[expose] def base6_19 : ℕ := eval% propose (418625093632, 483854909440) (781751156736, 836914642944) false word6_19
theorem good6_19 : approve (418625093632, 483854909440) (781751156736, 836914642944) false word6_19 base6_19 = true := by decide +kernel

@[expose] def base6_20 : ℕ := eval% propose (418625093632, 483854909440) (836914642944, 894896701440) false word6_20
theorem good6_20 : approve (418625093632, 483854909440) (836914642944, 894896701440) false word6_20 base6_20 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
