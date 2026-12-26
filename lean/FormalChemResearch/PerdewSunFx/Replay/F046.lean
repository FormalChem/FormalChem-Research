module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W023
public import FormalChemResearch.PerdewSunFx.Blocks.W024
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W023
meta import FormalChemResearch.PerdewSunFx.Blocks.W024
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_17 : ℕ := eval% propose (351583338496, 418625093632) (678604832768, 729070698496) false word5_17
theorem good5_17 : approve (351583338496, 418625093632) (678604832768, 729070698496) false word5_17 base5_17 = true := by decide +kernel

@[expose] def base5_18 : ℕ := eval% propose (351583338496, 418625093632) (729070698496, 781751156736) false word5_18
theorem good5_18 : approve (351583338496, 418625093632) (729070698496, 781751156736) false word5_18 base5_18 = true := by decide +kernel

@[expose] def base5_19 : ℕ := eval% propose (351583338496, 418625093632) (781751156736, 836914642944) false word5_19
theorem good5_19 : approve (351583338496, 418625093632) (781751156736, 836914642944) false word5_19 base5_19 = true := by decide +kernel

@[expose] def base5_20 : ℕ := eval% propose (351583338496, 418625093632) (836914642944, 894896701440) false word5_20
theorem good5_20 : approve (351583338496, 418625093632) (836914642944, 894896701440) false word5_20 base5_20 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
