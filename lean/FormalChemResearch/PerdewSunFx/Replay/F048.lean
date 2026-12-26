module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W024
public import FormalChemResearch.PerdewSunFx.Blocks.W025
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W024
meta import FormalChemResearch.PerdewSunFx.Blocks.W025
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_42 : ℕ := eval% propose (351583338496, 418625093632) (678604832768, 729070698496) true word5_42
theorem good5_42 : approve (351583338496, 418625093632) (678604832768, 729070698496) true word5_42 base5_42 = true := by decide +kernel

@[expose] def base5_43 : ℕ := eval% propose (351583338496, 418625093632) (729070698496, 781751156736) true word5_43
theorem good5_43 : approve (351583338496, 418625093632) (729070698496, 781751156736) true word5_43 base5_43 = true := by decide +kernel

@[expose] def base5_44 : ℕ := eval% propose (351583338496, 418625093632) (781751156736, 836914642944) true word5_44
theorem good5_44 : approve (351583338496, 418625093632) (781751156736, 836914642944) true word5_44 base5_44 = true := by decide +kernel

@[expose] def base5_45 : ℕ := eval% propose (351583338496, 418625093632) (836914642944, 894896701440) true word5_45
theorem good5_45 : approve (351583338496, 418625093632) (836914642944, 894896701440) true word5_45 base5_45 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
