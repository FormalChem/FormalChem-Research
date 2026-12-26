module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W053
public import FormalChemResearch.PerdewSunFx.Blocks.W054
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W053
meta import FormalChemResearch.PerdewSunFx.Blocks.W054
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_16 : ℕ := eval% propose (823358652416, 869059788800) (630152232960, 678604832768) false word13_16
theorem good13_16 : approve (823358652416, 869059788800) (630152232960, 678604832768) false word13_16 base13_16 = true := by decide +kernel

@[expose] def base13_17 : ℕ := eval% propose (823358652416, 869059788800) (678604832768, 729070698496) false word13_17
theorem good13_17 : approve (823358652416, 869059788800) (678604832768, 729070698496) false word13_17 base13_17 = true := by decide +kernel

@[expose] def base13_18 : ℕ := eval% propose (823358652416, 869059788800) (729070698496, 781751156736) false word13_18
theorem good13_18 : approve (823358652416, 869059788800) (729070698496, 781751156736) false word13_18 base13_18 = true := by decide +kernel

@[expose] def base13_19 : ℕ := eval% propose (823358652416, 869059788800) (781751156736, 836914642944) false word13_19
theorem good13_19 : approve (823358652416, 869059788800) (781751156736, 836914642944) false word13_19 base13_19 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
