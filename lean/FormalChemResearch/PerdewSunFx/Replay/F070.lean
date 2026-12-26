module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W036
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W036
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_16 : ℕ := eval% propose (547071459328, 607939198976) (630152232960, 678604832768) false word8_16
theorem good8_16 : approve (547071459328, 607939198976) (630152232960, 678604832768) false word8_16 base8_16 = true := by decide +kernel

@[expose] def base8_17 : ℕ := eval% propose (547071459328, 607939198976) (678604832768, 729070698496) false word8_17
theorem good8_17 : approve (547071459328, 607939198976) (678604832768, 729070698496) false word8_17 base8_17 = true := by decide +kernel

@[expose] def base8_18 : ℕ := eval% propose (547071459328, 607939198976) (729070698496, 781751156736) false word8_18
theorem good8_18 : approve (547071459328, 607939198976) (729070698496, 781751156736) false word8_18 base8_18 = true := by decide +kernel

@[expose] def base8_19 : ℕ := eval% propose (547071459328, 607939198976) (781751156736, 836914642944) false word8_19
theorem good8_19 : approve (547071459328, 607939198976) (781751156736, 836914642944) false word8_19 base8_19 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
