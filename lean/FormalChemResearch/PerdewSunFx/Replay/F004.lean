module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W002
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W002
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_16 : ℕ := eval% propose (0, 71538049024) (630152232960, 678604832768) false word0_16
theorem good0_16 : approve (0, 71538049024) (630152232960, 678604832768) false word0_16 base0_16 = true := by decide +kernel

@[expose] def base0_17 : ℕ := eval% propose (0, 71538049024) (678604832768, 729070698496) false word0_17
theorem good0_17 : approve (0, 71538049024) (678604832768, 729070698496) false word0_17 base0_17 = true := by decide +kernel

@[expose] def base0_18 : ℕ := eval% propose (0, 71538049024) (729070698496, 781751156736) false word0_18
theorem good0_18 : approve (0, 71538049024) (729070698496, 781751156736) false word0_18 base0_18 = true := by decide +kernel

@[expose] def base0_19 : ℕ := eval% propose (0, 71538049024) (781751156736, 836914642944) false word0_19
theorem good0_19 : approve (0, 71538049024) (781751156736, 836914642944) false word0_19 base0_19 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
