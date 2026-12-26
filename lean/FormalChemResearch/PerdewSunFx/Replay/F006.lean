module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W003
public import FormalChemResearch.PerdewSunFx.Blocks.W004
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W003
meta import FormalChemResearch.PerdewSunFx.Blocks.W004
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_41 : ℕ := eval% propose (0, 71538049024) (630152232960, 678604832768) true word0_41
theorem good0_41 : approve (0, 71538049024) (630152232960, 678604832768) true word0_41 base0_41 = true := by decide +kernel

@[expose] def base0_42 : ℕ := eval% propose (0, 71538049024) (678604832768, 729070698496) true word0_42
theorem good0_42 : approve (0, 71538049024) (678604832768, 729070698496) true word0_42 base0_42 = true := by decide +kernel

@[expose] def base0_43 : ℕ := eval% propose (0, 71538049024) (729070698496, 781751156736) true word0_43
theorem good0_43 : approve (0, 71538049024) (729070698496, 781751156736) true word0_43 base0_43 = true := by decide +kernel

@[expose] def base0_44 : ℕ := eval% propose (0, 71538049024) (781751156736, 836914642944) true word0_44
theorem good0_44 : approve (0, 71538049024) (781751156736, 836914642944) true word0_44 base0_44 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
