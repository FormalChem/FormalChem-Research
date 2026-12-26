module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W019
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W019
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_15 : ℕ := eval% propose (283065188352, 351583338496) (583511572480, 630152232960) false word4_15
theorem good4_15 : approve (283065188352, 351583338496) (583511572480, 630152232960) false word4_15 base4_15 = true := by decide +kernel

@[expose] def base4_16 : ℕ := eval% propose (283065188352, 351583338496) (630152232960, 678604832768) false word4_16
theorem good4_16 : approve (283065188352, 351583338496) (630152232960, 678604832768) false word4_16 base4_16 = true := by decide +kernel

@[expose] def base4_17 : ℕ := eval% propose (283065188352, 351583338496) (678604832768, 729070698496) false word4_17
theorem good4_17 : approve (283065188352, 351583338496) (678604832768, 729070698496) false word4_17 base4_17 = true := by decide +kernel

@[expose] def base4_18 : ℕ := eval% propose (283065188352, 351583338496) (729070698496, 781751156736) false word4_18
theorem good4_18 : approve (283065188352, 351583338496) (729070698496, 781751156736) false word4_18 base4_18 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
