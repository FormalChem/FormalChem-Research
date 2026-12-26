module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W020
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W020
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_23 : ℕ := eval% propose (283065188352, 351583338496) (1020725821440, 1089445298176) false word4_23
theorem good4_23 : approve (283065188352, 351583338496) (1020725821440, 1089445298176) false word4_23 base4_23 = true := by decide +kernel

@[expose] def base4_24 : ℕ := eval% propose (283065188352, 351583338496) (1089445298176, 1099511627776) false word4_24
theorem good4_24 : approve (283065188352, 351583338496) (1089445298176, 1099511627776) false word4_24 base4_24 = true := by decide +kernel

@[expose] def base4_41 : ℕ := eval% propose (283065188352, 351583338496) (630152232960, 678604832768) true word4_41
theorem good4_41 : approve (283065188352, 351583338496) (630152232960, 678604832768) true word4_41 base4_41 = true := by decide +kernel

@[expose] def base4_42 : ℕ := eval% propose (283065188352, 351583338496) (678604832768, 729070698496) true word4_42
theorem good4_42 : approve (283065188352, 351583338496) (678604832768, 729070698496) true word4_42 base4_42 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
