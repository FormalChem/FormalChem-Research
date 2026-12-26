module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W061
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W061
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base16_12 : ℕ := eval% propose (949187772416, 983346184192) (452313743360, 494726545408) false word16_12
theorem good16_12 : approve (949187772416, 983346184192) (452313743360, 494726545408) false word16_12 base16_12 = true := by decide +kernel

@[expose] def base16_13 : ℕ := eval% propose (949187772416, 983346184192) (494726545408, 538414415872) false word16_13
theorem good16_13 : approve (949187772416, 983346184192) (494726545408, 538414415872) false word16_13 base16_13 = true := by decide +kernel

@[expose] def base16_14 : ℕ := eval% propose (949187772416, 983346184192) (538414415872, 583511572480) false word16_14
theorem good16_14 : approve (949187772416, 983346184192) (538414415872, 583511572480) false word16_14 base16_14 = true := by decide +kernel

@[expose] def base16_15 : ℕ := eval% propose (949187772416, 983346184192) (583511572480, 630152232960) false word16_15
theorem good16_15 : approve (949187772416, 983346184192) (583511572480, 630152232960) false word16_15 base16_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
