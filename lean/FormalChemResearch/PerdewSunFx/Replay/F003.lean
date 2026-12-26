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

@[expose] def base0_12 : ℕ := eval% propose (0, 71538049024) (452313743360, 494726545408) false word0_12
theorem good0_12 : approve (0, 71538049024) (452313743360, 494726545408) false word0_12 base0_12 = true := by decide +kernel

@[expose] def base0_13 : ℕ := eval% propose (0, 71538049024) (494726545408, 538414415872) false word0_13
theorem good0_13 : approve (0, 71538049024) (494726545408, 538414415872) false word0_13 base0_13 = true := by decide +kernel

@[expose] def base0_14 : ℕ := eval% propose (0, 71538049024) (538414415872, 583511572480) false word0_14
theorem good0_14 : approve (0, 71538049024) (538414415872, 583511572480) false word0_14 base0_14 = true := by decide +kernel

@[expose] def base0_15 : ℕ := eval% propose (0, 71538049024) (583511572480, 630152232960) false word0_15
theorem good0_15 : approve (0, 71538049024) (583511572480, 630152232960) false word0_15 base0_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
