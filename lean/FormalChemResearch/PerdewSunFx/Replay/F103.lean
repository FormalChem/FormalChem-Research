module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W053
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W053
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_12 : ℕ := eval% propose (823358652416, 869059788800) (452313743360, 494726545408) false word13_12
theorem good13_12 : approve (823358652416, 869059788800) (452313743360, 494726545408) false word13_12 base13_12 = true := by decide +kernel

@[expose] def base13_13 : ℕ := eval% propose (823358652416, 869059788800) (494726545408, 538414415872) false word13_13
theorem good13_13 : approve (823358652416, 869059788800) (494726545408, 538414415872) false word13_13 base13_13 = true := by decide +kernel

@[expose] def base13_14 : ℕ := eval% propose (823358652416, 869059788800) (538414415872, 583511572480) false word13_14
theorem good13_14 : approve (823358652416, 869059788800) (538414415872, 583511572480) false word13_14 base13_14 = true := by decide +kernel

@[expose] def base13_15 : ℕ := eval% propose (823358652416, 869059788800) (583511572480, 630152232960) false word13_15
theorem good13_15 : approve (823358652416, 869059788800) (583511572480, 630152232960) false word13_15 base13_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
