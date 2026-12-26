module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W035
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W035
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_12 : ℕ := eval% propose (547071459328, 607939198976) (452313743360, 494726545408) false word8_12
theorem good8_12 : approve (547071459328, 607939198976) (452313743360, 494726545408) false word8_12 base8_12 = true := by decide +kernel

@[expose] def base8_13 : ℕ := eval% propose (547071459328, 607939198976) (494726545408, 538414415872) false word8_13
theorem good8_13 : approve (547071459328, 607939198976) (494726545408, 538414415872) false word8_13 base8_13 = true := by decide +kernel

@[expose] def base8_14 : ℕ := eval% propose (547071459328, 607939198976) (538414415872, 583511572480) false word8_14
theorem good8_14 : approve (547071459328, 607939198976) (538414415872, 583511572480) false word8_14 base8_14 = true := by decide +kernel

@[expose] def base8_15 : ℕ := eval% propose (547071459328, 607939198976) (583511572480, 630152232960) false word8_15
theorem good8_15 : approve (547071459328, 607939198976) (583511572480, 630152232960) false word8_15 base8_15 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
