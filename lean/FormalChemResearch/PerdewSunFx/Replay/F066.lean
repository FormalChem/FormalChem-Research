module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W034
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W034
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_0 : ℕ := eval% propose (547071459328, 607939198976) (0, 35769024512) false word8_0
theorem good8_0 : approve (547071459328, 607939198976) (0, 35769024512) false word8_0 base8_0 = true := by decide +kernel

@[expose] def base8_1 : ℕ := eval% propose (547071459328, 607939198976) (35769024512, 71605157888) false word8_1
theorem good8_1 : approve (547071459328, 607939198976) (35769024512, 71605157888) false word8_1 base8_1 = true := by decide +kernel

@[expose] def base8_2 : ℕ := eval% propose (547071459328, 607939198976) (71605157888, 107575508992) false word8_2
theorem good8_2 : approve (547071459328, 607939198976) (71605157888, 107575508992) false word8_2 base8_2 = true := by decide +kernel

@[expose] def base8_3 : ℕ := eval% propose (547071459328, 607939198976) (107575508992, 143814295552) false word8_3
theorem good8_3 : approve (547071459328, 607939198976) (107575508992, 143814295552) false word8_3 base8_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
