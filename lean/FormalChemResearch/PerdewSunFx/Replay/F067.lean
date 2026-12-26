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

@[expose] def base8_4 : ℕ := eval% propose (547071459328, 607939198976) (143814295552, 180388626432) false word8_4
theorem good8_4 : approve (547071459328, 607939198976) (143814295552, 180388626432) false word8_4 base8_4 = true := by decide +kernel

@[expose] def base8_5 : ℕ := eval% propose (547071459328, 607939198976) (180388626432, 217298501632) false word8_5
theorem good8_5 : approve (547071459328, 607939198976) (180388626432, 217298501632) false word8_5 base8_5 = true := by decide +kernel

@[expose] def base8_6 : ℕ := eval% propose (547071459328, 607939198976) (217298501632, 254745247744) false word8_6
theorem good8_6 : approve (547071459328, 607939198976) (217298501632, 254745247744) false word8_6 base8_6 = true := by decide +kernel

@[expose] def base8_7 : ℕ := eval% propose (547071459328, 607939198976) (254745247744, 292728864768) false word8_7
theorem good8_7 : approve (547071459328, 607939198976) (254745247744, 292728864768) false word8_7 base8_7 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
