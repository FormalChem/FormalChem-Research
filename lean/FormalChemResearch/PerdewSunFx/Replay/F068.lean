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

@[expose] def base8_8 : ℕ := eval% propose (547071459328, 607939198976) (292728864768, 331383570432) false word8_8
theorem good8_8 : approve (547071459328, 607939198976) (292728864768, 331383570432) false word8_8 base8_8 = true := by decide +kernel

@[expose] def base8_9 : ℕ := eval% propose (547071459328, 607939198976) (331383570432, 370776473600) false word8_9
theorem good8_9 : approve (547071459328, 607939198976) (331383570432, 370776473600) false word8_9 base8_9 = true := by decide +kernel

@[expose] def base8_10 : ℕ := eval% propose (547071459328, 607939198976) (370776473600, 411041792000) false word8_10
theorem good8_10 : approve (547071459328, 607939198976) (370776473600, 411041792000) false word8_10 base8_10 = true := by decide +kernel

@[expose] def base8_11 : ℕ := eval% propose (547071459328, 607939198976) (411041792000, 452313743360) false word8_11
theorem good8_11 : approve (547071459328, 607939198976) (411041792000, 452313743360) false word8_11 base8_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
