module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W052
public import FormalChemResearch.PerdewSunFx.Blocks.W053
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W052
meta import FormalChemResearch.PerdewSunFx.Blocks.W053
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_8 : ℕ := eval% propose (823358652416, 869059788800) (292728864768, 331383570432) false word13_8
theorem good13_8 : approve (823358652416, 869059788800) (292728864768, 331383570432) false word13_8 base13_8 = true := by decide +kernel

@[expose] def base13_9 : ℕ := eval% propose (823358652416, 869059788800) (331383570432, 370776473600) false word13_9
theorem good13_9 : approve (823358652416, 869059788800) (331383570432, 370776473600) false word13_9 base13_9 = true := by decide +kernel

@[expose] def base13_10 : ℕ := eval% propose (823358652416, 869059788800) (370776473600, 411041792000) false word13_10
theorem good13_10 : approve (823358652416, 869059788800) (370776473600, 411041792000) false word13_10 base13_10 = true := by decide +kernel

@[expose] def base13_11 : ℕ := eval% propose (823358652416, 869059788800) (411041792000, 452313743360) false word13_11
theorem good13_11 : approve (823358652416, 869059788800) (411041792000, 452313743360) false word13_11 base13_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
