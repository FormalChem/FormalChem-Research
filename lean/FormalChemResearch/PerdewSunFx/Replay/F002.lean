module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W001
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W001
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_8 : ℕ := eval% propose (0, 71538049024) (292728864768, 331383570432) false word0_8
theorem good0_8 : approve (0, 71538049024) (292728864768, 331383570432) false word0_8 base0_8 = true := by decide +kernel

@[expose] def base0_9 : ℕ := eval% propose (0, 71538049024) (331383570432, 370776473600) false word0_9
theorem good0_9 : approve (0, 71538049024) (331383570432, 370776473600) false word0_9 base0_9 = true := by decide +kernel

@[expose] def base0_10 : ℕ := eval% propose (0, 71538049024) (370776473600, 411041792000) false word0_10
theorem good0_10 : approve (0, 71538049024) (370776473600, 411041792000) false word0_10 base0_10 = true := by decide +kernel

@[expose] def base0_11 : ℕ := eval% propose (0, 71538049024) (411041792000, 452313743360) false word0_11
theorem good0_11 : approve (0, 71538049024) (411041792000, 452313743360) false word0_11 base0_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
