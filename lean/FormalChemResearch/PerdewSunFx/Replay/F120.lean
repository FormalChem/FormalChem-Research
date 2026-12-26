module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W062
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W062
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base17_4 : ℕ := eval% propose (983346184192, 1013343846400) (143814295552, 180388626432) false word17_4
theorem good17_4 : approve (983346184192, 1013343846400) (143814295552, 180388626432) false word17_4 base17_4 = true := by decide +kernel

@[expose] def base17_5 : ℕ := eval% propose (983346184192, 1013343846400) (180388626432, 217298501632) false word17_5
theorem good17_5 : approve (983346184192, 1013343846400) (180388626432, 217298501632) false word17_5 base17_5 = true := by decide +kernel

@[expose] def base17_8 : ℕ := eval% propose (983346184192, 1013343846400) (292728864768, 331383570432) false word17_8
theorem good17_8 : approve (983346184192, 1013343846400) (292728864768, 331383570432) false word17_8 base17_8 = true := by decide +kernel

@[expose] def base17_9 : ℕ := eval% propose (983346184192, 1013343846400) (331383570432, 370776473600) false word17_9
theorem good17_9 : approve (983346184192, 1013343846400) (331383570432, 370776473600) false word17_9 base17_9 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
