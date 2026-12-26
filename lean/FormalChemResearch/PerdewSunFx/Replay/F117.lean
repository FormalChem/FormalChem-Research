module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W060
public import FormalChemResearch.PerdewSunFx.Blocks.W061
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W060
meta import FormalChemResearch.PerdewSunFx.Blocks.W061
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base16_7 : ℕ := eval% propose (949187772416, 983346184192) (254745247744, 292728864768) false word16_7
theorem good16_7 : approve (949187772416, 983346184192) (254745247744, 292728864768) false word16_7 base16_7 = true := by decide +kernel

@[expose] def base16_8 : ℕ := eval% propose (949187772416, 983346184192) (292728864768, 331383570432) false word16_8
theorem good16_8 : approve (949187772416, 983346184192) (292728864768, 331383570432) false word16_8 base16_8 = true := by decide +kernel

@[expose] def base16_10 : ℕ := eval% propose (949187772416, 983346184192) (370776473600, 411041792000) false word16_10
theorem good16_10 : approve (949187772416, 983346184192) (370776473600, 411041792000) false word16_10 base16_10 = true := by decide +kernel

@[expose] def base16_11 : ℕ := eval% propose (949187772416, 983346184192) (411041792000, 452313743360) false word16_11
theorem good16_11 : approve (949187772416, 983346184192) (411041792000, 452313743360) false word16_11 base16_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
