module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W062
public import FormalChemResearch.PerdewSunFx.Blocks.W063
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W062
meta import FormalChemResearch.PerdewSunFx.Blocks.W063
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base17_10 : ℕ := eval% propose (983346184192, 1013343846400) (370776473600, 411041792000) false word17_10
theorem good17_10 : approve (983346184192, 1013343846400) (370776473600, 411041792000) false word17_10 base17_10 = true := by decide +kernel

@[expose] def base17_11 : ℕ := eval% propose (983346184192, 1013343846400) (411041792000, 452313743360) false word17_11
theorem good17_11 : approve (983346184192, 1013343846400) (411041792000, 452313743360) false word17_11 base17_11 = true := by decide +kernel

@[expose] def base17_12 : ℕ := eval% propose (983346184192, 1013343846400) (452313743360, 494726545408) false word17_12
theorem good17_12 : approve (983346184192, 1013343846400) (452313743360, 494726545408) false word17_12 base17_12 = true := by decide +kernel

@[expose] def base18_0 : ℕ := eval% propose (1013343846400, 1039046541312) (0, 35769024512) false word18_0
theorem good18_0 : approve (1013343846400, 1039046541312) (0, 35769024512) false word18_0 base18_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
