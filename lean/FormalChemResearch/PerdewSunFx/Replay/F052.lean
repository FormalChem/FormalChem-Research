module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W026
public import FormalChemResearch.PerdewSunFx.Blocks.W027
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W026
meta import FormalChemResearch.PerdewSunFx.Blocks.W027
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_8 : ℕ := eval% propose (418625093632, 483854909440) (292728864768, 331383570432) false word6_8
theorem good6_8 : approve (418625093632, 483854909440) (292728864768, 331383570432) false word6_8 base6_8 = true := by decide +kernel

@[expose] def base6_9 : ℕ := eval% propose (418625093632, 483854909440) (331383570432, 370776473600) false word6_9
theorem good6_9 : approve (418625093632, 483854909440) (331383570432, 370776473600) false word6_9 base6_9 = true := by decide +kernel

@[expose] def base6_10 : ℕ := eval% propose (418625093632, 483854909440) (370776473600, 411041792000) false word6_10
theorem good6_10 : approve (418625093632, 483854909440) (370776473600, 411041792000) false word6_10 base6_10 = true := by decide +kernel

@[expose] def base6_11 : ℕ := eval% propose (418625093632, 483854909440) (411041792000, 452313743360) false word6_11
theorem good6_11 : approve (418625093632, 483854909440) (411041792000, 452313743360) false word6_11 base6_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
