module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W022
public import FormalChemResearch.PerdewSunFx.Blocks.W023
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W022
meta import FormalChemResearch.PerdewSunFx.Blocks.W023
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_9 : ℕ := eval% propose (351583338496, 418625093632) (331383570432, 370776473600) false word5_9
theorem good5_9 : approve (351583338496, 418625093632) (331383570432, 370776473600) false word5_9 base5_9 = true := by decide +kernel

@[expose] def base5_10 : ℕ := eval% propose (351583338496, 418625093632) (370776473600, 411041792000) false word5_10
theorem good5_10 : approve (351583338496, 418625093632) (370776473600, 411041792000) false word5_10 base5_10 = true := by decide +kernel

@[expose] def base5_11 : ℕ := eval% propose (351583338496, 418625093632) (411041792000, 452313743360) false word5_11
theorem good5_11 : approve (351583338496, 418625093632) (411041792000, 452313743360) false word5_11 base5_11 = true := by decide +kernel

@[expose] def base5_12 : ℕ := eval% propose (351583338496, 418625093632) (452313743360, 494726545408) false word5_12
theorem good5_12 : approve (351583338496, 418625093632) (452313743360, 494726545408) false word5_12 base5_12 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
