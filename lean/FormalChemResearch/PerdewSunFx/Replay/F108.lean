module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W055
public import FormalChemResearch.PerdewSunFx.Blocks.W056
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W055
meta import FormalChemResearch.PerdewSunFx.Blocks.W056
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base14_9 : ℕ := eval% propose (869059788800, 911069937664) (331383570432, 370776473600) false word14_9
theorem good14_9 : approve (869059788800, 911069937664) (331383570432, 370776473600) false word14_9 base14_9 = true := by decide +kernel

@[expose] def base14_10 : ℕ := eval% propose (869059788800, 911069937664) (370776473600, 411041792000) false word14_10
theorem good14_10 : approve (869059788800, 911069937664) (370776473600, 411041792000) false word14_10 base14_10 = true := by decide +kernel

@[expose] def base14_12 : ℕ := eval% propose (869059788800, 911069937664) (452313743360, 494726545408) false word14_12
theorem good14_12 : approve (869059788800, 911069937664) (452313743360, 494726545408) false word14_12 base14_12 = true := by decide +kernel

@[expose] def base14_13 : ℕ := eval% propose (869059788800, 911069937664) (494726545408, 538414415872) false word14_13
theorem good14_13 : approve (869059788800, 911069937664) (494726545408, 538414415872) false word14_13 base14_13 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
