module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W049
public import FormalChemResearch.PerdewSunFx.Blocks.W050
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W049
meta import FormalChemResearch.PerdewSunFx.Blocks.W050
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_9 : ℕ := eval% propose (774167855104, 823358652416) (331383570432, 370776473600) false word12_9
theorem good12_9 : approve (774167855104, 823358652416) (331383570432, 370776473600) false word12_9 base12_9 = true := by decide +kernel

@[expose] def base12_10 : ℕ := eval% propose (774167855104, 823358652416) (370776473600, 411041792000) false word12_10
theorem good12_10 : approve (774167855104, 823358652416) (370776473600, 411041792000) false word12_10 base12_10 = true := by decide +kernel

@[expose] def base12_11 : ℕ := eval% propose (774167855104, 823358652416) (411041792000, 452313743360) false word12_11
theorem good12_11 : approve (774167855104, 823358652416) (411041792000, 452313743360) false word12_11 base12_11 = true := by decide +kernel

@[expose] def base12_12 : ℕ := eval% propose (774167855104, 823358652416) (452313743360, 494726545408) false word12_12
theorem good12_12 : approve (774167855104, 823358652416) (452313743360, 494726545408) false word12_12 base12_12 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
