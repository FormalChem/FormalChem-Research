module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W042
public import FormalChemResearch.PerdewSunFx.Blocks.W043
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W042
meta import FormalChemResearch.PerdewSunFx.Blocks.W043
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_10 : ℕ := eval% propose (666256801792, 721755832320) (370776473600, 411041792000) false word10_10
theorem good10_10 : approve (666256801792, 721755832320) (370776473600, 411041792000) false word10_10 base10_10 = true := by decide +kernel

@[expose] def base10_11 : ℕ := eval% propose (666256801792, 721755832320) (411041792000, 452313743360) false word10_11
theorem good10_11 : approve (666256801792, 721755832320) (411041792000, 452313743360) false word10_11 base10_11 = true := by decide +kernel

@[expose] def base10_12 : ℕ := eval% propose (666256801792, 721755832320) (452313743360, 494726545408) false word10_12
theorem good10_12 : approve (666256801792, 721755832320) (452313743360, 494726545408) false word10_12 base10_12 = true := by decide +kernel

@[expose] def base10_13 : ℕ := eval% propose (666256801792, 721755832320) (494726545408, 538414415872) false word10_13
theorem good10_13 : approve (666256801792, 721755832320) (494726545408, 538414415872) false word10_13 base10_13 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
