module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W010
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W010
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_10 : ℕ := eval% propose (142740553728, 213339078656) (370776473600, 411041792000) false word2_10
theorem good2_10 : approve (142740553728, 213339078656) (370776473600, 411041792000) false word2_10 base2_10 = true := by decide +kernel

@[expose] def base2_11 : ℕ := eval% propose (142740553728, 213339078656) (411041792000, 452313743360) false word2_11
theorem good2_11 : approve (142740553728, 213339078656) (411041792000, 452313743360) false word2_11 base2_11 = true := by decide +kernel

@[expose] def base2_12 : ℕ := eval% propose (142740553728, 213339078656) (452313743360, 494726545408) false word2_12
theorem good2_12 : approve (142740553728, 213339078656) (452313743360, 494726545408) false word2_12 base2_12 = true := by decide +kernel

@[expose] def base2_13 : ℕ := eval% propose (142740553728, 213339078656) (494726545408, 538414415872) false word2_13
theorem good2_13 : approve (142740553728, 213339078656) (494726545408, 538414415872) false word2_13 base2_13 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
