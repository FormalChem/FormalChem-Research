module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W014
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W014
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_9 : ℕ := eval% propose (213339078656, 283065188352) (331383570432, 370776473600) false word3_9
theorem good3_9 : approve (213339078656, 283065188352) (331383570432, 370776473600) false word3_9 base3_9 = true := by decide +kernel

@[expose] def base3_10 : ℕ := eval% propose (213339078656, 283065188352) (370776473600, 411041792000) false word3_10
theorem good3_10 : approve (213339078656, 283065188352) (370776473600, 411041792000) false word3_10 base3_10 = true := by decide +kernel

@[expose] def base3_11 : ℕ := eval% propose (213339078656, 283065188352) (411041792000, 452313743360) false word3_11
theorem good3_11 : approve (213339078656, 283065188352) (411041792000, 452313743360) false word3_11 base3_11 = true := by decide +kernel

@[expose] def base3_12 : ℕ := eval% propose (213339078656, 283065188352) (452313743360, 494726545408) false word3_12
theorem good3_12 : approve (213339078656, 283065188352) (452313743360, 494726545408) false word3_12 base3_12 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
