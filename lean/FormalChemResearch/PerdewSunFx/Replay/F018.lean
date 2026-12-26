module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W009
public import FormalChemResearch.PerdewSunFx.Blocks.W010
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W009
meta import FormalChemResearch.PerdewSunFx.Blocks.W010
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_6 : ℕ := eval% propose (142740553728, 213339078656) (217298501632, 254745247744) false word2_6
theorem good2_6 : approve (142740553728, 213339078656) (217298501632, 254745247744) false word2_6 base2_6 = true := by decide +kernel

@[expose] def base2_7 : ℕ := eval% propose (142740553728, 213339078656) (254745247744, 292728864768) false word2_7
theorem good2_7 : approve (142740553728, 213339078656) (254745247744, 292728864768) false word2_7 base2_7 = true := by decide +kernel

@[expose] def base2_8 : ℕ := eval% propose (142740553728, 213339078656) (292728864768, 331383570432) false word2_8
theorem good2_8 : approve (142740553728, 213339078656) (292728864768, 331383570432) false word2_8 base2_8 = true := by decide +kernel

@[expose] def base2_9 : ℕ := eval% propose (142740553728, 213339078656) (331383570432, 370776473600) false word2_9
theorem good2_9 : approve (142740553728, 213339078656) (331383570432, 370776473600) false word2_9 base2_9 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
