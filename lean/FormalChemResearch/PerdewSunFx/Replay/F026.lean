module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W013
public import FormalChemResearch.PerdewSunFx.Blocks.W014
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W013
meta import FormalChemResearch.PerdewSunFx.Blocks.W014
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_5 : ℕ := eval% propose (213339078656, 283065188352) (180388626432, 217298501632) false word3_5
theorem good3_5 : approve (213339078656, 283065188352) (180388626432, 217298501632) false word3_5 base3_5 = true := by decide +kernel

@[expose] def base3_6 : ℕ := eval% propose (213339078656, 283065188352) (217298501632, 254745247744) false word3_6
theorem good3_6 : approve (213339078656, 283065188352) (217298501632, 254745247744) false word3_6 base3_6 = true := by decide +kernel

@[expose] def base3_7 : ℕ := eval% propose (213339078656, 283065188352) (254745247744, 292728864768) false word3_7
theorem good3_7 : approve (213339078656, 283065188352) (254745247744, 292728864768) false word3_7 base3_7 = true := by decide +kernel

@[expose] def base3_8 : ℕ := eval% propose (213339078656, 283065188352) (292728864768, 331383570432) false word3_8
theorem good3_8 : approve (213339078656, 283065188352) (292728864768, 331383570432) false word3_8 base3_8 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
