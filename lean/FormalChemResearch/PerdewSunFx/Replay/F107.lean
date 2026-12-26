module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W055
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W055
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base14_5 : ℕ := eval% propose (869059788800, 911069937664) (180388626432, 217298501632) false word14_5
theorem good14_5 : approve (869059788800, 911069937664) (180388626432, 217298501632) false word14_5 base14_5 = true := by decide +kernel

@[expose] def base14_6 : ℕ := eval% propose (869059788800, 911069937664) (217298501632, 254745247744) false word14_6
theorem good14_6 : approve (869059788800, 911069937664) (217298501632, 254745247744) false word14_6 base14_6 = true := by decide +kernel

@[expose] def base14_7 : ℕ := eval% propose (869059788800, 911069937664) (254745247744, 292728864768) false word14_7
theorem good14_7 : approve (869059788800, 911069937664) (254745247744, 292728864768) false word14_7 base14_7 = true := by decide +kernel

@[expose] def base14_8 : ℕ := eval% propose (869059788800, 911069937664) (292728864768, 331383570432) false word14_8
theorem good14_8 : approve (869059788800, 911069937664) (292728864768, 331383570432) false word14_8 base14_8 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
