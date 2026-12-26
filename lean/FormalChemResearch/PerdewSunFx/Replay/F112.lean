module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W058
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W058
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base15_5 : ℕ := eval% propose (911069937664, 949187772416) (180388626432, 217298501632) false word15_5
theorem good15_5 : approve (911069937664, 949187772416) (180388626432, 217298501632) false word15_5 base15_5 = true := by decide +kernel

@[expose] def base15_6 : ℕ := eval% propose (911069937664, 949187772416) (217298501632, 254745247744) false word15_6
theorem good15_6 : approve (911069937664, 949187772416) (217298501632, 254745247744) false word15_6 base15_6 = true := by decide +kernel

@[expose] def base15_7 : ℕ := eval% propose (911069937664, 949187772416) (254745247744, 292728864768) false word15_7
theorem good15_7 : approve (911069937664, 949187772416) (254745247744, 292728864768) false word15_7 base15_7 = true := by decide +kernel

@[expose] def base15_8 : ℕ := eval% propose (911069937664, 949187772416) (292728864768, 331383570432) false word15_8
theorem good15_8 : approve (911069937664, 949187772416) (292728864768, 331383570432) false word15_8 base15_8 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
