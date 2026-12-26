module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W052
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W052
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_4 : ℕ := eval% propose (823358652416, 869059788800) (143814295552, 180388626432) false word13_4
theorem good13_4 : approve (823358652416, 869059788800) (143814295552, 180388626432) false word13_4 base13_4 = true := by decide +kernel

@[expose] def base13_5 : ℕ := eval% propose (823358652416, 869059788800) (180388626432, 217298501632) false word13_5
theorem good13_5 : approve (823358652416, 869059788800) (180388626432, 217298501632) false word13_5 base13_5 = true := by decide +kernel

@[expose] def base13_6 : ℕ := eval% propose (823358652416, 869059788800) (217298501632, 254745247744) false word13_6
theorem good13_6 : approve (823358652416, 869059788800) (217298501632, 254745247744) false word13_6 base13_6 = true := by decide +kernel

@[expose] def base13_7 : ℕ := eval% propose (823358652416, 869059788800) (254745247744, 292728864768) false word13_7
theorem good13_7 : approve (823358652416, 869059788800) (254745247744, 292728864768) false word13_7 base13_7 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
