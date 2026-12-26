module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W060
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W060
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base16_3 : ℕ := eval% propose (949187772416, 983346184192) (107575508992, 143814295552) false word16_3
theorem good16_3 : approve (949187772416, 983346184192) (107575508992, 143814295552) false word16_3 base16_3 = true := by decide +kernel

@[expose] def base16_4 : ℕ := eval% propose (949187772416, 983346184192) (143814295552, 180388626432) false word16_4
theorem good16_4 : approve (949187772416, 983346184192) (143814295552, 180388626432) false word16_4 base16_4 = true := by decide +kernel

@[expose] def base16_5 : ℕ := eval% propose (949187772416, 983346184192) (180388626432, 217298501632) false word16_5
theorem good16_5 : approve (949187772416, 983346184192) (180388626432, 217298501632) false word16_5 base16_5 = true := by decide +kernel

@[expose] def base16_6 : ℕ := eval% propose (949187772416, 983346184192) (217298501632, 254745247744) false word16_6
theorem good16_6 : approve (949187772416, 983346184192) (217298501632, 254745247744) false word16_6 base16_6 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
