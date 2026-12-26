module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W059
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W059
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base15_17 : ℕ := eval% propose (911069937664, 949187772416) (678604832768, 729070698496) false word15_17
theorem good15_17 : approve (911069937664, 949187772416) (678604832768, 729070698496) false word15_17 base15_17 = true := by decide +kernel

@[expose] def base16_0 : ℕ := eval% propose (949187772416, 983346184192) (0, 35769024512) false word16_0
theorem good16_0 : approve (949187772416, 983346184192) (0, 35769024512) false word16_0 base16_0 = true := by decide +kernel

@[expose] def base16_1 : ℕ := eval% propose (949187772416, 983346184192) (35769024512, 71605157888) false word16_1
theorem good16_1 : approve (949187772416, 983346184192) (35769024512, 71605157888) false word16_1 base16_1 = true := by decide +kernel

@[expose] def base16_2 : ℕ := eval% propose (949187772416, 983346184192) (71605157888, 107575508992) false word16_2
theorem good16_2 : approve (949187772416, 983346184192) (71605157888, 107575508992) false word16_2 base16_2 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
