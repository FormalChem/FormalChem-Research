module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W057
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W057
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base15_1 : ℕ := eval% propose (911069937664, 949187772416) (35769024512, 71605157888) false word15_1
theorem good15_1 : approve (911069937664, 949187772416) (35769024512, 71605157888) false word15_1 base15_1 = true := by decide +kernel

@[expose] def base15_2 : ℕ := eval% propose (911069937664, 949187772416) (71605157888, 107575508992) false word15_2
theorem good15_2 : approve (911069937664, 949187772416) (71605157888, 107575508992) false word15_2 base15_2 = true := by decide +kernel

@[expose] def base15_3 : ℕ := eval% propose (911069937664, 949187772416) (107575508992, 143814295552) false word15_3
theorem good15_3 : approve (911069937664, 949187772416) (107575508992, 143814295552) false word15_3 base15_3 = true := by decide +kernel

@[expose] def base15_4 : ℕ := eval% propose (911069937664, 949187772416) (143814295552, 180388626432) false word15_4
theorem good15_4 : approve (911069937664, 949187772416) (143814295552, 180388626432) false word15_4 base15_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
