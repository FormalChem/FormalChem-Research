module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W013
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W013
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_1 : ℕ := eval% propose (213339078656, 283065188352) (35769024512, 71605157888) false word3_1
theorem good3_1 : approve (213339078656, 283065188352) (35769024512, 71605157888) false word3_1 base3_1 = true := by decide +kernel

@[expose] def base3_2 : ℕ := eval% propose (213339078656, 283065188352) (71605157888, 107575508992) false word3_2
theorem good3_2 : approve (213339078656, 283065188352) (71605157888, 107575508992) false word3_2 base3_2 = true := by decide +kernel

@[expose] def base3_3 : ℕ := eval% propose (213339078656, 283065188352) (107575508992, 143814295552) false word3_3
theorem good3_3 : approve (213339078656, 283065188352) (107575508992, 143814295552) false word3_3 base3_3 = true := by decide +kernel

@[expose] def base3_4 : ℕ := eval% propose (213339078656, 283065188352) (143814295552, 180388626432) false word3_4
theorem good3_4 : approve (213339078656, 283065188352) (143814295552, 180388626432) false word3_4 base3_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
