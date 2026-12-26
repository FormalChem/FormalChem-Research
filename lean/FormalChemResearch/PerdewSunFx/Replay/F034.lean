module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W017
public import FormalChemResearch.PerdewSunFx.Blocks.W018
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W017
meta import FormalChemResearch.PerdewSunFx.Blocks.W018
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_3 : ℕ := eval% propose (283065188352, 351583338496) (107575508992, 143814295552) false word4_3
theorem good4_3 : approve (283065188352, 351583338496) (107575508992, 143814295552) false word4_3 base4_3 = true := by decide +kernel

@[expose] def base4_4 : ℕ := eval% propose (283065188352, 351583338496) (143814295552, 180388626432) false word4_4
theorem good4_4 : approve (283065188352, 351583338496) (143814295552, 180388626432) false word4_4 base4_4 = true := by decide +kernel

@[expose] def base4_5 : ℕ := eval% propose (283065188352, 351583338496) (180388626432, 217298501632) false word4_5
theorem good4_5 : approve (283065188352, 351583338496) (180388626432, 217298501632) false word4_5 base4_5 = true := by decide +kernel

@[expose] def base4_6 : ℕ := eval% propose (283065188352, 351583338496) (217298501632, 254745247744) false word4_6
theorem good4_6 : approve (283065188352, 351583338496) (217298501632, 254745247744) false word4_6 base4_6 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
