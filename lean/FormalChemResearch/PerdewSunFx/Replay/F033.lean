module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W017
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W017
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_49 : ℕ := eval% propose (213339078656, 283065188352) (1089445298176, 1099511627776) true word3_49
theorem good3_49 : approve (213339078656, 283065188352) (1089445298176, 1099511627776) true word3_49 base3_49 = true := by decide +kernel

@[expose] def base4_0 : ℕ := eval% propose (283065188352, 351583338496) (0, 35769024512) false word4_0
theorem good4_0 : approve (283065188352, 351583338496) (0, 35769024512) false word4_0 base4_0 = true := by decide +kernel

@[expose] def base4_1 : ℕ := eval% propose (283065188352, 351583338496) (35769024512, 71605157888) false word4_1
theorem good4_1 : approve (283065188352, 351583338496) (35769024512, 71605157888) false word4_1 base4_1 = true := by decide +kernel

@[expose] def base4_2 : ℕ := eval% propose (283065188352, 351583338496) (71605157888, 107575508992) false word4_2
theorem good4_2 : approve (283065188352, 351583338496) (71605157888, 107575508992) false word4_2 base4_2 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
