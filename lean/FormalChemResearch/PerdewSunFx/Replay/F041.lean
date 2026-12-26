module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W021
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W021
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_47 : ℕ := eval% propose (283065188352, 351583338496) (956032876544, 1020725821440) true word4_47
theorem good4_47 : approve (283065188352, 351583338496) (956032876544, 1020725821440) true word4_47 base4_47 = true := by decide +kernel

@[expose] def base4_48 : ℕ := eval% propose (283065188352, 351583338496) (1020725821440, 1089445298176) true word4_48
theorem good4_48 : approve (283065188352, 351583338496) (1020725821440, 1089445298176) true word4_48 base4_48 = true := by decide +kernel

@[expose] def base4_49 : ℕ := eval% propose (283065188352, 351583338496) (1089445298176, 1099511627776) true word4_49
theorem good4_49 : approve (283065188352, 351583338496) (1089445298176, 1099511627776) true word4_49 base4_49 = true := by decide +kernel

@[expose] def base5_0 : ℕ := eval% propose (351583338496, 418625093632) (0, 35769024512) false word5_0
theorem good5_0 : approve (351583338496, 418625093632) (0, 35769024512) false word5_0 base5_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
