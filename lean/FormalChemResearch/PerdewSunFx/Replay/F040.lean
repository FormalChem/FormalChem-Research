module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W020
public import FormalChemResearch.PerdewSunFx.Blocks.W021
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W020
meta import FormalChemResearch.PerdewSunFx.Blocks.W021
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_43 : ℕ := eval% propose (283065188352, 351583338496) (729070698496, 781751156736) true word4_43
theorem good4_43 : approve (283065188352, 351583338496) (729070698496, 781751156736) true word4_43 base4_43 = true := by decide +kernel

@[expose] def base4_44 : ℕ := eval% propose (283065188352, 351583338496) (781751156736, 836914642944) true word4_44
theorem good4_44 : approve (283065188352, 351583338496) (781751156736, 836914642944) true word4_44 base4_44 = true := by decide +kernel

@[expose] def base4_45 : ℕ := eval% propose (283065188352, 351583338496) (836914642944, 894896701440) true word4_45
theorem good4_45 : approve (283065188352, 351583338496) (836914642944, 894896701440) true word4_45 base4_45 = true := by decide +kernel

@[expose] def base4_46 : ℕ := eval% propose (283065188352, 351583338496) (894896701440, 956032876544) true word4_46
theorem good4_46 : approve (283065188352, 351583338496) (894896701440, 956032876544) true word4_46 base4_46 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
