module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W019
public import FormalChemResearch.PerdewSunFx.Blocks.W020
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W019
meta import FormalChemResearch.PerdewSunFx.Blocks.W020
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_19 : ℕ := eval% propose (283065188352, 351583338496) (781751156736, 836914642944) false word4_19
theorem good4_19 : approve (283065188352, 351583338496) (781751156736, 836914642944) false word4_19 base4_19 = true := by decide +kernel

@[expose] def base4_20 : ℕ := eval% propose (283065188352, 351583338496) (836914642944, 894896701440) false word4_20
theorem good4_20 : approve (283065188352, 351583338496) (836914642944, 894896701440) false word4_20 base4_20 = true := by decide +kernel

@[expose] def base4_21 : ℕ := eval% propose (283065188352, 351583338496) (894896701440, 956032876544) false word4_21
theorem good4_21 : approve (283065188352, 351583338496) (894896701440, 956032876544) false word4_21 base4_21 = true := by decide +kernel

@[expose] def base4_22 : ℕ := eval% propose (283065188352, 351583338496) (956032876544, 1020725821440) false word4_22
theorem good4_22 : approve (283065188352, 351583338496) (956032876544, 1020725821440) false word4_22 base4_22 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
