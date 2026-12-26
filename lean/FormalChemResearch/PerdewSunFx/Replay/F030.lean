module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W015
public import FormalChemResearch.PerdewSunFx.Blocks.W016
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W015
meta import FormalChemResearch.PerdewSunFx.Blocks.W016
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_21 : ℕ := eval% propose (213339078656, 283065188352) (894896701440, 956032876544) false word3_21
theorem good3_21 : approve (213339078656, 283065188352) (894896701440, 956032876544) false word3_21 base3_21 = true := by decide +kernel

@[expose] def base3_22 : ℕ := eval% propose (213339078656, 283065188352) (956032876544, 1020725821440) false word3_22
theorem good3_22 : approve (213339078656, 283065188352) (956032876544, 1020725821440) false word3_22 base3_22 = true := by decide +kernel

@[expose] def base3_23 : ℕ := eval% propose (213339078656, 283065188352) (1020725821440, 1089445298176) false word3_23
theorem good3_23 : approve (213339078656, 283065188352) (1020725821440, 1089445298176) false word3_23 base3_23 = true := by decide +kernel

@[expose] def base3_24 : ℕ := eval% propose (213339078656, 283065188352) (1089445298176, 1099511627776) false word3_24
theorem good3_24 : approve (213339078656, 283065188352) (1089445298176, 1099511627776) false word3_24 base3_24 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
