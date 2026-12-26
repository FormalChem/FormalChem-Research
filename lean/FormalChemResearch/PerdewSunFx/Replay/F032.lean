module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W016
public import FormalChemResearch.PerdewSunFx.Blocks.W017
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W016
meta import FormalChemResearch.PerdewSunFx.Blocks.W017
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_45 : ℕ := eval% propose (213339078656, 283065188352) (836914642944, 894896701440) true word3_45
theorem good3_45 : approve (213339078656, 283065188352) (836914642944, 894896701440) true word3_45 base3_45 = true := by decide +kernel

@[expose] def base3_46 : ℕ := eval% propose (213339078656, 283065188352) (894896701440, 956032876544) true word3_46
theorem good3_46 : approve (213339078656, 283065188352) (894896701440, 956032876544) true word3_46 base3_46 = true := by decide +kernel

@[expose] def base3_47 : ℕ := eval% propose (213339078656, 283065188352) (956032876544, 1020725821440) true word3_47
theorem good3_47 : approve (213339078656, 283065188352) (956032876544, 1020725821440) true word3_47 base3_47 = true := by decide +kernel

@[expose] def base3_48 : ℕ := eval% propose (213339078656, 283065188352) (1020725821440, 1089445298176) true word3_48
theorem good3_48 : approve (213339078656, 283065188352) (1020725821440, 1089445298176) true word3_48 base3_48 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
