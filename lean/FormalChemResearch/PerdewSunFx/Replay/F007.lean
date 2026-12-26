module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W004
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W004
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_45 : ℕ := eval% propose (0, 71538049024) (836914642944, 894896701440) true word0_45
theorem good0_45 : approve (0, 71538049024) (836914642944, 894896701440) true word0_45 base0_45 = true := by decide +kernel

@[expose] def base0_46 : ℕ := eval% propose (0, 71538049024) (894896701440, 956032876544) true word0_46
theorem good0_46 : approve (0, 71538049024) (894896701440, 956032876544) true word0_46 base0_46 = true := by decide +kernel

@[expose] def base0_47 : ℕ := eval% propose (0, 71538049024) (956032876544, 1020725821440) true word0_47
theorem good0_47 : approve (0, 71538049024) (956032876544, 1020725821440) true word0_47 base0_47 = true := by decide +kernel

@[expose] def base0_48 : ℕ := eval% propose (0, 71538049024) (1020725821440, 1089445298176) true word0_48
theorem good0_48 : approve (0, 71538049024) (1020725821440, 1089445298176) true word0_48 base0_48 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
