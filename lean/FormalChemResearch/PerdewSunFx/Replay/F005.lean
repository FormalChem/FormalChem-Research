module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W003
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W003
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_20 : ℕ := eval% propose (0, 71538049024) (836914642944, 894896701440) false word0_20
theorem good0_20 : approve (0, 71538049024) (836914642944, 894896701440) false word0_20 base0_20 = true := by decide +kernel

@[expose] def base0_21 : ℕ := eval% propose (0, 71538049024) (894896701440, 956032876544) false word0_21
theorem good0_21 : approve (0, 71538049024) (894896701440, 956032876544) false word0_21 base0_21 = true := by decide +kernel

@[expose] def base0_22 : ℕ := eval% propose (0, 71538049024) (956032876544, 1020725821440) false word0_22
theorem good0_22 : approve (0, 71538049024) (956032876544, 1020725821440) false word0_22 base0_22 = true := by decide +kernel

@[expose] def base0_23 : ℕ := eval% propose (0, 71538049024) (1020725821440, 1089445298176) false word0_23
theorem good0_23 : approve (0, 71538049024) (1020725821440, 1089445298176) false word0_23 base0_23 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
