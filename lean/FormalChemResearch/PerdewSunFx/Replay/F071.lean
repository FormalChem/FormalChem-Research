module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W036
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W036
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_20 : ℕ := eval% propose (547071459328, 607939198976) (836914642944, 894896701440) false word8_20
theorem good8_20 : approve (547071459328, 607939198976) (836914642944, 894896701440) false word8_20 base8_20 = true := by decide +kernel

@[expose] def base8_21 : ℕ := eval% propose (547071459328, 607939198976) (894896701440, 956032876544) false word8_21
theorem good8_21 : approve (547071459328, 607939198976) (894896701440, 956032876544) false word8_21 base8_21 = true := by decide +kernel

@[expose] def base8_22 : ℕ := eval% propose (547071459328, 607939198976) (956032876544, 1020725821440) false word8_22
theorem good8_22 : approve (547071459328, 607939198976) (956032876544, 1020725821440) false word8_22 base8_22 = true := by decide +kernel

@[expose] def base8_23 : ℕ := eval% propose (547071459328, 607939198976) (1020725821440, 1089445298176) false word8_23
theorem good8_23 : approve (547071459328, 607939198976) (1020725821440, 1089445298176) false word8_23 base8_23 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
