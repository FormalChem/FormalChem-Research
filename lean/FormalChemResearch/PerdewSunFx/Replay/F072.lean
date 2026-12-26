module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W037
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W037
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_44 : ℕ := eval% propose (547071459328, 607939198976) (781751156736, 836914642944) true word8_44
theorem good8_44 : approve (547071459328, 607939198976) (781751156736, 836914642944) true word8_44 base8_44 = true := by decide +kernel

@[expose] def base8_45 : ℕ := eval% propose (547071459328, 607939198976) (836914642944, 894896701440) true word8_45
theorem good8_45 : approve (547071459328, 607939198976) (836914642944, 894896701440) true word8_45 base8_45 = true := by decide +kernel

@[expose] def base8_46 : ℕ := eval% propose (547071459328, 607939198976) (894896701440, 956032876544) true word8_46
theorem good8_46 : approve (547071459328, 607939198976) (894896701440, 956032876544) true word8_46 base8_46 = true := by decide +kernel

@[expose] def base8_47 : ℕ := eval% propose (547071459328, 607939198976) (956032876544, 1020725821440) true word8_47
theorem good8_47 : approve (547071459328, 607939198976) (956032876544, 1020725821440) true word8_47 base8_47 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
