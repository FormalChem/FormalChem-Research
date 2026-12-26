module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W040
public import FormalChemResearch.PerdewSunFx.Blocks.W041
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W040
meta import FormalChemResearch.PerdewSunFx.Blocks.W041
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_22 : ℕ := eval% propose (607939198976, 666256801792) (956032876544, 1020725821440) false word9_22
theorem good9_22 : approve (607939198976, 666256801792) (956032876544, 1020725821440) false word9_22 base9_22 = true := by decide +kernel

@[expose] def base9_45 : ℕ := eval% propose (607939198976, 666256801792) (836914642944, 894896701440) true word9_45
theorem good9_45 : approve (607939198976, 666256801792) (836914642944, 894896701440) true word9_45 base9_45 = true := by decide +kernel

@[expose] def base9_46 : ℕ := eval% propose (607939198976, 666256801792) (894896701440, 956032876544) true word9_46
theorem good9_46 : approve (607939198976, 666256801792) (894896701440, 956032876544) true word9_46 base9_46 = true := by decide +kernel

@[expose] def base9_47 : ℕ := eval% propose (607939198976, 666256801792) (956032876544, 1020725821440) true word9_47
theorem good9_47 : approve (607939198976, 666256801792) (956032876544, 1020725821440) true word9_47 base9_47 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
