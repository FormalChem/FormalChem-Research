module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W040
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W040
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_18 : ℕ := eval% propose (607939198976, 666256801792) (729070698496, 781751156736) false word9_18
theorem good9_18 : approve (607939198976, 666256801792) (729070698496, 781751156736) false word9_18 base9_18 = true := by decide +kernel

@[expose] def base9_19 : ℕ := eval% propose (607939198976, 666256801792) (781751156736, 836914642944) false word9_19
theorem good9_19 : approve (607939198976, 666256801792) (781751156736, 836914642944) false word9_19 base9_19 = true := by decide +kernel

@[expose] def base9_20 : ℕ := eval% propose (607939198976, 666256801792) (836914642944, 894896701440) false word9_20
theorem good9_20 : approve (607939198976, 666256801792) (836914642944, 894896701440) false word9_20 base9_20 = true := by decide +kernel

@[expose] def base9_21 : ℕ := eval% propose (607939198976, 666256801792) (894896701440, 956032876544) false word9_21
theorem good9_21 : approve (607939198976, 666256801792) (894896701440, 956032876544) false word9_21 base9_21 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
