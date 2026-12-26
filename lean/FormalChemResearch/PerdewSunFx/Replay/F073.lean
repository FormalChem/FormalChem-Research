module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W037
public import FormalChemResearch.PerdewSunFx.Blocks.W038
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W037
meta import FormalChemResearch.PerdewSunFx.Blocks.W038
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base8_48 : ℕ := eval% propose (547071459328, 607939198976) (1020725821440, 1089445298176) true word8_48
theorem good8_48 : approve (547071459328, 607939198976) (1020725821440, 1089445298176) true word8_48 base8_48 = true := by decide +kernel

@[expose] def base8_49 : ℕ := eval% propose (547071459328, 607939198976) (1089445298176, 1099511627776) true word8_49
theorem good8_49 : approve (547071459328, 607939198976) (1089445298176, 1099511627776) true word8_49 base8_49 = true := by decide +kernel

@[expose] def base9_0 : ℕ := eval% propose (607939198976, 666256801792) (0, 35769024512) false word9_0
theorem good9_0 : approve (607939198976, 666256801792) (0, 35769024512) false word9_0 base9_0 = true := by decide +kernel

@[expose] def base9_1 : ℕ := eval% propose (607939198976, 666256801792) (35769024512, 71605157888) false word9_1
theorem good9_1 : approve (607939198976, 666256801792) (35769024512, 71605157888) false word9_1 base9_1 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
