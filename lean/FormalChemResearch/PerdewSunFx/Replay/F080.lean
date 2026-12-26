module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W041
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W041
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_48 : ℕ := eval% propose (607939198976, 666256801792) (1020725821440, 1089445298176) true word9_48
theorem good9_48 : approve (607939198976, 666256801792) (1020725821440, 1089445298176) true word9_48 base9_48 = true := by decide +kernel

@[expose] def base9_49 : ℕ := eval% propose (607939198976, 666256801792) (1089445298176, 1099511627776) true word9_49
theorem good9_49 : approve (607939198976, 666256801792) (1089445298176, 1099511627776) true word9_49 base9_49 = true := by decide +kernel

@[expose] def base10_0 : ℕ := eval% propose (666256801792, 721755832320) (0, 35769024512) false word10_0
theorem good10_0 : approve (666256801792, 721755832320) (0, 35769024512) false word10_0 base10_0 = true := by decide +kernel

@[expose] def base10_1 : ℕ := eval% propose (666256801792, 721755832320) (35769024512, 71605157888) false word10_1
theorem good10_1 : approve (666256801792, 721755832320) (35769024512, 71605157888) false word10_1 base10_1 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
