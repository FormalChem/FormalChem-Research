module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W029
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W029
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_46 : ℕ := eval% propose (418625093632, 483854909440) (894896701440, 956032876544) true word6_46
theorem good6_46 : approve (418625093632, 483854909440) (894896701440, 956032876544) true word6_46 base6_46 = true := by decide +kernel

@[expose] def base6_47 : ℕ := eval% propose (418625093632, 483854909440) (956032876544, 1020725821440) true word6_47
theorem good6_47 : approve (418625093632, 483854909440) (956032876544, 1020725821440) true word6_47 base6_47 = true := by decide +kernel

@[expose] def base6_48 : ℕ := eval% propose (418625093632, 483854909440) (1020725821440, 1089445298176) true word6_48
theorem good6_48 : approve (418625093632, 483854909440) (1020725821440, 1089445298176) true word6_48 base6_48 = true := by decide +kernel

@[expose] def base6_49 : ℕ := eval% propose (418625093632, 483854909440) (1089445298176, 1099511627776) true word6_49
theorem good6_49 : approve (418625093632, 483854909440) (1089445298176, 1099511627776) true word6_49 base6_49 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
