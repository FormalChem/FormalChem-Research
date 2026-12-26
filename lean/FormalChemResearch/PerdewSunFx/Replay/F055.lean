module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W028
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W028
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_21 : ℕ := eval% propose (418625093632, 483854909440) (894896701440, 956032876544) false word6_21
theorem good6_21 : approve (418625093632, 483854909440) (894896701440, 956032876544) false word6_21 base6_21 = true := by decide +kernel

@[expose] def base6_22 : ℕ := eval% propose (418625093632, 483854909440) (956032876544, 1020725821440) false word6_22
theorem good6_22 : approve (418625093632, 483854909440) (956032876544, 1020725821440) false word6_22 base6_22 = true := by decide +kernel

@[expose] def base6_23 : ℕ := eval% propose (418625093632, 483854909440) (1020725821440, 1089445298176) false word6_23
theorem good6_23 : approve (418625093632, 483854909440) (1020725821440, 1089445298176) false word6_23 base6_23 = true := by decide +kernel

@[expose] def base6_24 : ℕ := eval% propose (418625093632, 483854909440) (1089445298176, 1099511627776) false word6_24
theorem good6_24 : approve (418625093632, 483854909440) (1089445298176, 1099511627776) false word6_24 base6_24 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
