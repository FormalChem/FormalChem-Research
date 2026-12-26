module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W044
public import FormalChemResearch.PerdewSunFx.Blocks.W045
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W044
meta import FormalChemResearch.PerdewSunFx.Blocks.W045
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_22 : ℕ := eval% propose (666256801792, 721755832320) (956032876544, 1020725821440) false word10_22
theorem good10_22 : approve (666256801792, 721755832320) (956032876544, 1020725821440) false word10_22 base10_22 = true := by decide +kernel

@[expose] def base10_46 : ℕ := eval% propose (666256801792, 721755832320) (894896701440, 956032876544) true word10_46
theorem good10_46 : approve (666256801792, 721755832320) (894896701440, 956032876544) true word10_46 base10_46 = true := by decide +kernel

@[expose] def base10_47 : ℕ := eval% propose (666256801792, 721755832320) (956032876544, 1020725821440) true word10_47
theorem good10_47 : approve (666256801792, 721755832320) (956032876544, 1020725821440) true word10_47 base10_47 = true := by decide +kernel

@[expose] def base10_48 : ℕ := eval% propose (666256801792, 721755832320) (1020725821440, 1089445298176) true word10_48
theorem good10_48 : approve (666256801792, 721755832320) (1020725821440, 1089445298176) true word10_48 base10_48 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
