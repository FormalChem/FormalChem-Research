module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W025
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W025
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_46 : ℕ := eval% propose (351583338496, 418625093632) (894896701440, 956032876544) true word5_46
theorem good5_46 : approve (351583338496, 418625093632) (894896701440, 956032876544) true word5_46 base5_46 = true := by decide +kernel

@[expose] def base5_47 : ℕ := eval% propose (351583338496, 418625093632) (956032876544, 1020725821440) true word5_47
theorem good5_47 : approve (351583338496, 418625093632) (956032876544, 1020725821440) true word5_47 base5_47 = true := by decide +kernel

@[expose] def base5_48 : ℕ := eval% propose (351583338496, 418625093632) (1020725821440, 1089445298176) true word5_48
theorem good5_48 : approve (351583338496, 418625093632) (1020725821440, 1089445298176) true word5_48 base5_48 = true := by decide +kernel

@[expose] def base5_49 : ℕ := eval% propose (351583338496, 418625093632) (1089445298176, 1099511627776) true word5_49
theorem good5_49 : approve (351583338496, 418625093632) (1089445298176, 1099511627776) true word5_49 base5_49 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
