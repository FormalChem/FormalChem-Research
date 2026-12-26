module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W024
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W024
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_21 : ℕ := eval% propose (351583338496, 418625093632) (894896701440, 956032876544) false word5_21
theorem good5_21 : approve (351583338496, 418625093632) (894896701440, 956032876544) false word5_21 base5_21 = true := by decide +kernel

@[expose] def base5_22 : ℕ := eval% propose (351583338496, 418625093632) (956032876544, 1020725821440) false word5_22
theorem good5_22 : approve (351583338496, 418625093632) (956032876544, 1020725821440) false word5_22 base5_22 = true := by decide +kernel

@[expose] def base5_23 : ℕ := eval% propose (351583338496, 418625093632) (1020725821440, 1089445298176) false word5_23
theorem good5_23 : approve (351583338496, 418625093632) (1020725821440, 1089445298176) false word5_23 base5_23 = true := by decide +kernel

@[expose] def base5_24 : ℕ := eval% propose (351583338496, 418625093632) (1089445298176, 1099511627776) false word5_24
theorem good5_24 : approve (351583338496, 418625093632) (1089445298176, 1099511627776) false word5_24 base5_24 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
