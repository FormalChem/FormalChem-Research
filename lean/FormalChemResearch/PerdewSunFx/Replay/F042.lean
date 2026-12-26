module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W021
public import FormalChemResearch.PerdewSunFx.Blocks.W022
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W021
meta import FormalChemResearch.PerdewSunFx.Blocks.W022
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_1 : ℕ := eval% propose (351583338496, 418625093632) (35769024512, 71605157888) false word5_1
theorem good5_1 : approve (351583338496, 418625093632) (35769024512, 71605157888) false word5_1 base5_1 = true := by decide +kernel

@[expose] def base5_2 : ℕ := eval% propose (351583338496, 418625093632) (71605157888, 107575508992) false word5_2
theorem good5_2 : approve (351583338496, 418625093632) (71605157888, 107575508992) false word5_2 base5_2 = true := by decide +kernel

@[expose] def base5_3 : ℕ := eval% propose (351583338496, 418625093632) (107575508992, 143814295552) false word5_3
theorem good5_3 : approve (351583338496, 418625093632) (107575508992, 143814295552) false word5_3 base5_3 = true := by decide +kernel

@[expose] def base5_4 : ℕ := eval% propose (351583338496, 418625093632) (143814295552, 180388626432) false word5_4
theorem good5_4 : approve (351583338496, 418625093632) (143814295552, 180388626432) false word5_4 base5_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
