module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W022
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W022
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base5_5 : ℕ := eval% propose (351583338496, 418625093632) (180388626432, 217298501632) false word5_5
theorem good5_5 : approve (351583338496, 418625093632) (180388626432, 217298501632) false word5_5 base5_5 = true := by decide +kernel

@[expose] def base5_6 : ℕ := eval% propose (351583338496, 418625093632) (217298501632, 254745247744) false word5_6
theorem good5_6 : approve (351583338496, 418625093632) (217298501632, 254745247744) false word5_6 base5_6 = true := by decide +kernel

@[expose] def base5_7 : ℕ := eval% propose (351583338496, 418625093632) (254745247744, 292728864768) false word5_7
theorem good5_7 : approve (351583338496, 418625093632) (254745247744, 292728864768) false word5_7 base5_7 = true := by decide +kernel

@[expose] def base5_8 : ℕ := eval% propose (351583338496, 418625093632) (292728864768, 331383570432) false word5_8
theorem good5_8 : approve (351583338496, 418625093632) (292728864768, 331383570432) false word5_8 base5_8 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
