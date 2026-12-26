module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W026
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W026
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_4 : ℕ := eval% propose (418625093632, 483854909440) (143814295552, 180388626432) false word6_4
theorem good6_4 : approve (418625093632, 483854909440) (143814295552, 180388626432) false word6_4 base6_4 = true := by decide +kernel

@[expose] def base6_5 : ℕ := eval% propose (418625093632, 483854909440) (180388626432, 217298501632) false word6_5
theorem good6_5 : approve (418625093632, 483854909440) (180388626432, 217298501632) false word6_5 base6_5 = true := by decide +kernel

@[expose] def base6_6 : ℕ := eval% propose (418625093632, 483854909440) (217298501632, 254745247744) false word6_6
theorem good6_6 : approve (418625093632, 483854909440) (217298501632, 254745247744) false word6_6 base6_6 = true := by decide +kernel

@[expose] def base6_7 : ℕ := eval% propose (418625093632, 483854909440) (254745247744, 292728864768) false word6_7
theorem good6_7 : approve (418625093632, 483854909440) (254745247744, 292728864768) false word6_7 base6_7 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
