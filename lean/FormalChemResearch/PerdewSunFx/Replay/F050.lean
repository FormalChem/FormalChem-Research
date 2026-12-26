module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W025
public import FormalChemResearch.PerdewSunFx.Blocks.W026
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W025
meta import FormalChemResearch.PerdewSunFx.Blocks.W026
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base6_0 : ℕ := eval% propose (418625093632, 483854909440) (0, 35769024512) false word6_0
theorem good6_0 : approve (418625093632, 483854909440) (0, 35769024512) false word6_0 base6_0 = true := by decide +kernel

@[expose] def base6_1 : ℕ := eval% propose (418625093632, 483854909440) (35769024512, 71605157888) false word6_1
theorem good6_1 : approve (418625093632, 483854909440) (35769024512, 71605157888) false word6_1 base6_1 = true := by decide +kernel

@[expose] def base6_2 : ℕ := eval% propose (418625093632, 483854909440) (71605157888, 107575508992) false word6_2
theorem good6_2 : approve (418625093632, 483854909440) (71605157888, 107575508992) false word6_2 base6_2 = true := by decide +kernel

@[expose] def base6_3 : ℕ := eval% propose (418625093632, 483854909440) (107575508992, 143814295552) false word6_3
theorem good6_3 : approve (418625093632, 483854909440) (107575508992, 143814295552) false word6_3 base6_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
