module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W061
public import FormalChemResearch.PerdewSunFx.Blocks.W062
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W061
meta import FormalChemResearch.PerdewSunFx.Blocks.W062
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base17_0 : ℕ := eval% propose (983346184192, 1013343846400) (0, 35769024512) false word17_0
theorem good17_0 : approve (983346184192, 1013343846400) (0, 35769024512) false word17_0 base17_0 = true := by decide +kernel

@[expose] def base17_1 : ℕ := eval% propose (983346184192, 1013343846400) (35769024512, 71605157888) false word17_1
theorem good17_1 : approve (983346184192, 1013343846400) (35769024512, 71605157888) false word17_1 base17_1 = true := by decide +kernel

@[expose] def base17_2 : ℕ := eval% propose (983346184192, 1013343846400) (71605157888, 107575508992) false word17_2
theorem good17_2 : approve (983346184192, 1013343846400) (71605157888, 107575508992) false word17_2 base17_2 = true := by decide +kernel

@[expose] def base17_3 : ℕ := eval% propose (983346184192, 1013343846400) (107575508992, 143814295552) false word17_3
theorem good17_3 : approve (983346184192, 1013343846400) (107575508992, 143814295552) false word17_3 base17_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
