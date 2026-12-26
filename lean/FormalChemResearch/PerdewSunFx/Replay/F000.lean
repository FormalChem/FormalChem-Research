module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W000
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W000
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_0 : ℕ := eval% propose (0, 71538049024) (0, 35769024512) false word0_0
theorem good0_0 : approve (0, 71538049024) (0, 35769024512) false word0_0 base0_0 = true := by decide +kernel

@[expose] def base0_1 : ℕ := eval% propose (0, 71538049024) (35769024512, 71605157888) false word0_1
theorem good0_1 : approve (0, 71538049024) (35769024512, 71605157888) false word0_1 base0_1 = true := by decide +kernel

@[expose] def base0_2 : ℕ := eval% propose (0, 71538049024) (71605157888, 107575508992) false word0_2
theorem good0_2 : approve (0, 71538049024) (71605157888, 107575508992) false word0_2 base0_2 = true := by decide +kernel

@[expose] def base0_3 : ℕ := eval% propose (0, 71538049024) (107575508992, 143814295552) false word0_3
theorem good0_3 : approve (0, 71538049024) (107575508992, 143814295552) false word0_3 base0_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
