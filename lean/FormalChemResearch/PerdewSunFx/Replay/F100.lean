module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W051
public import FormalChemResearch.PerdewSunFx.Blocks.W052
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W051
meta import FormalChemResearch.PerdewSunFx.Blocks.W052
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_0 : ℕ := eval% propose (823358652416, 869059788800) (0, 35769024512) false word13_0
theorem good13_0 : approve (823358652416, 869059788800) (0, 35769024512) false word13_0 base13_0 = true := by decide +kernel

@[expose] def base13_1 : ℕ := eval% propose (823358652416, 869059788800) (35769024512, 71605157888) false word13_1
theorem good13_1 : approve (823358652416, 869059788800) (35769024512, 71605157888) false word13_1 base13_1 = true := by decide +kernel

@[expose] def base13_2 : ℕ := eval% propose (823358652416, 869059788800) (71605157888, 107575508992) false word13_2
theorem good13_2 : approve (823358652416, 869059788800) (71605157888, 107575508992) false word13_2 base13_2 = true := by decide +kernel

@[expose] def base13_3 : ℕ := eval% propose (823358652416, 869059788800) (107575508992, 143814295552) false word13_3
theorem good13_3 : approve (823358652416, 869059788800) (107575508992, 143814295552) false word13_3 base13_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
