module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W054
public import FormalChemResearch.PerdewSunFx.Blocks.W055
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W054
meta import FormalChemResearch.PerdewSunFx.Blocks.W055
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base14_1 : ℕ := eval% propose (869059788800, 911069937664) (35769024512, 71605157888) false word14_1
theorem good14_1 : approve (869059788800, 911069937664) (35769024512, 71605157888) false word14_1 base14_1 = true := by decide +kernel

@[expose] def base14_2 : ℕ := eval% propose (869059788800, 911069937664) (71605157888, 107575508992) false word14_2
theorem good14_2 : approve (869059788800, 911069937664) (71605157888, 107575508992) false word14_2 base14_2 = true := by decide +kernel

@[expose] def base14_3 : ℕ := eval% propose (869059788800, 911069937664) (107575508992, 143814295552) false word14_3
theorem good14_3 : approve (869059788800, 911069937664) (107575508992, 143814295552) false word14_3 base14_3 = true := by decide +kernel

@[expose] def base14_4 : ℕ := eval% propose (869059788800, 911069937664) (143814295552, 180388626432) false word14_4
theorem good14_4 : approve (869059788800, 911069937664) (143814295552, 180388626432) false word14_4 base14_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
