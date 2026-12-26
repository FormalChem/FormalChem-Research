module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W048
public import FormalChemResearch.PerdewSunFx.Blocks.W049
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W048
meta import FormalChemResearch.PerdewSunFx.Blocks.W049
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_1 : ℕ := eval% propose (774167855104, 823358652416) (35769024512, 71605157888) false word12_1
theorem good12_1 : approve (774167855104, 823358652416) (35769024512, 71605157888) false word12_1 base12_1 = true := by decide +kernel

@[expose] def base12_2 : ℕ := eval% propose (774167855104, 823358652416) (71605157888, 107575508992) false word12_2
theorem good12_2 : approve (774167855104, 823358652416) (71605157888, 107575508992) false word12_2 base12_2 = true := by decide +kernel

@[expose] def base12_3 : ℕ := eval% propose (774167855104, 823358652416) (107575508992, 143814295552) false word12_3
theorem good12_3 : approve (774167855104, 823358652416) (107575508992, 143814295552) false word12_3 base12_3 = true := by decide +kernel

@[expose] def base12_4 : ℕ := eval% propose (774167855104, 823358652416) (143814295552, 180388626432) false word12_4
theorem good12_4 : approve (774167855104, 823358652416) (143814295552, 180388626432) false word12_4 base12_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
