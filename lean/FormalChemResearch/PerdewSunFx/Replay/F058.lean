module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W030
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W030
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_0 : ℕ := eval% propose (483854909440, 547071459328) (0, 35769024512) false word7_0
theorem good7_0 : approve (483854909440, 547071459328) (0, 35769024512) false word7_0 base7_0 = true := by decide +kernel

@[expose] def base7_1 : ℕ := eval% propose (483854909440, 547071459328) (35769024512, 71605157888) false word7_1
theorem good7_1 : approve (483854909440, 547071459328) (35769024512, 71605157888) false word7_1 base7_1 = true := by decide +kernel

@[expose] def base7_2 : ℕ := eval% propose (483854909440, 547071459328) (71605157888, 107575508992) false word7_2
theorem good7_2 : approve (483854909440, 547071459328) (71605157888, 107575508992) false word7_2 base7_2 = true := by decide +kernel

@[expose] def base7_3 : ℕ := eval% propose (483854909440, 547071459328) (107575508992, 143814295552) false word7_3
theorem good7_3 : approve (483854909440, 547071459328) (107575508992, 143814295552) false word7_3 base7_3 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
