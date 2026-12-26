module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W004
public import FormalChemResearch.PerdewSunFx.Blocks.W005
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W004
meta import FormalChemResearch.PerdewSunFx.Blocks.W005
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_49 : ℕ := eval% propose (0, 71538049024) (1089445298176, 1099511627776) true word0_49
theorem good0_49 : approve (0, 71538049024) (1089445298176, 1099511627776) true word0_49 base0_49 = true := by decide +kernel

@[expose] def base1_0 : ℕ := eval% propose (71538049024, 142740553728) (0, 35769024512) false word1_0
theorem good1_0 : approve (71538049024, 142740553728) (0, 35769024512) false word1_0 base1_0 = true := by decide +kernel

@[expose] def base1_1 : ℕ := eval% propose (71538049024, 142740553728) (35769024512, 71605157888) false word1_1
theorem good1_1 : approve (71538049024, 142740553728) (35769024512, 71605157888) false word1_1 base1_1 = true := by decide +kernel

@[expose] def base1_2 : ℕ := eval% propose (71538049024, 142740553728) (71605157888, 107575508992) false word1_2
theorem good1_2 : approve (71538049024, 142740553728) (71605157888, 107575508992) false word1_2 base1_2 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
