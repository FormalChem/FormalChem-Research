module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W063
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W063
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base18_1 : ℕ := eval% propose (1013343846400, 1039046541312) (35769024512, 71605157888) false word18_1
theorem good18_1 : approve (1013343846400, 1039046541312) (35769024512, 71605157888) false word18_1 base18_1 = true := by decide +kernel

@[expose] def base18_2 : ℕ := eval% propose (1013343846400, 1039046541312) (71605157888, 107575508992) false word18_2
theorem good18_2 : approve (1013343846400, 1039046541312) (71605157888, 107575508992) false word18_2 base18_2 = true := by decide +kernel

@[expose] def base18_3 : ℕ := eval% propose (1013343846400, 1039046541312) (107575508992, 143814295552) false word18_3
theorem good18_3 : approve (1013343846400, 1039046541312) (107575508992, 143814295552) false word18_3 base18_3 = true := by decide +kernel

@[expose] def base18_4 : ℕ := eval% propose (1013343846400, 1039046541312) (143814295552, 180388626432) false word18_4
theorem good18_4 : approve (1013343846400, 1039046541312) (143814295552, 180388626432) false word18_4 base18_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
