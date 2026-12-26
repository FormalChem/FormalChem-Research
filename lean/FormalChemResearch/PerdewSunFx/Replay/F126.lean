module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W065
public import FormalChemResearch.PerdewSunFx.Blocks.W066
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W065
meta import FormalChemResearch.PerdewSunFx.Blocks.W066
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base20_3 : ℕ := eval% propose (1060320051200, 1077097267200) (107575508992, 143814295552) false word20_3
theorem good20_3 : approve (1060320051200, 1077097267200) (107575508992, 143814295552) false word20_3 base20_3 = true := by decide +kernel

@[expose] def base20_4 : ℕ := eval% propose (1060320051200, 1077097267200) (143814295552, 180388626432) false word20_4
theorem good20_4 : approve (1060320051200, 1077097267200) (143814295552, 180388626432) false word20_4 base20_4 = true := by decide +kernel

@[expose] def base21_0 : ℕ := eval% propose (1077097267200, 1089311080448) (0, 35769024512) false word21_0
theorem good21_0 : approve (1077097267200, 1089311080448) (0, 35769024512) false word21_0 base21_0 = true := by decide +kernel

@[expose] def base21_1 : ℕ := eval% propose (1077097267200, 1089311080448) (35769024512, 71605157888) false word21_1
theorem good21_1 : approve (1077097267200, 1089311080448) (35769024512, 71605157888) false word21_1 base21_1 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
