module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W064
public import FormalChemResearch.PerdewSunFx.Blocks.W065
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W064
meta import FormalChemResearch.PerdewSunFx.Blocks.W065
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base19_1 : ℕ := eval% propose (1039046541312, 1060320051200) (35769024512, 71605157888) false word19_1
theorem good19_1 : approve (1039046541312, 1060320051200) (35769024512, 71605157888) false word19_1 base19_1 = true := by decide +kernel

@[expose] def base19_2 : ℕ := eval% propose (1039046541312, 1060320051200) (71605157888, 107575508992) false word19_2
theorem good19_2 : approve (1039046541312, 1060320051200) (71605157888, 107575508992) false word19_2 base19_2 = true := by decide +kernel

@[expose] def base19_3 : ℕ := eval% propose (1039046541312, 1060320051200) (107575508992, 143814295552) false word19_3
theorem good19_3 : approve (1039046541312, 1060320051200) (107575508992, 143814295552) false word19_3 base19_3 = true := by decide +kernel

@[expose] def base19_4 : ℕ := eval% propose (1039046541312, 1060320051200) (143814295552, 180388626432) false word19_4
theorem good19_4 : approve (1039046541312, 1060320051200) (143814295552, 180388626432) false word19_4 base19_4 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
