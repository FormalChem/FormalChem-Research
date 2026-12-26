module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W065
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W065
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base19_5 : ℕ := eval% propose (1039046541312, 1060320051200) (180388626432, 217298501632) false word19_5
theorem good19_5 : approve (1039046541312, 1060320051200) (180388626432, 217298501632) false word19_5 base19_5 = true := by decide +kernel

@[expose] def base19_6 : ℕ := eval% propose (1039046541312, 1060320051200) (217298501632, 254745247744) false word19_6
theorem good19_6 : approve (1039046541312, 1060320051200) (217298501632, 254745247744) false word19_6 base19_6 = true := by decide +kernel

@[expose] def base20_0 : ℕ := eval% propose (1060320051200, 1077097267200) (0, 35769024512) false word20_0
theorem good20_0 : approve (1060320051200, 1077097267200) (0, 35769024512) false word20_0 base20_0 = true := by decide +kernel

@[expose] def base20_1 : ℕ := eval% propose (1060320051200, 1077097267200) (35769024512, 71605157888) false word20_1
theorem good20_1 : approve (1060320051200, 1077097267200) (35769024512, 71605157888) false word20_1 base20_1 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
