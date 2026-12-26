module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W064
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W064
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base18_7 : ℕ := eval% propose (1013343846400, 1039046541312) (254745247744, 292728864768) false word18_7
theorem good18_7 : approve (1013343846400, 1039046541312) (254745247744, 292728864768) false word18_7 base18_7 = true := by decide +kernel

@[expose] def base18_8 : ℕ := eval% propose (1013343846400, 1039046541312) (292728864768, 331383570432) false word18_8
theorem good18_8 : approve (1013343846400, 1039046541312) (292728864768, 331383570432) false word18_8 base18_8 = true := by decide +kernel

@[expose] def base18_9 : ℕ := eval% propose (1013343846400, 1039046541312) (331383570432, 370776473600) false word18_9
theorem good18_9 : approve (1013343846400, 1039046541312) (331383570432, 370776473600) false word18_9 base18_9 = true := by decide +kernel

@[expose] def base19_0 : ℕ := eval% propose (1039046541312, 1060320051200) (0, 35769024512) false word19_0
theorem good19_0 : approve (1039046541312, 1060320051200) (0, 35769024512) false word19_0 base19_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
