module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W018
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W018
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base4_7 : ℕ := eval% propose (283065188352, 351583338496) (254745247744, 292728864768) false word4_7
theorem good4_7 : approve (283065188352, 351583338496) (254745247744, 292728864768) false word4_7 base4_7 = true := by decide +kernel

@[expose] def base4_8 : ℕ := eval% propose (283065188352, 351583338496) (292728864768, 331383570432) false word4_8
theorem good4_8 : approve (283065188352, 351583338496) (292728864768, 331383570432) false word4_8 base4_8 = true := by decide +kernel

@[expose] def base4_9 : ℕ := eval% propose (283065188352, 351583338496) (331383570432, 370776473600) false word4_9
theorem good4_9 : approve (283065188352, 351583338496) (331383570432, 370776473600) false word4_9 base4_9 = true := by decide +kernel

@[expose] def base4_10 : ℕ := eval% propose (283065188352, 351583338496) (370776473600, 411041792000) false word4_10
theorem good4_10 : approve (283065188352, 351583338496) (370776473600, 411041792000) false word4_10 base4_10 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
