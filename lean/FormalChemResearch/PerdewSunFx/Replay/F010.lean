module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W005
public import FormalChemResearch.PerdewSunFx.Blocks.W006
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W005
meta import FormalChemResearch.PerdewSunFx.Blocks.W006
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_7 : ℕ := eval% propose (71538049024, 142740553728) (254745247744, 292728864768) false word1_7
theorem good1_7 : approve (71538049024, 142740553728) (254745247744, 292728864768) false word1_7 base1_7 = true := by decide +kernel

@[expose] def base1_8 : ℕ := eval% propose (71538049024, 142740553728) (292728864768, 331383570432) false word1_8
theorem good1_8 : approve (71538049024, 142740553728) (292728864768, 331383570432) false word1_8 base1_8 = true := by decide +kernel

@[expose] def base1_9 : ℕ := eval% propose (71538049024, 142740553728) (331383570432, 370776473600) false word1_9
theorem good1_9 : approve (71538049024, 142740553728) (331383570432, 370776473600) false word1_9 base1_9 = true := by decide +kernel

@[expose] def base1_10 : ℕ := eval% propose (71538049024, 142740553728) (370776473600, 411041792000) false word1_10
theorem good1_10 : approve (71538049024, 142740553728) (370776473600, 411041792000) false word1_10 base1_10 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
