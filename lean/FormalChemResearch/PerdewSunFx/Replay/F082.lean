module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W042
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W042
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_6 : ℕ := eval% propose (666256801792, 721755832320) (217298501632, 254745247744) false word10_6
theorem good10_6 : approve (666256801792, 721755832320) (217298501632, 254745247744) false word10_6 base10_6 = true := by decide +kernel

@[expose] def base10_7 : ℕ := eval% propose (666256801792, 721755832320) (254745247744, 292728864768) false word10_7
theorem good10_7 : approve (666256801792, 721755832320) (254745247744, 292728864768) false word10_7 base10_7 = true := by decide +kernel

@[expose] def base10_8 : ℕ := eval% propose (666256801792, 721755832320) (292728864768, 331383570432) false word10_8
theorem good10_8 : approve (666256801792, 721755832320) (292728864768, 331383570432) false word10_8 base10_8 = true := by decide +kernel

@[expose] def base10_9 : ℕ := eval% propose (666256801792, 721755832320) (331383570432, 370776473600) false word10_9
theorem good10_9 : approve (666256801792, 721755832320) (331383570432, 370776473600) false word10_9 base10_9 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
