module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W038
public import FormalChemResearch.PerdewSunFx.Blocks.W039
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W038
meta import FormalChemResearch.PerdewSunFx.Blocks.W039
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_6 : ℕ := eval% propose (607939198976, 666256801792) (217298501632, 254745247744) false word9_6
theorem good9_6 : approve (607939198976, 666256801792) (217298501632, 254745247744) false word9_6 base9_6 = true := by decide +kernel

@[expose] def base9_7 : ℕ := eval% propose (607939198976, 666256801792) (254745247744, 292728864768) false word9_7
theorem good9_7 : approve (607939198976, 666256801792) (254745247744, 292728864768) false word9_7 base9_7 = true := by decide +kernel

@[expose] def base9_8 : ℕ := eval% propose (607939198976, 666256801792) (292728864768, 331383570432) false word9_8
theorem good9_8 : approve (607939198976, 666256801792) (292728864768, 331383570432) false word9_8 base9_8 = true := by decide +kernel

@[expose] def base9_9 : ℕ := eval% propose (607939198976, 666256801792) (331383570432, 370776473600) false word9_9
theorem good9_9 : approve (607939198976, 666256801792) (331383570432, 370776473600) false word9_9 base9_9 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
