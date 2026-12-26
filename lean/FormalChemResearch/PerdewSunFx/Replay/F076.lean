module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W039
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W039
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_10 : ℕ := eval% propose (607939198976, 666256801792) (370776473600, 411041792000) false word9_10
theorem good9_10 : approve (607939198976, 666256801792) (370776473600, 411041792000) false word9_10 base9_10 = true := by decide +kernel

@[expose] def base9_11 : ℕ := eval% propose (607939198976, 666256801792) (411041792000, 452313743360) false word9_11
theorem good9_11 : approve (607939198976, 666256801792) (411041792000, 452313743360) false word9_11 base9_11 = true := by decide +kernel

@[expose] def base9_12 : ℕ := eval% propose (607939198976, 666256801792) (452313743360, 494726545408) false word9_12
theorem good9_12 : approve (607939198976, 666256801792) (452313743360, 494726545408) false word9_12 base9_12 = true := by decide +kernel

@[expose] def base9_13 : ℕ := eval% propose (607939198976, 666256801792) (494726545408, 538414415872) false word9_13
theorem good9_13 : approve (607939198976, 666256801792) (494726545408, 538414415872) false word9_13 base9_13 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
