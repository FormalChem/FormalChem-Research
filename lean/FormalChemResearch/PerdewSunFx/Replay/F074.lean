module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W038
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W038
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_2 : ℕ := eval% propose (607939198976, 666256801792) (71605157888, 107575508992) false word9_2
theorem good9_2 : approve (607939198976, 666256801792) (71605157888, 107575508992) false word9_2 base9_2 = true := by decide +kernel

@[expose] def base9_3 : ℕ := eval% propose (607939198976, 666256801792) (107575508992, 143814295552) false word9_3
theorem good9_3 : approve (607939198976, 666256801792) (107575508992, 143814295552) false word9_3 base9_3 = true := by decide +kernel

@[expose] def base9_4 : ℕ := eval% propose (607939198976, 666256801792) (143814295552, 180388626432) false word9_4
theorem good9_4 : approve (607939198976, 666256801792) (143814295552, 180388626432) false word9_4 base9_4 = true := by decide +kernel

@[expose] def base9_5 : ℕ := eval% propose (607939198976, 666256801792) (180388626432, 217298501632) false word9_5
theorem good9_5 : approve (607939198976, 666256801792) (180388626432, 217298501632) false word9_5 base9_5 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
