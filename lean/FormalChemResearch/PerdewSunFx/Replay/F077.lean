module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W039
public import FormalChemResearch.PerdewSunFx.Blocks.W040
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W039
meta import FormalChemResearch.PerdewSunFx.Blocks.W040
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base9_14 : ℕ := eval% propose (607939198976, 666256801792) (538414415872, 583511572480) false word9_14
theorem good9_14 : approve (607939198976, 666256801792) (538414415872, 583511572480) false word9_14 base9_14 = true := by decide +kernel

@[expose] def base9_15 : ℕ := eval% propose (607939198976, 666256801792) (583511572480, 630152232960) false word9_15
theorem good9_15 : approve (607939198976, 666256801792) (583511572480, 630152232960) false word9_15 base9_15 = true := by decide +kernel

@[expose] def base9_16 : ℕ := eval% propose (607939198976, 666256801792) (630152232960, 678604832768) false word9_16
theorem good9_16 : approve (607939198976, 666256801792) (630152232960, 678604832768) false word9_16 base9_16 = true := by decide +kernel

@[expose] def base9_17 : ℕ := eval% propose (607939198976, 666256801792) (678604832768, 729070698496) false word9_17
theorem good9_17 : approve (607939198976, 666256801792) (678604832768, 729070698496) false word9_17 base9_17 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
