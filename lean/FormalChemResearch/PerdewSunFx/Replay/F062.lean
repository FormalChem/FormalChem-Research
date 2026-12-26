module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W032
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W032
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_16 : ℕ := eval% propose (483854909440, 547071459328) (630152232960, 678604832768) false word7_16
theorem good7_16 : approve (483854909440, 547071459328) (630152232960, 678604832768) false word7_16 base7_16 = true := by decide +kernel

@[expose] def base7_17 : ℕ := eval% propose (483854909440, 547071459328) (678604832768, 729070698496) false word7_17
theorem good7_17 : approve (483854909440, 547071459328) (678604832768, 729070698496) false word7_17 base7_17 = true := by decide +kernel

@[expose] def base7_18 : ℕ := eval% propose (483854909440, 547071459328) (729070698496, 781751156736) false word7_18
theorem good7_18 : approve (483854909440, 547071459328) (729070698496, 781751156736) false word7_18 base7_18 = true := by decide +kernel

@[expose] def base7_19 : ℕ := eval% propose (483854909440, 547071459328) (781751156736, 836914642944) false word7_19
theorem good7_19 : approve (483854909440, 547071459328) (781751156736, 836914642944) false word7_19 base7_19 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
