module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W033
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W033
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_24 : ℕ := eval% propose (483854909440, 547071459328) (1089445298176, 1099511627776) false word7_24
theorem good7_24 : approve (483854909440, 547071459328) (1089445298176, 1099511627776) false word7_24 base7_24 = true := by decide +kernel

@[expose] def base7_43 : ℕ := eval% propose (483854909440, 547071459328) (729070698496, 781751156736) true word7_43
theorem good7_43 : approve (483854909440, 547071459328) (729070698496, 781751156736) true word7_43 base7_43 = true := by decide +kernel

@[expose] def base7_44 : ℕ := eval% propose (483854909440, 547071459328) (781751156736, 836914642944) true word7_44
theorem good7_44 : approve (483854909440, 547071459328) (781751156736, 836914642944) true word7_44 base7_44 = true := by decide +kernel

@[expose] def base7_45 : ℕ := eval% propose (483854909440, 547071459328) (836914642944, 894896701440) true word7_45
theorem good7_45 : approve (483854909440, 547071459328) (836914642944, 894896701440) true word7_45 base7_45 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
