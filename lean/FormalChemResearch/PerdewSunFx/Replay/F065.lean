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

@[expose] def base7_46 : ℕ := eval% propose (483854909440, 547071459328) (894896701440, 956032876544) true word7_46
theorem good7_46 : approve (483854909440, 547071459328) (894896701440, 956032876544) true word7_46 base7_46 = true := by decide +kernel

@[expose] def base7_47 : ℕ := eval% propose (483854909440, 547071459328) (956032876544, 1020725821440) true word7_47
theorem good7_47 : approve (483854909440, 547071459328) (956032876544, 1020725821440) true word7_47 base7_47 = true := by decide +kernel

@[expose] def base7_48 : ℕ := eval% propose (483854909440, 547071459328) (1020725821440, 1089445298176) true word7_48
theorem good7_48 : approve (483854909440, 547071459328) (1020725821440, 1089445298176) true word7_48 base7_48 = true := by decide +kernel

@[expose] def base7_49 : ℕ := eval% propose (483854909440, 547071459328) (1089445298176, 1099511627776) true word7_49
theorem good7_49 : approve (483854909440, 547071459328) (1089445298176, 1099511627776) true word7_49 base7_49 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
