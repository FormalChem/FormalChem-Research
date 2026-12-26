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

@[expose] def base7_20 : ℕ := eval% propose (483854909440, 547071459328) (836914642944, 894896701440) false word7_20
theorem good7_20 : approve (483854909440, 547071459328) (836914642944, 894896701440) false word7_20 base7_20 = true := by decide +kernel

@[expose] def base7_21 : ℕ := eval% propose (483854909440, 547071459328) (894896701440, 956032876544) false word7_21
theorem good7_21 : approve (483854909440, 547071459328) (894896701440, 956032876544) false word7_21 base7_21 = true := by decide +kernel

@[expose] def base7_22 : ℕ := eval% propose (483854909440, 547071459328) (956032876544, 1020725821440) false word7_22
theorem good7_22 : approve (483854909440, 547071459328) (956032876544, 1020725821440) false word7_22 base7_22 = true := by decide +kernel

@[expose] def base7_23 : ℕ := eval% propose (483854909440, 547071459328) (1020725821440, 1089445298176) false word7_23
theorem good7_23 : approve (483854909440, 547071459328) (1020725821440, 1089445298176) false word7_23 base7_23 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
