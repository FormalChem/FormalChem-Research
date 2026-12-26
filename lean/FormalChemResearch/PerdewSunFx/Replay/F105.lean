module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W054
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W054
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base13_20 : ℕ := eval% propose (823358652416, 869059788800) (836914642944, 894896701440) false word13_20
theorem good13_20 : approve (823358652416, 869059788800) (836914642944, 894896701440) false word13_20 base13_20 = true := by decide +kernel

@[expose] def base13_21 : ℕ := eval% propose (823358652416, 869059788800) (894896701440, 956032876544) false word13_21
theorem good13_21 : approve (823358652416, 869059788800) (894896701440, 956032876544) false word13_21 base13_21 = true := by decide +kernel

@[expose] def base13_22 : ℕ := eval% propose (823358652416, 869059788800) (956032876544, 1020725821440) false word13_22
theorem good13_22 : approve (823358652416, 869059788800) (956032876544, 1020725821440) false word13_22 base13_22 = true := by decide +kernel

@[expose] def base14_0 : ℕ := eval% propose (869059788800, 911069937664) (0, 35769024512) false word14_0
theorem good14_0 : approve (869059788800, 911069937664) (0, 35769024512) false word14_0 base14_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
