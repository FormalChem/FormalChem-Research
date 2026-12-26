module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W057
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W057
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base14_18 : ℕ := eval% propose (869059788800, 911069937664) (729070698496, 781751156736) false word14_18
theorem good14_18 : approve (869059788800, 911069937664) (729070698496, 781751156736) false word14_18 base14_18 = true := by decide +kernel

@[expose] def base14_19 : ℕ := eval% propose (869059788800, 911069937664) (781751156736, 836914642944) false word14_19
theorem good14_19 : approve (869059788800, 911069937664) (781751156736, 836914642944) false word14_19 base14_19 = true := by decide +kernel

@[expose] def base14_20 : ℕ := eval% propose (869059788800, 911069937664) (836914642944, 894896701440) false word14_20
theorem good14_20 : approve (869059788800, 911069937664) (836914642944, 894896701440) false word14_20 base14_20 = true := by decide +kernel

@[expose] def base15_0 : ℕ := eval% propose (911069937664, 949187772416) (0, 35769024512) false word15_0
theorem good15_0 : approve (911069937664, 949187772416) (0, 35769024512) false word15_0 base15_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
