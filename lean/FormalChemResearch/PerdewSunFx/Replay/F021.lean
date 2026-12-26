module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W011
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W011
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_18 : ℕ := eval% propose (142740553728, 213339078656) (729070698496, 781751156736) false word2_18
theorem good2_18 : approve (142740553728, 213339078656) (729070698496, 781751156736) false word2_18 base2_18 = true := by decide +kernel

@[expose] def base2_19 : ℕ := eval% propose (142740553728, 213339078656) (781751156736, 836914642944) false word2_19
theorem good2_19 : approve (142740553728, 213339078656) (781751156736, 836914642944) false word2_19 base2_19 = true := by decide +kernel

@[expose] def base2_20 : ℕ := eval% propose (142740553728, 213339078656) (836914642944, 894896701440) false word2_20
theorem good2_20 : approve (142740553728, 213339078656) (836914642944, 894896701440) false word2_20 base2_20 = true := by decide +kernel

@[expose] def base2_21 : ℕ := eval% propose (142740553728, 213339078656) (894896701440, 956032876544) false word2_21
theorem good2_21 : approve (142740553728, 213339078656) (894896701440, 956032876544) false word2_21 base2_21 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
