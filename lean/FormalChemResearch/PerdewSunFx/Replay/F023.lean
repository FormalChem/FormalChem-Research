module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W012
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W012
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_43 : ℕ := eval% propose (142740553728, 213339078656) (729070698496, 781751156736) true word2_43
theorem good2_43 : approve (142740553728, 213339078656) (729070698496, 781751156736) true word2_43 base2_43 = true := by decide +kernel

@[expose] def base2_44 : ℕ := eval% propose (142740553728, 213339078656) (781751156736, 836914642944) true word2_44
theorem good2_44 : approve (142740553728, 213339078656) (781751156736, 836914642944) true word2_44 base2_44 = true := by decide +kernel

@[expose] def base2_45 : ℕ := eval% propose (142740553728, 213339078656) (836914642944, 894896701440) true word2_45
theorem good2_45 : approve (142740553728, 213339078656) (836914642944, 894896701440) true word2_45 base2_45 = true := by decide +kernel

@[expose] def base2_46 : ℕ := eval% propose (142740553728, 213339078656) (894896701440, 956032876544) true word2_46
theorem good2_46 : approve (142740553728, 213339078656) (894896701440, 956032876544) true word2_46 base2_46 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
