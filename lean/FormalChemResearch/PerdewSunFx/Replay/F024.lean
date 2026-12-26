module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W012
public import FormalChemResearch.PerdewSunFx.Blocks.W013
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W012
meta import FormalChemResearch.PerdewSunFx.Blocks.W013
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_47 : ℕ := eval% propose (142740553728, 213339078656) (956032876544, 1020725821440) true word2_47
theorem good2_47 : approve (142740553728, 213339078656) (956032876544, 1020725821440) true word2_47 base2_47 = true := by decide +kernel

@[expose] def base2_48 : ℕ := eval% propose (142740553728, 213339078656) (1020725821440, 1089445298176) true word2_48
theorem good2_48 : approve (142740553728, 213339078656) (1020725821440, 1089445298176) true word2_48 base2_48 = true := by decide +kernel

@[expose] def base2_49 : ℕ := eval% propose (142740553728, 213339078656) (1089445298176, 1099511627776) true word2_49
theorem good2_49 : approve (142740553728, 213339078656) (1089445298176, 1099511627776) true word2_49 base2_49 = true := by decide +kernel

@[expose] def base3_0 : ℕ := eval% propose (213339078656, 283065188352) (0, 35769024512) false word3_0
theorem good3_0 : approve (213339078656, 283065188352) (0, 35769024512) false word3_0 base3_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
