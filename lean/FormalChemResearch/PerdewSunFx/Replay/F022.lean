module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W011
public import FormalChemResearch.PerdewSunFx.Blocks.W012
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W011
meta import FormalChemResearch.PerdewSunFx.Blocks.W012
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_22 : ℕ := eval% propose (142740553728, 213339078656) (956032876544, 1020725821440) false word2_22
theorem good2_22 : approve (142740553728, 213339078656) (956032876544, 1020725821440) false word2_22 base2_22 = true := by decide +kernel

@[expose] def base2_23 : ℕ := eval% propose (142740553728, 213339078656) (1020725821440, 1089445298176) false word2_23
theorem good2_23 : approve (142740553728, 213339078656) (1020725821440, 1089445298176) false word2_23 base2_23 = true := by decide +kernel

@[expose] def base2_41 : ℕ := eval% propose (142740553728, 213339078656) (630152232960, 678604832768) true word2_41
theorem good2_41 : approve (142740553728, 213339078656) (630152232960, 678604832768) true word2_41 base2_41 = true := by decide +kernel

@[expose] def base2_42 : ℕ := eval% propose (142740553728, 213339078656) (678604832768, 729070698496) true word2_42
theorem good2_42 : approve (142740553728, 213339078656) (678604832768, 729070698496) true word2_42 base2_42 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
