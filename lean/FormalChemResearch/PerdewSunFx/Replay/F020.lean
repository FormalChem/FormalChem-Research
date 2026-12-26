module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W010
public import FormalChemResearch.PerdewSunFx.Blocks.W011
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W010
meta import FormalChemResearch.PerdewSunFx.Blocks.W011
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_14 : ℕ := eval% propose (142740553728, 213339078656) (538414415872, 583511572480) false word2_14
theorem good2_14 : approve (142740553728, 213339078656) (538414415872, 583511572480) false word2_14 base2_14 = true := by decide +kernel

@[expose] def base2_15 : ℕ := eval% propose (142740553728, 213339078656) (583511572480, 630152232960) false word2_15
theorem good2_15 : approve (142740553728, 213339078656) (583511572480, 630152232960) false word2_15 base2_15 = true := by decide +kernel

@[expose] def base2_16 : ℕ := eval% propose (142740553728, 213339078656) (630152232960, 678604832768) false word2_16
theorem good2_16 : approve (142740553728, 213339078656) (630152232960, 678604832768) false word2_16 base2_16 = true := by decide +kernel

@[expose] def base2_17 : ℕ := eval% propose (142740553728, 213339078656) (678604832768, 729070698496) false word2_17
theorem good2_17 : approve (142740553728, 213339078656) (678604832768, 729070698496) false word2_17 base2_17 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
