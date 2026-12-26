module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W014
public import FormalChemResearch.PerdewSunFx.Blocks.W015
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W014
meta import FormalChemResearch.PerdewSunFx.Blocks.W015
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_13 : ℕ := eval% propose (213339078656, 283065188352) (494726545408, 538414415872) false word3_13
theorem good3_13 : approve (213339078656, 283065188352) (494726545408, 538414415872) false word3_13 base3_13 = true := by decide +kernel

@[expose] def base3_14 : ℕ := eval% propose (213339078656, 283065188352) (538414415872, 583511572480) false word3_14
theorem good3_14 : approve (213339078656, 283065188352) (538414415872, 583511572480) false word3_14 base3_14 = true := by decide +kernel

@[expose] def base3_15 : ℕ := eval% propose (213339078656, 283065188352) (583511572480, 630152232960) false word3_15
theorem good3_15 : approve (213339078656, 283065188352) (583511572480, 630152232960) false word3_15 base3_15 = true := by decide +kernel

@[expose] def base3_16 : ℕ := eval% propose (213339078656, 283065188352) (630152232960, 678604832768) false word3_16
theorem good3_16 : approve (213339078656, 283065188352) (630152232960, 678604832768) false word3_16 base3_16 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
