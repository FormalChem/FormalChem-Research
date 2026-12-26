module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W016
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W016
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base3_41 : ℕ := eval% propose (213339078656, 283065188352) (630152232960, 678604832768) true word3_41
theorem good3_41 : approve (213339078656, 283065188352) (630152232960, 678604832768) true word3_41 base3_41 = true := by decide +kernel

@[expose] def base3_42 : ℕ := eval% propose (213339078656, 283065188352) (678604832768, 729070698496) true word3_42
theorem good3_42 : approve (213339078656, 283065188352) (678604832768, 729070698496) true word3_42 base3_42 = true := by decide +kernel

@[expose] def base3_43 : ℕ := eval% propose (213339078656, 283065188352) (729070698496, 781751156736) true word3_43
theorem good3_43 : approve (213339078656, 283065188352) (729070698496, 781751156736) true word3_43 base3_43 = true := by decide +kernel

@[expose] def base3_44 : ℕ := eval% propose (213339078656, 283065188352) (781751156736, 836914642944) true word3_44
theorem good3_44 : approve (213339078656, 283065188352) (781751156736, 836914642944) true word3_44 base3_44 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
