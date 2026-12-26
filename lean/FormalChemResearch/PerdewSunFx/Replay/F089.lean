module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W046
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W046
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_7 : ℕ := eval% propose (721755832320, 774167855104) (254745247744, 292728864768) false word11_7
theorem good11_7 : approve (721755832320, 774167855104) (254745247744, 292728864768) false word11_7 base11_7 = true := by decide +kernel

@[expose] def base11_8 : ℕ := eval% propose (721755832320, 774167855104) (292728864768, 331383570432) false word11_8
theorem good11_8 : approve (721755832320, 774167855104) (292728864768, 331383570432) false word11_8 base11_8 = true := by decide +kernel

@[expose] def base11_9 : ℕ := eval% propose (721755832320, 774167855104) (331383570432, 370776473600) false word11_9
theorem good11_9 : approve (721755832320, 774167855104) (331383570432, 370776473600) false word11_9 base11_9 = true := by decide +kernel

@[expose] def base11_10 : ℕ := eval% propose (721755832320, 774167855104) (370776473600, 411041792000) false word11_10
theorem good11_10 : approve (721755832320, 774167855104) (370776473600, 411041792000) false word11_10 base11_10 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
