module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W047
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W047
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_15 : ℕ := eval% propose (721755832320, 774167855104) (583511572480, 630152232960) false word11_15
theorem good11_15 : approve (721755832320, 774167855104) (583511572480, 630152232960) false word11_15 base11_15 = true := by decide +kernel

@[expose] def base11_16 : ℕ := eval% propose (721755832320, 774167855104) (630152232960, 678604832768) false word11_16
theorem good11_16 : approve (721755832320, 774167855104) (630152232960, 678604832768) false word11_16 base11_16 = true := by decide +kernel

@[expose] def base11_17 : ℕ := eval% propose (721755832320, 774167855104) (678604832768, 729070698496) false word11_17
theorem good11_17 : approve (721755832320, 774167855104) (678604832768, 729070698496) false word11_17 base11_17 = true := by decide +kernel

@[expose] def base11_18 : ℕ := eval% propose (721755832320, 774167855104) (729070698496, 781751156736) false word11_18
theorem good11_18 : approve (721755832320, 774167855104) (729070698496, 781751156736) false word11_18 base11_18 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
