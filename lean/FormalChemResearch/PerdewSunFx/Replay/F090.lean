module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W046
public import FormalChemResearch.PerdewSunFx.Blocks.W047
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W046
meta import FormalChemResearch.PerdewSunFx.Blocks.W047
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_11 : ℕ := eval% propose (721755832320, 774167855104) (411041792000, 452313743360) false word11_11
theorem good11_11 : approve (721755832320, 774167855104) (411041792000, 452313743360) false word11_11 base11_11 = true := by decide +kernel

@[expose] def base11_12 : ℕ := eval% propose (721755832320, 774167855104) (452313743360, 494726545408) false word11_12
theorem good11_12 : approve (721755832320, 774167855104) (452313743360, 494726545408) false word11_12 base11_12 = true := by decide +kernel

@[expose] def base11_13 : ℕ := eval% propose (721755832320, 774167855104) (494726545408, 538414415872) false word11_13
theorem good11_13 : approve (721755832320, 774167855104) (494726545408, 538414415872) false word11_13 base11_13 = true := by decide +kernel

@[expose] def base11_14 : ℕ := eval% propose (721755832320, 774167855104) (538414415872, 583511572480) false word11_14
theorem good11_14 : approve (721755832320, 774167855104) (538414415872, 583511572480) false word11_14 base11_14 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
