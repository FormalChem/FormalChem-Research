module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W047
public import FormalChemResearch.PerdewSunFx.Blocks.W048
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W047
meta import FormalChemResearch.PerdewSunFx.Blocks.W048
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_19 : ℕ := eval% propose (721755832320, 774167855104) (781751156736, 836914642944) false word11_19
theorem good11_19 : approve (721755832320, 774167855104) (781751156736, 836914642944) false word11_19 base11_19 = true := by decide +kernel

@[expose] def base11_20 : ℕ := eval% propose (721755832320, 774167855104) (836914642944, 894896701440) false word11_20
theorem good11_20 : approve (721755832320, 774167855104) (836914642944, 894896701440) false word11_20 base11_20 = true := by decide +kernel

@[expose] def base11_23 : ℕ := eval% propose (721755832320, 774167855104) (1020725821440, 1089445298176) false word11_23
theorem good11_23 : approve (721755832320, 774167855104) (1020725821440, 1089445298176) false word11_23 base11_23 = true := by decide +kernel

@[expose] def base11_24 : ℕ := eval% propose (721755832320, 774167855104) (1089445298176, 1099511627776) false word11_24
theorem good11_24 : approve (721755832320, 774167855104) (1089445298176, 1099511627776) false word11_24 base11_24 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
