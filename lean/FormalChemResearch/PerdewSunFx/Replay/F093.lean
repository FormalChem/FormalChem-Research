module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W048
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W048
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_47 : ℕ := eval% propose (721755832320, 774167855104) (956032876544, 1020725821440) true word11_47
theorem good11_47 : approve (721755832320, 774167855104) (956032876544, 1020725821440) true word11_47 base11_47 = true := by decide +kernel

@[expose] def base11_48 : ℕ := eval% propose (721755832320, 774167855104) (1020725821440, 1089445298176) true word11_48
theorem good11_48 : approve (721755832320, 774167855104) (1020725821440, 1089445298176) true word11_48 base11_48 = true := by decide +kernel

@[expose] def base11_49 : ℕ := eval% propose (721755832320, 774167855104) (1089445298176, 1099511627776) true word11_49
theorem good11_49 : approve (721755832320, 774167855104) (1089445298176, 1099511627776) true word11_49 base11_49 = true := by decide +kernel

@[expose] def base12_0 : ℕ := eval% propose (774167855104, 823358652416) (0, 35769024512) false word12_0
theorem good12_0 : approve (774167855104, 823358652416) (0, 35769024512) false word12_0 base12_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
