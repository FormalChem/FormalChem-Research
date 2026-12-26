module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W045
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W045
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_49 : ℕ := eval% propose (666256801792, 721755832320) (1089445298176, 1099511627776) true word10_49
theorem good10_49 : approve (666256801792, 721755832320) (1089445298176, 1099511627776) true word10_49 base10_49 = true := by decide +kernel

@[expose] def base11_0 : ℕ := eval% propose (721755832320, 774167855104) (0, 35769024512) false word11_0
theorem good11_0 : approve (721755832320, 774167855104) (0, 35769024512) false word11_0 base11_0 = true := by decide +kernel

@[expose] def base11_1 : ℕ := eval% propose (721755832320, 774167855104) (35769024512, 71605157888) false word11_1
theorem good11_1 : approve (721755832320, 774167855104) (35769024512, 71605157888) false word11_1 base11_1 = true := by decide +kernel

@[expose] def base11_2 : ℕ := eval% propose (721755832320, 774167855104) (71605157888, 107575508992) false word11_2
theorem good11_2 : approve (721755832320, 774167855104) (71605157888, 107575508992) false word11_2 base11_2 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
