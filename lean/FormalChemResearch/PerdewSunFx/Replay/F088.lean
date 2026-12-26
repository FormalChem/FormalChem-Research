module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W045
public import FormalChemResearch.PerdewSunFx.Blocks.W046
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W045
meta import FormalChemResearch.PerdewSunFx.Blocks.W046
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base11_3 : ℕ := eval% propose (721755832320, 774167855104) (107575508992, 143814295552) false word11_3
theorem good11_3 : approve (721755832320, 774167855104) (107575508992, 143814295552) false word11_3 base11_3 = true := by decide +kernel

@[expose] def base11_4 : ℕ := eval% propose (721755832320, 774167855104) (143814295552, 180388626432) false word11_4
theorem good11_4 : approve (721755832320, 774167855104) (143814295552, 180388626432) false word11_4 base11_4 = true := by decide +kernel

@[expose] def base11_5 : ℕ := eval% propose (721755832320, 774167855104) (180388626432, 217298501632) false word11_5
theorem good11_5 : approve (721755832320, 774167855104) (180388626432, 217298501632) false word11_5 base11_5 = true := by decide +kernel

@[expose] def base11_6 : ℕ := eval% propose (721755832320, 774167855104) (217298501632, 254745247744) false word11_6
theorem good11_6 : approve (721755832320, 774167855104) (217298501632, 254745247744) false word11_6 base11_6 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
