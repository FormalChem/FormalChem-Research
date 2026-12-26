module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W041
public import FormalChemResearch.PerdewSunFx.Blocks.W042
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W041
meta import FormalChemResearch.PerdewSunFx.Blocks.W042
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_2 : ℕ := eval% propose (666256801792, 721755832320) (71605157888, 107575508992) false word10_2
theorem good10_2 : approve (666256801792, 721755832320) (71605157888, 107575508992) false word10_2 base10_2 = true := by decide +kernel

@[expose] def base10_3 : ℕ := eval% propose (666256801792, 721755832320) (107575508992, 143814295552) false word10_3
theorem good10_3 : approve (666256801792, 721755832320) (107575508992, 143814295552) false word10_3 base10_3 = true := by decide +kernel

@[expose] def base10_4 : ℕ := eval% propose (666256801792, 721755832320) (143814295552, 180388626432) false word10_4
theorem good10_4 : approve (666256801792, 721755832320) (143814295552, 180388626432) false word10_4 base10_4 = true := by decide +kernel

@[expose] def base10_5 : ℕ := eval% propose (666256801792, 721755832320) (180388626432, 217298501632) false word10_5
theorem good10_5 : approve (666256801792, 721755832320) (180388626432, 217298501632) false word10_5 base10_5 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
