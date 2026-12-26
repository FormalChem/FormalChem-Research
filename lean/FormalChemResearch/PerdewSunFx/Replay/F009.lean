module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W005
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W005
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_3 : ℕ := eval% propose (71538049024, 142740553728) (107575508992, 143814295552) false word1_3
theorem good1_3 : approve (71538049024, 142740553728) (107575508992, 143814295552) false word1_3 base1_3 = true := by decide +kernel

@[expose] def base1_4 : ℕ := eval% propose (71538049024, 142740553728) (143814295552, 180388626432) false word1_4
theorem good1_4 : approve (71538049024, 142740553728) (143814295552, 180388626432) false word1_4 base1_4 = true := by decide +kernel

@[expose] def base1_5 : ℕ := eval% propose (71538049024, 142740553728) (180388626432, 217298501632) false word1_5
theorem good1_5 : approve (71538049024, 142740553728) (180388626432, 217298501632) false word1_5 base1_5 = true := by decide +kernel

@[expose] def base1_6 : ℕ := eval% propose (71538049024, 142740553728) (217298501632, 254745247744) false word1_6
theorem good1_6 : approve (71538049024, 142740553728) (217298501632, 254745247744) false word1_6 base1_6 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
