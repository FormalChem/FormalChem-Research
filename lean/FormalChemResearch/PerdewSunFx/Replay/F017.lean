module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W009
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W009
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base2_2 : ℕ := eval% propose (142740553728, 213339078656) (71605157888, 107575508992) false word2_2
theorem good2_2 : approve (142740553728, 213339078656) (71605157888, 107575508992) false word2_2 base2_2 = true := by decide +kernel

@[expose] def base2_3 : ℕ := eval% propose (142740553728, 213339078656) (107575508992, 143814295552) false word2_3
theorem good2_3 : approve (142740553728, 213339078656) (107575508992, 143814295552) false word2_3 base2_3 = true := by decide +kernel

@[expose] def base2_4 : ℕ := eval% propose (142740553728, 213339078656) (143814295552, 180388626432) false word2_4
theorem good2_4 : approve (142740553728, 213339078656) (143814295552, 180388626432) false word2_4 base2_4 = true := by decide +kernel

@[expose] def base2_5 : ℕ := eval% propose (142740553728, 213339078656) (180388626432, 217298501632) false word2_5
theorem good2_5 : approve (142740553728, 213339078656) (180388626432, 217298501632) false word2_5 base2_5 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
