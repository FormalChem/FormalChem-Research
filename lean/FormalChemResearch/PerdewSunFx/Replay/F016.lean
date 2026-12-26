module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W008
public import FormalChemResearch.PerdewSunFx.Blocks.W009
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W008
meta import FormalChemResearch.PerdewSunFx.Blocks.W009
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base1_48 : ℕ := eval% propose (71538049024, 142740553728) (1020725821440, 1089445298176) true word1_48
theorem good1_48 : approve (71538049024, 142740553728) (1020725821440, 1089445298176) true word1_48 base1_48 = true := by decide +kernel

@[expose] def base1_49 : ℕ := eval% propose (71538049024, 142740553728) (1089445298176, 1099511627776) true word1_49
theorem good1_49 : approve (71538049024, 142740553728) (1089445298176, 1099511627776) true word1_49 base1_49 = true := by decide +kernel

@[expose] def base2_0 : ℕ := eval% propose (142740553728, 213339078656) (0, 35769024512) false word2_0
theorem good2_0 : approve (142740553728, 213339078656) (0, 35769024512) false word2_0 base2_0 = true := by decide +kernel

@[expose] def base2_1 : ℕ := eval% propose (142740553728, 213339078656) (35769024512, 71605157888) false word2_1
theorem good2_1 : approve (142740553728, 213339078656) (35769024512, 71605157888) false word2_1 base2_1 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
