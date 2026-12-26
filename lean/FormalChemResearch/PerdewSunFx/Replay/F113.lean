module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W058
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W058
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base15_9 : ℕ := eval% propose (911069937664, 949187772416) (331383570432, 370776473600) false word15_9
theorem good15_9 : approve (911069937664, 949187772416) (331383570432, 370776473600) false word15_9 base15_9 = true := by decide +kernel

@[expose] def base15_10 : ℕ := eval% propose (911069937664, 949187772416) (370776473600, 411041792000) false word15_10
theorem good15_10 : approve (911069937664, 949187772416) (370776473600, 411041792000) false word15_10 base15_10 = true := by decide +kernel

@[expose] def base15_11 : ℕ := eval% propose (911069937664, 949187772416) (411041792000, 452313743360) false word15_11
theorem good15_11 : approve (911069937664, 949187772416) (411041792000, 452313743360) false word15_11 base15_11 = true := by decide +kernel

@[expose] def base15_12 : ℕ := eval% propose (911069937664, 949187772416) (452313743360, 494726545408) false word15_12
theorem good15_12 : approve (911069937664, 949187772416) (452313743360, 494726545408) false word15_12 base15_12 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
