module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W031
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W031
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_8 : ℕ := eval% propose (483854909440, 547071459328) (292728864768, 331383570432) false word7_8
theorem good7_8 : approve (483854909440, 547071459328) (292728864768, 331383570432) false word7_8 base7_8 = true := by decide +kernel

@[expose] def base7_9 : ℕ := eval% propose (483854909440, 547071459328) (331383570432, 370776473600) false word7_9
theorem good7_9 : approve (483854909440, 547071459328) (331383570432, 370776473600) false word7_9 base7_9 = true := by decide +kernel

@[expose] def base7_10 : ℕ := eval% propose (483854909440, 547071459328) (370776473600, 411041792000) false word7_10
theorem good7_10 : approve (483854909440, 547071459328) (370776473600, 411041792000) false word7_10 base7_10 = true := by decide +kernel

@[expose] def base7_11 : ℕ := eval% propose (483854909440, 547071459328) (411041792000, 452313743360) false word7_11
theorem good7_11 : approve (483854909440, 547071459328) (411041792000, 452313743360) false word7_11 base7_11 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
