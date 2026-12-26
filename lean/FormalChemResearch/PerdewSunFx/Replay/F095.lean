module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W049
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W049
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_5 : ℕ := eval% propose (774167855104, 823358652416) (180388626432, 217298501632) false word12_5
theorem good12_5 : approve (774167855104, 823358652416) (180388626432, 217298501632) false word12_5 base12_5 = true := by decide +kernel

@[expose] def base12_6 : ℕ := eval% propose (774167855104, 823358652416) (217298501632, 254745247744) false word12_6
theorem good12_6 : approve (774167855104, 823358652416) (217298501632, 254745247744) false word12_6 base12_6 = true := by decide +kernel

@[expose] def base12_7 : ℕ := eval% propose (774167855104, 823358652416) (254745247744, 292728864768) false word12_7
theorem good12_7 : approve (774167855104, 823358652416) (254745247744, 292728864768) false word12_7 base12_7 = true := by decide +kernel

@[expose] def base12_8 : ℕ := eval% propose (774167855104, 823358652416) (292728864768, 331383570432) false word12_8
theorem good12_8 : approve (774167855104, 823358652416) (292728864768, 331383570432) false word12_8 base12_8 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
