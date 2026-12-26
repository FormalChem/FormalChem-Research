module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W030
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W030
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base7_4 : ℕ := eval% propose (483854909440, 547071459328) (143814295552, 180388626432) false word7_4
theorem good7_4 : approve (483854909440, 547071459328) (143814295552, 180388626432) false word7_4 base7_4 = true := by decide +kernel

@[expose] def base7_5 : ℕ := eval% propose (483854909440, 547071459328) (180388626432, 217298501632) false word7_5
theorem good7_5 : approve (483854909440, 547071459328) (180388626432, 217298501632) false word7_5 base7_5 = true := by decide +kernel

@[expose] def base7_6 : ℕ := eval% propose (483854909440, 547071459328) (217298501632, 254745247744) false word7_6
theorem good7_6 : approve (483854909440, 547071459328) (217298501632, 254745247744) false word7_6 base7_6 = true := by decide +kernel

@[expose] def base7_7 : ℕ := eval% propose (483854909440, 547071459328) (254745247744, 292728864768) false word7_7
theorem good7_7 : approve (483854909440, 547071459328) (254745247744, 292728864768) false word7_7 base7_7 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
