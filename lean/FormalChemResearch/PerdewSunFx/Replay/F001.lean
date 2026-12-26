module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W001
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W001
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base0_4 : ℕ := eval% propose (0, 71538049024) (143814295552, 180388626432) false word0_4
theorem good0_4 : approve (0, 71538049024) (143814295552, 180388626432) false word0_4 base0_4 = true := by decide +kernel

@[expose] def base0_5 : ℕ := eval% propose (0, 71538049024) (180388626432, 217298501632) false word0_5
theorem good0_5 : approve (0, 71538049024) (180388626432, 217298501632) false word0_5 base0_5 = true := by decide +kernel

@[expose] def base0_6 : ℕ := eval% propose (0, 71538049024) (217298501632, 254745247744) false word0_6
theorem good0_6 : approve (0, 71538049024) (217298501632, 254745247744) false word0_6 base0_6 = true := by decide +kernel

@[expose] def base0_7 : ℕ := eval% propose (0, 71538049024) (254745247744, 292728864768) false word0_7
theorem good0_7 : approve (0, 71538049024) (254745247744, 292728864768) false word0_7 base0_7 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
