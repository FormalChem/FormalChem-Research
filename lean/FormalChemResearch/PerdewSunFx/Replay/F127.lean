module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W066
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W066
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base22_0 : ℕ := eval% propose (1089311080448, 1096961490944) (0, 35769024512) false word22_0
theorem good22_0 : approve (1089311080448, 1096961490944) (0, 35769024512) false word22_0 base22_0 = true := by decide +kernel

@[expose] def base23_0 : ℕ := eval% propose (1096961490944, 1099511627776) (0, 35769024512) false word23_0
theorem good23_0 : approve (1096961490944, 1099511627776) (0, 35769024512) false word23_0 base23_0 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
