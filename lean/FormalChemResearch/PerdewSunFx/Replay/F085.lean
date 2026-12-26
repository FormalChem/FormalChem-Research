module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W043
public import FormalChemResearch.PerdewSunFx.Blocks.W044
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W043
meta import FormalChemResearch.PerdewSunFx.Blocks.W044
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base10_18 : ℕ := eval% propose (666256801792, 721755832320) (729070698496, 781751156736) false word10_18
theorem good10_18 : approve (666256801792, 721755832320) (729070698496, 781751156736) false word10_18 base10_18 = true := by decide +kernel

@[expose] def base10_19 : ℕ := eval% propose (666256801792, 721755832320) (781751156736, 836914642944) false word10_19
theorem good10_19 : approve (666256801792, 721755832320) (781751156736, 836914642944) false word10_19 base10_19 = true := by decide +kernel

@[expose] def base10_20 : ℕ := eval% propose (666256801792, 721755832320) (836914642944, 894896701440) false word10_20
theorem good10_20 : approve (666256801792, 721755832320) (836914642944, 894896701440) false word10_20 base10_20 = true := by decide +kernel

@[expose] def base10_21 : ℕ := eval% propose (666256801792, 721755832320) (894896701440, 956032876544) false word10_21
theorem good10_21 : approve (666256801792, 721755832320) (894896701440, 956032876544) false word10_21 base10_21 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
