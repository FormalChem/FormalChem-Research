module

public import FormalChemResearch.PerdewSunFx.FloorWord
public import FormalChemResearch.PerdewSunFx.Blocks.W050
public import FormalChemResearch.PerdewSunFx.Blocks.W051
meta import FormalChemResearch.PerdewSunFx.FloorWord
meta import FormalChemResearch.PerdewSunFx.Blocks.W050
meta import FormalChemResearch.PerdewSunFx.Blocks.W051
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def base12_17 : ℕ := eval% propose (774167855104, 823358652416) (678604832768, 729070698496) false word12_17
theorem good12_17 : approve (774167855104, 823358652416) (678604832768, 729070698496) false word12_17 base12_17 = true := by decide +kernel

@[expose] def base12_18 : ℕ := eval% propose (774167855104, 823358652416) (729070698496, 781751156736) false word12_18
theorem good12_18 : approve (774167855104, 823358652416) (729070698496, 781751156736) false word12_18 base12_18 = true := by decide +kernel

@[expose] def base12_19 : ℕ := eval% propose (774167855104, 823358652416) (781751156736, 836914642944) false word12_19
theorem good12_19 : approve (774167855104, 823358652416) (781751156736, 836914642944) false word12_19 base12_19 = true := by decide +kernel

@[expose] def base12_20 : ℕ := eval% propose (774167855104, 823358652416) (836914642944, 894896701440) false word12_20
theorem good12_20 : approve (774167855104, 823358652416) (836914642944, 894896701440) false word12_20 base12_20 = true := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Replay
