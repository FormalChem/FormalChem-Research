module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L168
public import FormalChemResearch.PerdewSunFx.Replay.L169
public import FormalChemResearch.PerdewSunFx.Replay.L170
public import FormalChemResearch.PerdewSunFx.Replay.L171

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids42 : List ℕ := [763, 764, 765, 766, 767, 800]

theorem done42 : Complete ids42 := by
  refine insert (resolve good15_13 plan15_13 leaf15_13 763 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_13_ok
  refine insert (resolve good15_14 plan15_14 leaf15_14 764 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_14_ok
  refine insert (resolve good15_15 plan15_15 leaf15_15 765 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_15_ok
  refine insert (resolve good15_16 plan15_16 leaf15_16 766 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_16_ok
  refine insert (resolve good15_17 plan15_17 leaf15_17 767 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_17_ok
  refine insert (resolve good16_0 plan16_0 leaf16_0 800 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
