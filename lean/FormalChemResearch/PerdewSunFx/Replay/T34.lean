module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L136
public import FormalChemResearch.PerdewSunFx.Replay.L137
public import FormalChemResearch.PerdewSunFx.Replay.L138
public import FormalChemResearch.PerdewSunFx.Replay.L139

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids34 : List ℕ := [547, 548, 549, 550, 551, 552]

theorem done34 : Complete ids34 := by
  refine insert (resolve good10_47 plan10_47 leaf10_47 547 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_47_ok
  refine insert (resolve good10_48 plan10_48 leaf10_48 548 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_48_ok
  refine insert (resolve good10_49 plan10_49 leaf10_49 549 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_49_ok
  refine insert (resolve good11_0 plan11_0 leaf11_0 550 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_0_ok
  refine insert (resolve good11_1 plan11_1 leaf11_1 551 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_1_ok
  refine insert (resolve good11_2 plan11_2 leaf11_2 552 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
