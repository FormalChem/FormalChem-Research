module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L128
public import FormalChemResearch.PerdewSunFx.Replay.L129
public import FormalChemResearch.PerdewSunFx.Replay.L130
public import FormalChemResearch.PerdewSunFx.Replay.L131

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids32 : List ℕ := [497, 498, 499, 500, 501, 502]

theorem done32 : Complete ids32 := by
  refine insert (resolve good9_47 plan9_47 leaf9_47 497 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_47_ok
  refine insert (resolve good9_48 plan9_48 leaf9_48 498 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_48_ok
  refine insert (resolve good9_49 plan9_49 leaf9_49 499 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_49_ok
  refine insert (resolve good10_0 plan10_0 leaf10_0 500 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_0_ok
  refine insert (resolve good10_1 plan10_1 leaf10_1 501 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_1_ok
  refine insert (resolve good10_2 plan10_2 leaf10_2 502 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
