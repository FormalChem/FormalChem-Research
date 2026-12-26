module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L120
public import FormalChemResearch.PerdewSunFx.Replay.L121
public import FormalChemResearch.PerdewSunFx.Replay.L122
public import FormalChemResearch.PerdewSunFx.Replay.L123

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids30 : List ℕ := [450, 451, 452, 453]

theorem done30 : Complete ids30 := by
  refine insert (resolve good9_0 plan9_0 leaf9_0 450 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_0_ok
  refine insert (resolve good9_1 plan9_1 leaf9_1 451 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_1_ok
  refine insert (resolve good9_2 plan9_2 leaf9_2 452 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_2_ok
  refine insert (resolve good9_3 plan9_3 leaf9_3 453 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_3_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
