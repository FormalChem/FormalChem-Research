module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L016
public import FormalChemResearch.PerdewSunFx.Replay.L017
public import FormalChemResearch.PerdewSunFx.Replay.L018
public import FormalChemResearch.PerdewSunFx.Replay.L019

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids04 : List ℕ := [51, 52, 53, 54]

theorem done04 : Complete ids04 := by
  refine insert (resolve good1_1 plan1_1 leaf1_1 51 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_1_ok
  refine insert (resolve good1_2 plan1_2 leaf1_2 52 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_2_ok
  refine insert (resolve good1_3 plan1_3 leaf1_3 53 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_3_ok
  refine insert (resolve good1_4 plan1_4 leaf1_4 54 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_4_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
