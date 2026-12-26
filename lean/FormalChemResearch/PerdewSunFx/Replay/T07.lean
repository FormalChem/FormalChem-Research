module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L028
public import FormalChemResearch.PerdewSunFx.Replay.L029
public import FormalChemResearch.PerdewSunFx.Replay.L030
public import FormalChemResearch.PerdewSunFx.Replay.L031

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids07 : List ℕ := [96, 97, 98, 99, 100, 101, 102]

theorem done07 : Complete ids07 := by
  refine insert (resolve good1_46 plan1_46 leaf1_46 96 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_46_ok
  refine insert (resolve good1_47 plan1_47 leaf1_47 97 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_47_ok
  refine insert (resolve good1_48 plan1_48 leaf1_48 98 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_48_ok
  refine insert (resolve good1_49 plan1_49 leaf1_49 99 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_49_ok
  refine insert (resolve good2_0 plan2_0 leaf2_0 100 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_0_ok
  refine insert (resolve good2_1 plan2_1 leaf2_1 101 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_1_ok
  refine insert (resolve good2_2 plan2_2 leaf2_2 102 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
