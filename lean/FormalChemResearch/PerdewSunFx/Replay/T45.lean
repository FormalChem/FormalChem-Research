module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L180
public import FormalChemResearch.PerdewSunFx.Replay.L181
public import FormalChemResearch.PerdewSunFx.Replay.L182
public import FormalChemResearch.PerdewSunFx.Replay.L183

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids45 : List ℕ := [900, 901, 902, 903, 904, 907, 908, 909, 950]

theorem done45 : Complete ids45 := by
  refine insert (resolve good18_0 plan18_0 leaf18_0 900 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_0_ok
  refine insert (resolve good18_1 plan18_1 leaf18_1 901 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_1_ok
  refine insert (resolve good18_2 plan18_2 leaf18_2 902 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_2_ok
  refine insert (resolve good18_3 plan18_3 leaf18_3 903 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_3_ok
  refine insert (resolve good18_4 plan18_4 leaf18_4 904 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_4_ok
  refine insert (resolve good18_7 plan18_7 leaf18_7 907 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_7_ok
  refine insert (resolve good18_8 plan18_8 leaf18_8 908 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_8_ok
  refine insert (resolve good18_9 plan18_9 leaf18_9 909 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_9_ok
  refine insert (resolve good19_0 plan19_0 leaf19_0 950 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
