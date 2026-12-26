module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L184
public import FormalChemResearch.PerdewSunFx.Replay.L185
public import FormalChemResearch.PerdewSunFx.Replay.L186
public import FormalChemResearch.PerdewSunFx.Replay.L187

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids46 : List ℕ := [951, 952, 953, 954, 955, 956, 1000, 1001, 1003, 1004]

theorem done46 : Complete ids46 := by
  refine insert (resolve good19_1 plan19_1 leaf19_1 951 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_1_ok
  refine insert (resolve good19_2 plan19_2 leaf19_2 952 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_2_ok
  refine insert (resolve good19_3 plan19_3 leaf19_3 953 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_3_ok
  refine insert (resolve good19_4 plan19_4 leaf19_4 954 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_4_ok
  refine insert (resolve good19_5 plan19_5 leaf19_5 955 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_5_ok
  refine insert (resolve good19_6 plan19_6 leaf19_6 956 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_6_ok
  refine insert (resolve good20_0 plan20_0 leaf20_0 1000 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word20_0_ok
  refine insert (resolve good20_1 plan20_1 leaf20_1 1001 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word20_1_ok
  refine insert (resolve good20_3 plan20_3 leaf20_3 1003 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word20_3_ok
  refine insert (resolve good20_4 plan20_4 leaf20_4 1004 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word20_4_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
