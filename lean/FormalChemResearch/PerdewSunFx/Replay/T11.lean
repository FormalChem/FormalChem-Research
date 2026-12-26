module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L044
public import FormalChemResearch.PerdewSunFx.Replay.L045
public import FormalChemResearch.PerdewSunFx.Replay.L046
public import FormalChemResearch.PerdewSunFx.Replay.L047

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids11 : List ℕ := [151, 152, 153, 154]

theorem done11 : Complete ids11 := by
  refine insert (resolve good3_1 plan3_1 leaf3_1 151 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_1_ok
  refine insert (resolve good3_2 plan3_2 leaf3_2 152 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_2_ok
  refine insert (resolve good3_3 plan3_3 leaf3_3 153 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_3_ok
  refine insert (resolve good3_4 plan3_4 leaf3_4 154 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_4_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
