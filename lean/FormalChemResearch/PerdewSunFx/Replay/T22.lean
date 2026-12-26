module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L088
public import FormalChemResearch.PerdewSunFx.Replay.L089
public import FormalChemResearch.PerdewSunFx.Replay.L090
public import FormalChemResearch.PerdewSunFx.Replay.L091

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids22 : List ℕ := [303, 304, 305, 306, 307, 308, 309, 310, 311]

theorem done22 : Complete ids22 := by
  refine insert (resolve good6_3 plan6_3 leaf6_3 303 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_3_ok
  refine insert (resolve good6_4 plan6_4 leaf6_4 304 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_4_ok
  refine insert (resolve good6_5 plan6_5 leaf6_5 305 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_5_ok
  refine insert (resolve good6_6 plan6_6 leaf6_6 306 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_6_ok
  refine insert (resolve good6_7 plan6_7 leaf6_7 307 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_7_ok
  refine insert (resolve good6_8 plan6_8 leaf6_8 308 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_8_ok
  refine insert (resolve good6_9 plan6_9 leaf6_9 309 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_9_ok
  refine insert (resolve good6_10 plan6_10 leaf6_10 310 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_10_ok
  refine insert (resolve good6_11 plan6_11 leaf6_11 311 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_11_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
