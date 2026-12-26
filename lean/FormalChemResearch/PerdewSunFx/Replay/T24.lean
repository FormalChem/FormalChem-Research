module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L096
public import FormalChemResearch.PerdewSunFx.Replay.L097
public import FormalChemResearch.PerdewSunFx.Replay.L098
public import FormalChemResearch.PerdewSunFx.Replay.L099

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids24 : List ℕ := [345, 346, 347, 348, 349, 350, 351, 352]

theorem done24 : Complete ids24 := by
  refine insert (resolve good6_45 plan6_45 leaf6_45 345 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_45_ok
  refine insert (resolve good6_46 plan6_46 leaf6_46 346 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_46_ok
  refine insert (resolve good6_47 plan6_47 leaf6_47 347 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_47_ok
  refine insert (resolve good6_48 plan6_48 leaf6_48 348 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_48_ok
  refine insert (resolve good6_49 plan6_49 leaf6_49 349 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_49_ok
  refine insert (resolve good7_0 plan7_0 leaf7_0 350 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_0_ok
  refine insert (resolve good7_1 plan7_1 leaf7_1 351 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_1_ok
  refine insert (resolve good7_2 plan7_2 leaf7_2 352 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
