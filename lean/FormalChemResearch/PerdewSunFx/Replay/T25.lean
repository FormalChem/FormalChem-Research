module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L100
public import FormalChemResearch.PerdewSunFx.Replay.L101
public import FormalChemResearch.PerdewSunFx.Replay.L102
public import FormalChemResearch.PerdewSunFx.Replay.L103

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids25 : List ℕ := [353, 354, 355, 356, 357, 358, 359, 360, 361, 362]

theorem done25 : Complete ids25 := by
  refine insert (resolve good7_3 plan7_3 leaf7_3 353 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_3_ok
  refine insert (resolve good7_4 plan7_4 leaf7_4 354 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_4_ok
  refine insert (resolve good7_5 plan7_5 leaf7_5 355 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_5_ok
  refine insert (resolve good7_6 plan7_6 leaf7_6 356 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_6_ok
  refine insert (resolve good7_7 plan7_7 leaf7_7 357 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_7_ok
  refine insert (resolve good7_8 plan7_8 leaf7_8 358 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_8_ok
  refine insert (resolve good7_9 plan7_9 leaf7_9 359 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_9_ok
  refine insert (resolve good7_10 plan7_10 leaf7_10 360 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_10_ok
  refine insert (resolve good7_11 plan7_11 leaf7_11 361 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_11_ok
  refine insert (resolve good7_12 plan7_12 leaf7_12 362 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_12_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
