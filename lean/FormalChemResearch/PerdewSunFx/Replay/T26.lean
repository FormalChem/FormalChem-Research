module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L104
public import FormalChemResearch.PerdewSunFx.Replay.L105
public import FormalChemResearch.PerdewSunFx.Replay.L106
public import FormalChemResearch.PerdewSunFx.Replay.L107

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids26 : List ℕ := [363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 393, 394, 395, 396, 397, 398]

theorem done26 : Complete ids26 := by
  refine insert (resolve good7_13 plan7_13 leaf7_13 363 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_13_ok
  refine insert (resolve good7_14 plan7_14 leaf7_14 364 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_14_ok
  refine insert (resolve good7_15 plan7_15 leaf7_15 365 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_15_ok
  refine insert (resolve good7_16 plan7_16 leaf7_16 366 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_16_ok
  refine insert (resolve good7_17 plan7_17 leaf7_17 367 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_17_ok
  refine insert (resolve good7_18 plan7_18 leaf7_18 368 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_18_ok
  refine insert (resolve good7_19 plan7_19 leaf7_19 369 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_19_ok
  refine insert (resolve good7_20 plan7_20 leaf7_20 370 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_20_ok
  refine insert (resolve good7_21 plan7_21 leaf7_21 371 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_21_ok
  refine insert (resolve good7_22 plan7_22 leaf7_22 372 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_22_ok
  refine insert (resolve good7_23 plan7_23 leaf7_23 373 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_23_ok
  refine insert (resolve good7_24 plan7_24 leaf7_24 374 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_24_ok
  refine insert (resolve good7_43 plan7_43 leaf7_43 393 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_43_ok
  refine insert (resolve good7_44 plan7_44 leaf7_44 394 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_44_ok
  refine insert (resolve good7_45 plan7_45 leaf7_45 395 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_45_ok
  refine insert (resolve good7_46 plan7_46 leaf7_46 396 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_46_ok
  refine insert (resolve good7_47 plan7_47 leaf7_47 397 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_47_ok
  refine insert (resolve good7_48 plan7_48 leaf7_48 398 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_48_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
