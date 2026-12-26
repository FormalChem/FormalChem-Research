module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L132
public import FormalChemResearch.PerdewSunFx.Replay.L133
public import FormalChemResearch.PerdewSunFx.Replay.L134
public import FormalChemResearch.PerdewSunFx.Replay.L135

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids33 : List ℕ := [503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 546]

theorem done33 : Complete ids33 := by
  refine insert (resolve good10_3 plan10_3 leaf10_3 503 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_3_ok
  refine insert (resolve good10_4 plan10_4 leaf10_4 504 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_4_ok
  refine insert (resolve good10_5 plan10_5 leaf10_5 505 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_5_ok
  refine insert (resolve good10_6 plan10_6 leaf10_6 506 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_6_ok
  refine insert (resolve good10_7 plan10_7 leaf10_7 507 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_7_ok
  refine insert (resolve good10_8 plan10_8 leaf10_8 508 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_8_ok
  refine insert (resolve good10_9 plan10_9 leaf10_9 509 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_9_ok
  refine insert (resolve good10_10 plan10_10 leaf10_10 510 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_10_ok
  refine insert (resolve good10_11 plan10_11 leaf10_11 511 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_11_ok
  refine insert (resolve good10_12 plan10_12 leaf10_12 512 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_12_ok
  refine insert (resolve good10_13 plan10_13 leaf10_13 513 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_13_ok
  refine insert (resolve good10_14 plan10_14 leaf10_14 514 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_14_ok
  refine insert (resolve good10_15 plan10_15 leaf10_15 515 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_15_ok
  refine insert (resolve good10_16 plan10_16 leaf10_16 516 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_16_ok
  refine insert (resolve good10_17 plan10_17 leaf10_17 517 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_17_ok
  refine insert (resolve good10_18 plan10_18 leaf10_18 518 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_18_ok
  refine insert (resolve good10_19 plan10_19 leaf10_19 519 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_19_ok
  refine insert (resolve good10_20 plan10_20 leaf10_20 520 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_20_ok
  refine insert (resolve good10_21 plan10_21 leaf10_21 521 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_21_ok
  refine insert (resolve good10_22 plan10_22 leaf10_22 522 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_22_ok
  refine insert (resolve good10_46 plan10_46 leaf10_46 546 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_46_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
