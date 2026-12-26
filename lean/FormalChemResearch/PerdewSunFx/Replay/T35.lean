module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L140
public import FormalChemResearch.PerdewSunFx.Replay.L141
public import FormalChemResearch.PerdewSunFx.Replay.L142
public import FormalChemResearch.PerdewSunFx.Replay.L143

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids35 : List ℕ := [553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 573, 574, 597]

theorem done35 : Complete ids35 := by
  refine insert (resolve good11_3 plan11_3 leaf11_3 553 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_3_ok
  refine insert (resolve good11_4 plan11_4 leaf11_4 554 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_4_ok
  refine insert (resolve good11_5 plan11_5 leaf11_5 555 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_5_ok
  refine insert (resolve good11_6 plan11_6 leaf11_6 556 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_6_ok
  refine insert (resolve good11_7 plan11_7 leaf11_7 557 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_7_ok
  refine insert (resolve good11_8 plan11_8 leaf11_8 558 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_8_ok
  refine insert (resolve good11_9 plan11_9 leaf11_9 559 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_9_ok
  refine insert (resolve good11_10 plan11_10 leaf11_10 560 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_10_ok
  refine insert (resolve good11_11 plan11_11 leaf11_11 561 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_11_ok
  refine insert (resolve good11_12 plan11_12 leaf11_12 562 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_12_ok
  refine insert (resolve good11_13 plan11_13 leaf11_13 563 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_13_ok
  refine insert (resolve good11_14 plan11_14 leaf11_14 564 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_14_ok
  refine insert (resolve good11_15 plan11_15 leaf11_15 565 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_15_ok
  refine insert (resolve good11_16 plan11_16 leaf11_16 566 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_16_ok
  refine insert (resolve good11_17 plan11_17 leaf11_17 567 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_17_ok
  refine insert (resolve good11_18 plan11_18 leaf11_18 568 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_18_ok
  refine insert (resolve good11_19 plan11_19 leaf11_19 569 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_19_ok
  refine insert (resolve good11_20 plan11_20 leaf11_20 570 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_20_ok
  refine insert (resolve good11_23 plan11_23 leaf11_23 573 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_23_ok
  refine insert (resolve good11_24 plan11_24 leaf11_24 574 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_24_ok
  refine insert (resolve good11_47 plan11_47 leaf11_47 597 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_47_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
