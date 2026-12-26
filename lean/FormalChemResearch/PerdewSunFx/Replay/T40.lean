module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L160
public import FormalChemResearch.PerdewSunFx.Replay.L161
public import FormalChemResearch.PerdewSunFx.Replay.L162
public import FormalChemResearch.PerdewSunFx.Replay.L163

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids40 : List ℕ := [701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 712, 713, 714, 715, 716, 717, 718, 719]

theorem done40 : Complete ids40 := by
  refine insert (resolve good14_1 plan14_1 leaf14_1 701 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_1_ok
  refine insert (resolve good14_2 plan14_2 leaf14_2 702 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_2_ok
  refine insert (resolve good14_3 plan14_3 leaf14_3 703 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_3_ok
  refine insert (resolve good14_4 plan14_4 leaf14_4 704 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_4_ok
  refine insert (resolve good14_5 plan14_5 leaf14_5 705 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_5_ok
  refine insert (resolve good14_6 plan14_6 leaf14_6 706 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_6_ok
  refine insert (resolve good14_7 plan14_7 leaf14_7 707 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_7_ok
  refine insert (resolve good14_8 plan14_8 leaf14_8 708 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_8_ok
  refine insert (resolve good14_9 plan14_9 leaf14_9 709 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_9_ok
  refine insert (resolve good14_10 plan14_10 leaf14_10 710 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_10_ok
  refine insert (resolve good14_12 plan14_12 leaf14_12 712 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_12_ok
  refine insert (resolve good14_13 plan14_13 leaf14_13 713 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_13_ok
  refine insert (resolve good14_14 plan14_14 leaf14_14 714 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_14_ok
  refine insert (resolve good14_15 plan14_15 leaf14_15 715 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_15_ok
  refine insert (resolve good14_16 plan14_16 leaf14_16 716 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_16_ok
  refine insert (resolve good14_17 plan14_17 leaf14_17 717 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_17_ok
  refine insert (resolve good14_18 plan14_18 leaf14_18 718 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_18_ok
  refine insert (resolve good14_19 plan14_19 leaf14_19 719 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_19_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
