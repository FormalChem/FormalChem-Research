module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L172
public import FormalChemResearch.PerdewSunFx.Replay.L173
public import FormalChemResearch.PerdewSunFx.Replay.L174
public import FormalChemResearch.PerdewSunFx.Replay.L175

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids43 : List ℕ := [801, 802, 803, 804, 805, 806, 807, 808, 810, 811, 812, 813, 814]

theorem done43 : Complete ids43 := by
  refine insert (resolve good16_1 plan16_1 leaf16_1 801 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_1_ok
  refine insert (resolve good16_2 plan16_2 leaf16_2 802 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_2_ok
  refine insert (resolve good16_3 plan16_3 leaf16_3 803 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_3_ok
  refine insert (resolve good16_4 plan16_4 leaf16_4 804 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_4_ok
  refine insert (resolve good16_5 plan16_5 leaf16_5 805 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_5_ok
  refine insert (resolve good16_6 plan16_6 leaf16_6 806 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_6_ok
  refine insert (resolve good16_7 plan16_7 leaf16_7 807 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_7_ok
  refine insert (resolve good16_8 plan16_8 leaf16_8 808 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_8_ok
  refine insert (resolve good16_10 plan16_10 leaf16_10 810 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_10_ok
  refine insert (resolve good16_11 plan16_11 leaf16_11 811 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_11_ok
  refine insert (resolve good16_12 plan16_12 leaf16_12 812 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_12_ok
  refine insert (resolve good16_13 plan16_13 leaf16_13 813 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_13_ok
  refine insert (resolve good16_14 plan16_14 leaf16_14 814 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_14_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
