module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L008
public import FormalChemResearch.PerdewSunFx.Replay.L009
public import FormalChemResearch.PerdewSunFx.Replay.L010
public import FormalChemResearch.PerdewSunFx.Replay.L011

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids02 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

theorem done02 : Complete ids02 := by
  refine insert (resolve good0_8 plan0_8 leaf0_8 8 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_8_ok
  refine insert (resolve good0_9 plan0_9 leaf0_9 9 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_9_ok
  refine insert (resolve good0_10 plan0_10 leaf0_10 10 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_10_ok
  refine insert (resolve good0_11 plan0_11 leaf0_11 11 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_11_ok
  refine insert (resolve good0_12 plan0_12 leaf0_12 12 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_12_ok
  refine insert (resolve good0_13 plan0_13 leaf0_13 13 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_13_ok
  refine insert (resolve good0_14 plan0_14 leaf0_14 14 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_14_ok
  refine insert (resolve good0_15 plan0_15 leaf0_15 15 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_15_ok
  refine insert (resolve good0_16 plan0_16 leaf0_16 16 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_16_ok
  refine insert (resolve good0_17 plan0_17 leaf0_17 17 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_17_ok
  refine insert (resolve good0_18 plan0_18 leaf0_18 18 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_18_ok
  refine insert (resolve good0_19 plan0_19 leaf0_19 19 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_19_ok
  refine insert (resolve good0_20 plan0_20 leaf0_20 20 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_20_ok
  refine insert (resolve good0_21 plan0_21 leaf0_21 21 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_21_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
