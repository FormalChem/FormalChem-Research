module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L076
public import FormalChemResearch.PerdewSunFx.Replay.L077
public import FormalChemResearch.PerdewSunFx.Replay.L078
public import FormalChemResearch.PerdewSunFx.Replay.L079

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids19 : List ℕ := [255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266]

theorem done19 : Complete ids19 := by
  refine insert (resolve good5_5 plan5_5 leaf5_5 255 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_5_ok
  refine insert (resolve good5_6 plan5_6 leaf5_6 256 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_6_ok
  refine insert (resolve good5_7 plan5_7 leaf5_7 257 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_7_ok
  refine insert (resolve good5_8 plan5_8 leaf5_8 258 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_8_ok
  refine insert (resolve good5_9 plan5_9 leaf5_9 259 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_9_ok
  refine insert (resolve good5_10 plan5_10 leaf5_10 260 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_10_ok
  refine insert (resolve good5_11 plan5_11 leaf5_11 261 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_11_ok
  refine insert (resolve good5_12 plan5_12 leaf5_12 262 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_12_ok
  refine insert (resolve good5_13 plan5_13 leaf5_13 263 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_13_ok
  refine insert (resolve good5_14 plan5_14 leaf5_14 264 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_14_ok
  refine insert (resolve good5_15 plan5_15 leaf5_15 265 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_15_ok
  refine insert (resolve good5_16 plan5_16 leaf5_16 266 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_16_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
