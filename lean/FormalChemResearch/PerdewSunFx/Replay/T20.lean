module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L080
public import FormalChemResearch.PerdewSunFx.Replay.L081
public import FormalChemResearch.PerdewSunFx.Replay.L082
public import FormalChemResearch.PerdewSunFx.Replay.L083

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids20 : List ℕ := [267, 268, 269, 270, 271, 272, 273, 274, 292, 293, 294, 295, 296, 297, 298]

theorem done20 : Complete ids20 := by
  refine insert (resolve good5_17 plan5_17 leaf5_17 267 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_17_ok
  refine insert (resolve good5_18 plan5_18 leaf5_18 268 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_18_ok
  refine insert (resolve good5_19 plan5_19 leaf5_19 269 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_19_ok
  refine insert (resolve good5_20 plan5_20 leaf5_20 270 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_20_ok
  refine insert (resolve good5_21 plan5_21 leaf5_21 271 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_21_ok
  refine insert (resolve good5_22 plan5_22 leaf5_22 272 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_22_ok
  refine insert (resolve good5_23 plan5_23 leaf5_23 273 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_23_ok
  refine insert (resolve good5_24 plan5_24 leaf5_24 274 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_24_ok
  refine insert (resolve good5_42 plan5_42 leaf5_42 292 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_42_ok
  refine insert (resolve good5_43 plan5_43 leaf5_43 293 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_43_ok
  refine insert (resolve good5_44 plan5_44 leaf5_44 294 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_44_ok
  refine insert (resolve good5_45 plan5_45 leaf5_45 295 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_45_ok
  refine insert (resolve good5_46 plan5_46 leaf5_46 296 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_46_ok
  refine insert (resolve good5_47 plan5_47 leaf5_47 297 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_47_ok
  refine insert (resolve good5_48 plan5_48 leaf5_48 298 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_48_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
