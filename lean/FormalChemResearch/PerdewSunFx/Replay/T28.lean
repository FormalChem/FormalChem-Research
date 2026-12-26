module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L112
public import FormalChemResearch.PerdewSunFx.Replay.L113
public import FormalChemResearch.PerdewSunFx.Replay.L114
public import FormalChemResearch.PerdewSunFx.Replay.L115

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids28 : List ℕ := [403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414]

theorem done28 : Complete ids28 := by
  refine insert (resolve good8_3 plan8_3 leaf8_3 403 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_3_ok
  refine insert (resolve good8_4 plan8_4 leaf8_4 404 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_4_ok
  refine insert (resolve good8_5 plan8_5 leaf8_5 405 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_5_ok
  refine insert (resolve good8_6 plan8_6 leaf8_6 406 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_6_ok
  refine insert (resolve good8_7 plan8_7 leaf8_7 407 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_7_ok
  refine insert (resolve good8_8 plan8_8 leaf8_8 408 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_8_ok
  refine insert (resolve good8_9 plan8_9 leaf8_9 409 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_9_ok
  refine insert (resolve good8_10 plan8_10 leaf8_10 410 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_10_ok
  refine insert (resolve good8_11 plan8_11 leaf8_11 411 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_11_ok
  refine insert (resolve good8_12 plan8_12 leaf8_12 412 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_12_ok
  refine insert (resolve good8_13 plan8_13 leaf8_13 413 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_13_ok
  refine insert (resolve good8_14 plan8_14 leaf8_14 414 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_14_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
