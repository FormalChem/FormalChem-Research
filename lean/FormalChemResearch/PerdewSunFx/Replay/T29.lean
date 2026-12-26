module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L116
public import FormalChemResearch.PerdewSunFx.Replay.L117
public import FormalChemResearch.PerdewSunFx.Replay.L118
public import FormalChemResearch.PerdewSunFx.Replay.L119

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids29 : List ℕ := [415, 416, 417, 418, 419, 420, 421, 422, 423, 444, 445, 446, 447, 448, 449]

theorem done29 : Complete ids29 := by
  refine insert (resolve good8_15 plan8_15 leaf8_15 415 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_15_ok
  refine insert (resolve good8_16 plan8_16 leaf8_16 416 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_16_ok
  refine insert (resolve good8_17 plan8_17 leaf8_17 417 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_17_ok
  refine insert (resolve good8_18 plan8_18 leaf8_18 418 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_18_ok
  refine insert (resolve good8_19 plan8_19 leaf8_19 419 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_19_ok
  refine insert (resolve good8_20 plan8_20 leaf8_20 420 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_20_ok
  refine insert (resolve good8_21 plan8_21 leaf8_21 421 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_21_ok
  refine insert (resolve good8_22 plan8_22 leaf8_22 422 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_22_ok
  refine insert (resolve good8_23 plan8_23 leaf8_23 423 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_23_ok
  refine insert (resolve good8_44 plan8_44 leaf8_44 444 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_44_ok
  refine insert (resolve good8_45 plan8_45 leaf8_45 445 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_45_ok
  refine insert (resolve good8_46 plan8_46 leaf8_46 446 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_46_ok
  refine insert (resolve good8_47 plan8_47 leaf8_47 447 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_47_ok
  refine insert (resolve good8_48 plan8_48 leaf8_48 448 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_48_ok
  refine insert (resolve good8_49 plan8_49 leaf8_49 449 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_49_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
