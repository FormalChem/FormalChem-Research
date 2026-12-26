module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L048
public import FormalChemResearch.PerdewSunFx.Replay.L049
public import FormalChemResearch.PerdewSunFx.Replay.L050
public import FormalChemResearch.PerdewSunFx.Replay.L051

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids12 : List ℕ := [155, 156, 157, 158, 159, 160, 161, 162, 163]

theorem done12 : Complete ids12 := by
  refine insert (resolve good3_5 plan3_5 leaf3_5 155 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_5_ok
  refine insert (resolve good3_6 plan3_6 leaf3_6 156 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_6_ok
  refine insert (resolve good3_7 plan3_7 leaf3_7 157 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_7_ok
  refine insert (resolve good3_8 plan3_8 leaf3_8 158 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_8_ok
  refine insert (resolve good3_9 plan3_9 leaf3_9 159 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_9_ok
  refine insert (resolve good3_10 plan3_10 leaf3_10 160 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_10_ok
  refine insert (resolve good3_11 plan3_11 leaf3_11 161 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_11_ok
  refine insert (resolve good3_12 plan3_12 leaf3_12 162 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_12_ok
  refine insert (resolve good3_13 plan3_13 leaf3_13 163 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_13_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
