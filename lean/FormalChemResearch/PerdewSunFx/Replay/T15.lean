module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L060
public import FormalChemResearch.PerdewSunFx.Replay.L061
public import FormalChemResearch.PerdewSunFx.Replay.L062
public import FormalChemResearch.PerdewSunFx.Replay.L063

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids15 : List ℕ := [203, 204, 205, 206]

theorem done15 : Complete ids15 := by
  refine insert (resolve good4_3 plan4_3 leaf4_3 203 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_3_ok
  refine insert (resolve good4_4 plan4_4 leaf4_4 204 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_4_ok
  refine insert (resolve good4_5 plan4_5 leaf4_5 205 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_5_ok
  refine insert (resolve good4_6 plan4_6 leaf4_6 206 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_6_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
