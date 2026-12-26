module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L072
public import FormalChemResearch.PerdewSunFx.Replay.L073
public import FormalChemResearch.PerdewSunFx.Replay.L074
public import FormalChemResearch.PerdewSunFx.Replay.L075

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids18 : List ℕ := [251, 252, 253, 254]

theorem done18 : Complete ids18 := by
  refine insert (resolve good5_1 plan5_1 leaf5_1 251 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_1_ok
  refine insert (resolve good5_2 plan5_2 leaf5_2 252 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_2_ok
  refine insert (resolve good5_3 plan5_3 leaf5_3 253 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_3_ok
  refine insert (resolve good5_4 plan5_4 leaf5_4 254 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_4_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
