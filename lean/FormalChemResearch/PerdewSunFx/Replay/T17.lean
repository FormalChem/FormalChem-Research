module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L068
public import FormalChemResearch.PerdewSunFx.Replay.L069
public import FormalChemResearch.PerdewSunFx.Replay.L070
public import FormalChemResearch.PerdewSunFx.Replay.L071

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids17 : List ℕ := [242, 243, 244, 245, 246, 247, 248, 249, 250]

theorem done17 : Complete ids17 := by
  refine insert (resolve good4_42 plan4_42 leaf4_42 242 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_42_ok
  refine insert (resolve good4_43 plan4_43 leaf4_43 243 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_43_ok
  refine insert (resolve good4_44 plan4_44 leaf4_44 244 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_44_ok
  refine insert (resolve good4_45 plan4_45 leaf4_45 245 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_45_ok
  refine insert (resolve good4_46 plan4_46 leaf4_46 246 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_46_ok
  refine insert (resolve good4_47 plan4_47 leaf4_47 247 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_47_ok
  refine insert (resolve good4_48 plan4_48 leaf4_48 248 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_48_ok
  refine insert (resolve good4_49 plan4_49 leaf4_49 249 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_49_ok
  refine insert (resolve good5_0 plan5_0 leaf5_0 250 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
