module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L012
public import FormalChemResearch.PerdewSunFx.Replay.L013
public import FormalChemResearch.PerdewSunFx.Replay.L014
public import FormalChemResearch.PerdewSunFx.Replay.L015

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids03 : List ℕ := [22, 23, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50]

theorem done03 : Complete ids03 := by
  refine insert (resolve good0_22 plan0_22 leaf0_22 22 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_22_ok
  refine insert (resolve good0_23 plan0_23 leaf0_23 23 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_23_ok
  refine insert (resolve good0_41 plan0_41 leaf0_41 41 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_41_ok
  refine insert (resolve good0_42 plan0_42 leaf0_42 42 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_42_ok
  refine insert (resolve good0_43 plan0_43 leaf0_43 43 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_43_ok
  refine insert (resolve good0_44 plan0_44 leaf0_44 44 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_44_ok
  refine insert (resolve good0_45 plan0_45 leaf0_45 45 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_45_ok
  refine insert (resolve good0_46 plan0_46 leaf0_46 46 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_46_ok
  refine insert (resolve good0_47 plan0_47 leaf0_47 47 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_47_ok
  refine insert (resolve good0_48 plan0_48 leaf0_48 48 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_48_ok
  refine insert (resolve good0_49 plan0_49 leaf0_49 49 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_49_ok
  refine insert (resolve good1_0 plan1_0 leaf1_0 50 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
