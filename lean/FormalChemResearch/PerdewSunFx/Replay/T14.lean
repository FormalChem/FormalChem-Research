module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L056
public import FormalChemResearch.PerdewSunFx.Replay.L057
public import FormalChemResearch.PerdewSunFx.Replay.L058
public import FormalChemResearch.PerdewSunFx.Replay.L059

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids14 : List ℕ := [198, 199, 200, 201, 202]

theorem done14 : Complete ids14 := by
  refine insert (resolve good3_48 plan3_48 leaf3_48 198 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_48_ok
  refine insert (resolve good3_49 plan3_49 leaf3_49 199 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_49_ok
  refine insert (resolve good4_0 plan4_0 leaf4_0 200 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_0_ok
  refine insert (resolve good4_1 plan4_1 leaf4_1 201 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_1_ok
  refine insert (resolve good4_2 plan4_2 leaf4_2 202 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
