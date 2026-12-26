module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L004
public import FormalChemResearch.PerdewSunFx.Replay.L005
public import FormalChemResearch.PerdewSunFx.Replay.L006
public import FormalChemResearch.PerdewSunFx.Replay.L007

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids01 : List ℕ := [4, 5, 6, 7]

theorem done01 : Complete ids01 := by
  refine insert (resolve good0_4 plan0_4 leaf0_4 4 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_4_ok
  refine insert (resolve good0_5 plan0_5 leaf0_5 5 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_5_ok
  refine insert (resolve good0_6 plan0_6 leaf0_6 6 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_6_ok
  refine insert (resolve good0_7 plan0_7 leaf0_7 7 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_7_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
