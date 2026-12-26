module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L000
public import FormalChemResearch.PerdewSunFx.Replay.L001
public import FormalChemResearch.PerdewSunFx.Replay.L002
public import FormalChemResearch.PerdewSunFx.Replay.L003

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids00 : List ℕ := [0, 1, 2, 3]

theorem done00 : Complete ids00 := by
  refine insert (resolve good0_0 plan0_0 leaf0_0 0 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_0_ok
  refine insert (resolve good0_1 plan0_1 leaf0_1 1 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_1_ok
  refine insert (resolve good0_2 plan0_2 leaf0_2 2 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_2_ok
  refine insert (resolve good0_3 plan0_3 leaf0_3 3 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_3_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
