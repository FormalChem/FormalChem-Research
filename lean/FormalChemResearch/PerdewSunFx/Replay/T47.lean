module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L188
public import FormalChemResearch.PerdewSunFx.Replay.L189
public import FormalChemResearch.PerdewSunFx.Replay.L190
public import FormalChemResearch.PerdewSunFx.Replay.L191

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids47 : List ℕ := [1050, 1051, 1100, 1150]

theorem done47 : Complete ids47 := by
  refine insert (resolve good21_0 plan21_0 leaf21_0 1050 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word21_0_ok
  refine insert (resolve good21_1 plan21_1 leaf21_1 1051 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word21_1_ok
  refine insert (resolve good22_0 plan22_0 leaf22_0 1100 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word22_0_ok
  refine insert (resolve good23_0 plan23_0 leaf23_0 1150 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word23_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
