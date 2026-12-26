module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L108
public import FormalChemResearch.PerdewSunFx.Replay.L109
public import FormalChemResearch.PerdewSunFx.Replay.L110
public import FormalChemResearch.PerdewSunFx.Replay.L111

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids27 : List ℕ := [399, 400, 401, 402]

theorem done27 : Complete ids27 := by
  refine insert (resolve good7_49 plan7_49 leaf7_49 399 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word7_49_ok
  refine insert (resolve good8_0 plan8_0 leaf8_0 400 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_0_ok
  refine insert (resolve good8_1 plan8_1 leaf8_1 401 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_1_ok
  refine insert (resolve good8_2 plan8_2 leaf8_2 402 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
