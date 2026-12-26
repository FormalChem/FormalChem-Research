module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L032
public import FormalChemResearch.PerdewSunFx.Replay.L033
public import FormalChemResearch.PerdewSunFx.Replay.L034
public import FormalChemResearch.PerdewSunFx.Replay.L035

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids08 : List ℕ := [103, 104, 105, 106]

theorem done08 : Complete ids08 := by
  refine insert (resolve good2_3 plan2_3 leaf2_3 103 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_3_ok
  refine insert (resolve good2_4 plan2_4 leaf2_4 104 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_4_ok
  refine insert (resolve good2_5 plan2_5 leaf2_5 105 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_5_ok
  refine insert (resolve good2_6 plan2_6 leaf2_6 106 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_6_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
