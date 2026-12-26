module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L040
public import FormalChemResearch.PerdewSunFx.Replay.L041
public import FormalChemResearch.PerdewSunFx.Replay.L042
public import FormalChemResearch.PerdewSunFx.Replay.L043

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids10 : List ℕ := [119, 120, 121, 122, 123, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150]

theorem done10 : Complete ids10 := by
  refine insert (resolve good2_19 plan2_19 leaf2_19 119 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_19_ok
  refine insert (resolve good2_20 plan2_20 leaf2_20 120 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_20_ok
  refine insert (resolve good2_21 plan2_21 leaf2_21 121 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_21_ok
  refine insert (resolve good2_22 plan2_22 leaf2_22 122 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_22_ok
  refine insert (resolve good2_23 plan2_23 leaf2_23 123 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_23_ok
  refine insert (resolve good2_41 plan2_41 leaf2_41 141 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_41_ok
  refine insert (resolve good2_42 plan2_42 leaf2_42 142 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_42_ok
  refine insert (resolve good2_43 plan2_43 leaf2_43 143 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_43_ok
  refine insert (resolve good2_44 plan2_44 leaf2_44 144 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_44_ok
  refine insert (resolve good2_45 plan2_45 leaf2_45 145 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_45_ok
  refine insert (resolve good2_46 plan2_46 leaf2_46 146 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_46_ok
  refine insert (resolve good2_47 plan2_47 leaf2_47 147 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_47_ok
  refine insert (resolve good2_48 plan2_48 leaf2_48 148 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_48_ok
  refine insert (resolve good2_49 plan2_49 leaf2_49 149 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_49_ok
  refine insert (resolve good3_0 plan3_0 leaf3_0 150 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
