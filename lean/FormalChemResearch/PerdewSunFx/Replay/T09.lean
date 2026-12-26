module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L036
public import FormalChemResearch.PerdewSunFx.Replay.L037
public import FormalChemResearch.PerdewSunFx.Replay.L038
public import FormalChemResearch.PerdewSunFx.Replay.L039

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids09 : List ℕ := [107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]

theorem done09 : Complete ids09 := by
  refine insert (resolve good2_7 plan2_7 leaf2_7 107 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_7_ok
  refine insert (resolve good2_8 plan2_8 leaf2_8 108 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_8_ok
  refine insert (resolve good2_9 plan2_9 leaf2_9 109 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_9_ok
  refine insert (resolve good2_10 plan2_10 leaf2_10 110 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_10_ok
  refine insert (resolve good2_11 plan2_11 leaf2_11 111 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_11_ok
  refine insert (resolve good2_12 plan2_12 leaf2_12 112 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_12_ok
  refine insert (resolve good2_13 plan2_13 leaf2_13 113 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_13_ok
  refine insert (resolve good2_14 plan2_14 leaf2_14 114 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_14_ok
  refine insert (resolve good2_15 plan2_15 leaf2_15 115 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_15_ok
  refine insert (resolve good2_16 plan2_16 leaf2_16 116 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_16_ok
  refine insert (resolve good2_17 plan2_17 leaf2_17 117 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_17_ok
  refine insert (resolve good2_18 plan2_18 leaf2_18 118 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_18_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
