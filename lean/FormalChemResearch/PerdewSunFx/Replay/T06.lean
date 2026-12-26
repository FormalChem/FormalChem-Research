module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L024
public import FormalChemResearch.PerdewSunFx.Replay.L025
public import FormalChemResearch.PerdewSunFx.Replay.L026
public import FormalChemResearch.PerdewSunFx.Replay.L027

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids06 : List ℕ := [59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 91, 92, 93, 94, 95]

theorem done06 : Complete ids06 := by
  refine insert (resolve good1_9 plan1_9 leaf1_9 59 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_9_ok
  refine insert (resolve good1_10 plan1_10 leaf1_10 60 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_10_ok
  refine insert (resolve good1_11 plan1_11 leaf1_11 61 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_11_ok
  refine insert (resolve good1_12 plan1_12 leaf1_12 62 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_12_ok
  refine insert (resolve good1_13 plan1_13 leaf1_13 63 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_13_ok
  refine insert (resolve good1_14 plan1_14 leaf1_14 64 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_14_ok
  refine insert (resolve good1_15 plan1_15 leaf1_15 65 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_15_ok
  refine insert (resolve good1_16 plan1_16 leaf1_16 66 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_16_ok
  refine insert (resolve good1_17 plan1_17 leaf1_17 67 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_17_ok
  refine insert (resolve good1_18 plan1_18 leaf1_18 68 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_18_ok
  refine insert (resolve good1_19 plan1_19 leaf1_19 69 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_19_ok
  refine insert (resolve good1_20 plan1_20 leaf1_20 70 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_20_ok
  refine insert (resolve good1_21 plan1_21 leaf1_21 71 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_21_ok
  refine insert (resolve good1_22 plan1_22 leaf1_22 72 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_22_ok
  refine insert (resolve good1_23 plan1_23 leaf1_23 73 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_23_ok
  refine insert (resolve good1_41 plan1_41 leaf1_41 91 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_41_ok
  refine insert (resolve good1_42 plan1_42 leaf1_42 92 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_42_ok
  refine insert (resolve good1_43 plan1_43 leaf1_43 93 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_43_ok
  refine insert (resolve good1_44 plan1_44 leaf1_44 94 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_44_ok
  refine insert (resolve good1_45 plan1_45 leaf1_45 95 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_45_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
