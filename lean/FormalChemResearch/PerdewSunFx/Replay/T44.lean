module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L176
public import FormalChemResearch.PerdewSunFx.Replay.L177
public import FormalChemResearch.PerdewSunFx.Replay.L178
public import FormalChemResearch.PerdewSunFx.Replay.L179

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids44 : List ℕ := [815, 850, 851, 852, 853, 854, 855, 858, 859, 860, 861, 862]

theorem done44 : Complete ids44 := by
  refine insert (resolve good16_15 plan16_15 leaf16_15 815 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_15_ok
  refine insert (resolve good17_0 plan17_0 leaf17_0 850 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_0_ok
  refine insert (resolve good17_1 plan17_1 leaf17_1 851 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_1_ok
  refine insert (resolve good17_2 plan17_2 leaf17_2 852 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_2_ok
  refine insert (resolve good17_3 plan17_3 leaf17_3 853 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_3_ok
  refine insert (resolve good17_4 plan17_4 leaf17_4 854 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_4_ok
  refine insert (resolve good17_5 plan17_5 leaf17_5 855 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_5_ok
  refine insert (resolve good17_8 plan17_8 leaf17_8 858 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_8_ok
  refine insert (resolve good17_9 plan17_9 leaf17_9 859 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_9_ok
  refine insert (resolve good17_10 plan17_10 leaf17_10 860 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_10_ok
  refine insert (resolve good17_11 plan17_11 leaf17_11 861 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_11_ok
  refine insert (resolve good17_12 plan17_12 leaf17_12 862 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_12_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
