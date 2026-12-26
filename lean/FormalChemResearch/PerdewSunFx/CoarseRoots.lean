module

public import FormalChemResearch.PerdewSunFx.CoarseKey
public import FormalChemResearch.PerdewSunFx.Blocks.C00
public import FormalChemResearch.PerdewSunFx.Blocks.C01
public import FormalChemResearch.PerdewSunFx.Blocks.C02
public import FormalChemResearch.PerdewSunFx.Blocks.C03
public import FormalChemResearch.PerdewSunFx.Blocks.C04
public import FormalChemResearch.PerdewSunFx.Blocks.C05
public import FormalChemResearch.PerdewSunFx.Blocks.C06
public import FormalChemResearch.PerdewSunFx.Blocks.C07
public import FormalChemResearch.PerdewSunFx.Blocks.C08
public import FormalChemResearch.PerdewSunFx.Blocks.C09
public import FormalChemResearch.PerdewSunFx.Blocks.C10
public import FormalChemResearch.PerdewSunFx.Blocks.C11
public import FormalChemResearch.PerdewSunFx.Blocks.C12
public import FormalChemResearch.PerdewSunFx.Blocks.C13
public import FormalChemResearch.PerdewSunFx.Blocks.C14
public import FormalChemResearch.PerdewSunFx.Blocks.C15
public import FormalChemResearch.PerdewSunFx.Blocks.C16
public import FormalChemResearch.PerdewSunFx.Blocks.C17
public import FormalChemResearch.PerdewSunFx.Blocks.C18
public import FormalChemResearch.PerdewSunFx.Blocks.C19

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def coarseNumbers : List ℕ := [24, 74, 124, 317, 424, 473, 474, 523, 524, 571, 572, 711, 809, 856, 857, 905, 906, 957, 1002, 1052]

theorem coarse_exact : coarseNumbers = coarseIds := by decide +kernel

theorem coarse_all : coarseCovered coarseIds := by
  rw [← coarse_exact]
  refine insert_coarse (mark_coarse coarse00 24 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word0_24_ok
  refine insert_coarse (mark_coarse coarse01 74 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_24_ok
  refine insert_coarse (mark_coarse coarse02 124 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word2_24_ok
  refine insert_coarse (mark_coarse coarse03 317 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_17_ok
  refine insert_coarse (mark_coarse coarse04 424 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word8_24_ok
  refine insert_coarse (mark_coarse coarse05 473 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_23_ok
  refine insert_coarse (mark_coarse coarse06 474 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word9_24_ok
  refine insert_coarse (mark_coarse coarse07 523 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_23_ok
  refine insert_coarse (mark_coarse coarse08 524 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word10_24_ok
  refine insert_coarse (mark_coarse coarse09 571 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_21_ok
  refine insert_coarse (mark_coarse coarse10 572 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_22_ok
  refine insert_coarse (mark_coarse coarse11 711 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_11_ok
  refine insert_coarse (mark_coarse coarse12 809 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word16_9_ok
  refine insert_coarse (mark_coarse coarse13 856 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_6_ok
  refine insert_coarse (mark_coarse coarse14 857 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word17_7_ok
  refine insert_coarse (mark_coarse coarse15 905 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_5_ok
  refine insert_coarse (mark_coarse coarse16 906 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word18_6_ok
  refine insert_coarse (mark_coarse coarse17 957 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word19_7_ok
  refine insert_coarse (mark_coarse coarse18 1002 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word20_2_ok
  refine insert_coarse (mark_coarse coarse19 1052 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word21_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
