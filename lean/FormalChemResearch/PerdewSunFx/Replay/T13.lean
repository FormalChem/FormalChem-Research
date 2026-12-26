module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L052
public import FormalChemResearch.PerdewSunFx.Replay.L053
public import FormalChemResearch.PerdewSunFx.Replay.L054
public import FormalChemResearch.PerdewSunFx.Replay.L055

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids13 : List ℕ := [164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 191, 192, 193, 194, 195, 196, 197]

theorem done13 : Complete ids13 := by
  refine insert (resolve good3_14 plan3_14 leaf3_14 164 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_14_ok
  refine insert (resolve good3_15 plan3_15 leaf3_15 165 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_15_ok
  refine insert (resolve good3_16 plan3_16 leaf3_16 166 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_16_ok
  refine insert (resolve good3_17 plan3_17 leaf3_17 167 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_17_ok
  refine insert (resolve good3_18 plan3_18 leaf3_18 168 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_18_ok
  refine insert (resolve good3_19 plan3_19 leaf3_19 169 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_19_ok
  refine insert (resolve good3_20 plan3_20 leaf3_20 170 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_20_ok
  refine insert (resolve good3_21 plan3_21 leaf3_21 171 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_21_ok
  refine insert (resolve good3_22 plan3_22 leaf3_22 172 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_22_ok
  refine insert (resolve good3_23 plan3_23 leaf3_23 173 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_23_ok
  refine insert (resolve good3_24 plan3_24 leaf3_24 174 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_24_ok
  refine insert (resolve good3_41 plan3_41 leaf3_41 191 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_41_ok
  refine insert (resolve good3_42 plan3_42 leaf3_42 192 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_42_ok
  refine insert (resolve good3_43 plan3_43 leaf3_43 193 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_43_ok
  refine insert (resolve good3_44 plan3_44 leaf3_44 194 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_44_ok
  refine insert (resolve good3_45 plan3_45 leaf3_45 195 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_45_ok
  refine insert (resolve good3_46 plan3_46 leaf3_46 196 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_46_ok
  refine insert (resolve good3_47 plan3_47 leaf3_47 197 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word3_47_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
