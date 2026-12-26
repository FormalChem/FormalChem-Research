module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L092
public import FormalChemResearch.PerdewSunFx.Replay.L093
public import FormalChemResearch.PerdewSunFx.Replay.L094
public import FormalChemResearch.PerdewSunFx.Replay.L095

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids23 : List ℕ := [312, 313, 314, 315, 316, 318, 319, 320, 321, 322, 323, 324, 342, 343, 344]

theorem done23 : Complete ids23 := by
  refine insert (resolve good6_12 plan6_12 leaf6_12 312 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_12_ok
  refine insert (resolve good6_13 plan6_13 leaf6_13 313 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_13_ok
  refine insert (resolve good6_14 plan6_14 leaf6_14 314 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_14_ok
  refine insert (resolve good6_15 plan6_15 leaf6_15 315 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_15_ok
  refine insert (resolve good6_16 plan6_16 leaf6_16 316 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_16_ok
  refine insert (resolve good6_18 plan6_18 leaf6_18 318 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_18_ok
  refine insert (resolve good6_19 plan6_19 leaf6_19 319 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_19_ok
  refine insert (resolve good6_20 plan6_20 leaf6_20 320 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_20_ok
  refine insert (resolve good6_21 plan6_21 leaf6_21 321 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_21_ok
  refine insert (resolve good6_22 plan6_22 leaf6_22 322 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_22_ok
  refine insert (resolve good6_23 plan6_23 leaf6_23 323 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_23_ok
  refine insert (resolve good6_24 plan6_24 leaf6_24 324 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_24_ok
  refine insert (resolve good6_42 plan6_42 leaf6_42 342 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_42_ok
  refine insert (resolve good6_43 plan6_43 leaf6_43 343 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_43_ok
  refine insert (resolve good6_44 plan6_44 leaf6_44 344 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_44_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
