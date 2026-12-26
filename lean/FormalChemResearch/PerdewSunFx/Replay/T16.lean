module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L064
public import FormalChemResearch.PerdewSunFx.Replay.L065
public import FormalChemResearch.PerdewSunFx.Replay.L066
public import FormalChemResearch.PerdewSunFx.Replay.L067

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids16 : List ℕ := [207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 241]

theorem done16 : Complete ids16 := by
  refine insert (resolve good4_7 plan4_7 leaf4_7 207 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_7_ok
  refine insert (resolve good4_8 plan4_8 leaf4_8 208 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_8_ok
  refine insert (resolve good4_9 plan4_9 leaf4_9 209 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_9_ok
  refine insert (resolve good4_10 plan4_10 leaf4_10 210 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_10_ok
  refine insert (resolve good4_11 plan4_11 leaf4_11 211 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_11_ok
  refine insert (resolve good4_12 plan4_12 leaf4_12 212 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_12_ok
  refine insert (resolve good4_13 plan4_13 leaf4_13 213 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_13_ok
  refine insert (resolve good4_14 plan4_14 leaf4_14 214 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_14_ok
  refine insert (resolve good4_15 plan4_15 leaf4_15 215 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_15_ok
  refine insert (resolve good4_16 plan4_16 leaf4_16 216 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_16_ok
  refine insert (resolve good4_17 plan4_17 leaf4_17 217 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_17_ok
  refine insert (resolve good4_18 plan4_18 leaf4_18 218 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_18_ok
  refine insert (resolve good4_19 plan4_19 leaf4_19 219 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_19_ok
  refine insert (resolve good4_20 plan4_20 leaf4_20 220 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_20_ok
  refine insert (resolve good4_21 plan4_21 leaf4_21 221 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_21_ok
  refine insert (resolve good4_22 plan4_22 leaf4_22 222 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_22_ok
  refine insert (resolve good4_23 plan4_23 leaf4_23 223 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_23_ok
  refine insert (resolve good4_24 plan4_24 leaf4_24 224 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_24_ok
  refine insert (resolve good4_41 plan4_41 leaf4_41 241 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word4_41_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
