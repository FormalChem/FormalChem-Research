module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L164
public import FormalChemResearch.PerdewSunFx.Replay.L165
public import FormalChemResearch.PerdewSunFx.Replay.L166
public import FormalChemResearch.PerdewSunFx.Replay.L167

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids41 : List ℕ := [720, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762]

theorem done41 : Complete ids41 := by
  refine insert (resolve good14_20 plan14_20 leaf14_20 720 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_20_ok
  refine insert (resolve good15_0 plan15_0 leaf15_0 750 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_0_ok
  refine insert (resolve good15_1 plan15_1 leaf15_1 751 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_1_ok
  refine insert (resolve good15_2 plan15_2 leaf15_2 752 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_2_ok
  refine insert (resolve good15_3 plan15_3 leaf15_3 753 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_3_ok
  refine insert (resolve good15_4 plan15_4 leaf15_4 754 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_4_ok
  refine insert (resolve good15_5 plan15_5 leaf15_5 755 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_5_ok
  refine insert (resolve good15_6 plan15_6 leaf15_6 756 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_6_ok
  refine insert (resolve good15_7 plan15_7 leaf15_7 757 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_7_ok
  refine insert (resolve good15_8 plan15_8 leaf15_8 758 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_8_ok
  refine insert (resolve good15_9 plan15_9 leaf15_9 759 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_9_ok
  refine insert (resolve good15_10 plan15_10 leaf15_10 760 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_10_ok
  refine insert (resolve good15_11 plan15_11 leaf15_11 761 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_11_ok
  refine insert (resolve good15_12 plan15_12 leaf15_12 762 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word15_12_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
