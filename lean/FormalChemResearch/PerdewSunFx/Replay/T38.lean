module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L152
public import FormalChemResearch.PerdewSunFx.Replay.L153
public import FormalChemResearch.PerdewSunFx.Replay.L154
public import FormalChemResearch.PerdewSunFx.Replay.L155

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids38 : List ℕ := [650, 651, 652, 653, 654, 655, 656, 657, 658]

theorem done38 : Complete ids38 := by
  refine insert (resolve good13_0 plan13_0 leaf13_0 650 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_0_ok
  refine insert (resolve good13_1 plan13_1 leaf13_1 651 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_1_ok
  refine insert (resolve good13_2 plan13_2 leaf13_2 652 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_2_ok
  refine insert (resolve good13_3 plan13_3 leaf13_3 653 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_3_ok
  refine insert (resolve good13_4 plan13_4 leaf13_4 654 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_4_ok
  refine insert (resolve good13_5 plan13_5 leaf13_5 655 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_5_ok
  refine insert (resolve good13_6 plan13_6 leaf13_6 656 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_6_ok
  refine insert (resolve good13_7 plan13_7 leaf13_7 657 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_7_ok
  refine insert (resolve good13_8 plan13_8 leaf13_8 658 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_8_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
