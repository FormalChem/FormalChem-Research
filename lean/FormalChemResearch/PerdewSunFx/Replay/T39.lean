module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L156
public import FormalChemResearch.PerdewSunFx.Replay.L157
public import FormalChemResearch.PerdewSunFx.Replay.L158
public import FormalChemResearch.PerdewSunFx.Replay.L159

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids39 : List ℕ := [659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 700]

theorem done39 : Complete ids39 := by
  refine insert (resolve good13_9 plan13_9 leaf13_9 659 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_9_ok
  refine insert (resolve good13_10 plan13_10 leaf13_10 660 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_10_ok
  refine insert (resolve good13_11 plan13_11 leaf13_11 661 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_11_ok
  refine insert (resolve good13_12 plan13_12 leaf13_12 662 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_12_ok
  refine insert (resolve good13_13 plan13_13 leaf13_13 663 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_13_ok
  refine insert (resolve good13_14 plan13_14 leaf13_14 664 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_14_ok
  refine insert (resolve good13_15 plan13_15 leaf13_15 665 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_15_ok
  refine insert (resolve good13_16 plan13_16 leaf13_16 666 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_16_ok
  refine insert (resolve good13_17 plan13_17 leaf13_17 667 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_17_ok
  refine insert (resolve good13_18 plan13_18 leaf13_18 668 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_18_ok
  refine insert (resolve good13_19 plan13_19 leaf13_19 669 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_19_ok
  refine insert (resolve good13_20 plan13_20 leaf13_20 670 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_20_ok
  refine insert (resolve good13_21 plan13_21 leaf13_21 671 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_21_ok
  refine insert (resolve good13_22 plan13_22 leaf13_22 672 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word13_22_ok
  refine insert (resolve good14_0 plan14_0 leaf14_0 700 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word14_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
