module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W056
public import FormalChemResearch.PerdewSunFx.Blocks.W057
public import FormalChemResearch.PerdewSunFx.Blocks.W058
public import FormalChemResearch.PerdewSunFx.Blocks.W059

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group14 : List (ℕ × List ℕ) := [
  (710,word14_10),
  (711,word14_11),
  (712,word14_12),
  (713,word14_13),
  (714,word14_14),
  (715,word14_15),
  (716,word14_16),
  (717,word14_17),
  (718,word14_18),
  (719,word14_19),
  (720,word14_20),
  (750,word15_0),
  (751,word15_1),
  (752,word15_2),
  (753,word15_3),
  (754,word15_4),
  (755,word15_5),
  (756,word15_6),
  (757,word15_7),
  (758,word15_8),
  (759,word15_9),
  (760,word15_10),
  (761,word15_11),
  (762,word15_12),
  (763,word15_13),
  (764,word15_14),
  (765,word15_15),
  (766,word15_16),
  (767,word15_17),
  (800,word16_0),
  (801,word16_1),
  (802,word16_2)]

theorem batch14 : Batch group14 := by
  refine push_row 710 word14_10 ?_ ?_
  · exact word14_10_ok
  refine push_row 711 word14_11 ?_ ?_
  · exact word14_11_ok
  refine push_row 712 word14_12 ?_ ?_
  · exact word14_12_ok
  refine push_row 713 word14_13 ?_ ?_
  · exact word14_13_ok
  refine push_row 714 word14_14 ?_ ?_
  · exact word14_14_ok
  refine push_row 715 word14_15 ?_ ?_
  · exact word14_15_ok
  refine push_row 716 word14_16 ?_ ?_
  · exact word14_16_ok
  refine push_row 717 word14_17 ?_ ?_
  · exact word14_17_ok
  refine push_row 718 word14_18 ?_ ?_
  · exact word14_18_ok
  refine push_row 719 word14_19 ?_ ?_
  · exact word14_19_ok
  refine push_row 720 word14_20 ?_ ?_
  · exact word14_20_ok
  refine push_row 750 word15_0 ?_ ?_
  · exact word15_0_ok
  refine push_row 751 word15_1 ?_ ?_
  · exact word15_1_ok
  refine push_row 752 word15_2 ?_ ?_
  · exact word15_2_ok
  refine push_row 753 word15_3 ?_ ?_
  · exact word15_3_ok
  refine push_row 754 word15_4 ?_ ?_
  · exact word15_4_ok
  refine push_row 755 word15_5 ?_ ?_
  · exact word15_5_ok
  refine push_row 756 word15_6 ?_ ?_
  · exact word15_6_ok
  refine push_row 757 word15_7 ?_ ?_
  · exact word15_7_ok
  refine push_row 758 word15_8 ?_ ?_
  · exact word15_8_ok
  refine push_row 759 word15_9 ?_ ?_
  · exact word15_9_ok
  refine push_row 760 word15_10 ?_ ?_
  · exact word15_10_ok
  refine push_row 761 word15_11 ?_ ?_
  · exact word15_11_ok
  refine push_row 762 word15_12 ?_ ?_
  · exact word15_12_ok
  refine push_row 763 word15_13 ?_ ?_
  · exact word15_13_ok
  refine push_row 764 word15_14 ?_ ?_
  · exact word15_14_ok
  refine push_row 765 word15_15 ?_ ?_
  · exact word15_15_ok
  refine push_row 766 word15_16 ?_ ?_
  · exact word15_16_ok
  refine push_row 767 word15_17 ?_ ?_
  · exact word15_17_ok
  refine push_row 800 word16_0 ?_ ?_
  · exact word16_0_ok
  refine push_row 801 word16_1 ?_ ?_
  · exact word16_1_ok
  refine push_row 802 word16_2 ?_ ?_
  · exact word16_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
