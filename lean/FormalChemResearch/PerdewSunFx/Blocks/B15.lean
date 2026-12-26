module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W060
public import FormalChemResearch.PerdewSunFx.Blocks.W061
public import FormalChemResearch.PerdewSunFx.Blocks.W062
public import FormalChemResearch.PerdewSunFx.Blocks.W063

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group15 : List (ℕ × List ℕ) := [
  (803,word16_3),
  (804,word16_4),
  (805,word16_5),
  (806,word16_6),
  (807,word16_7),
  (808,word16_8),
  (809,word16_9),
  (810,word16_10),
  (811,word16_11),
  (812,word16_12),
  (813,word16_13),
  (814,word16_14),
  (815,word16_15),
  (850,word17_0),
  (851,word17_1),
  (852,word17_2),
  (853,word17_3),
  (854,word17_4),
  (855,word17_5),
  (856,word17_6),
  (857,word17_7),
  (858,word17_8),
  (859,word17_9),
  (860,word17_10),
  (861,word17_11),
  (862,word17_12),
  (900,word18_0),
  (901,word18_1),
  (902,word18_2),
  (903,word18_3),
  (904,word18_4),
  (905,word18_5)]

theorem batch15 : Batch group15 := by
  refine push_row 803 word16_3 ?_ ?_
  · exact word16_3_ok
  refine push_row 804 word16_4 ?_ ?_
  · exact word16_4_ok
  refine push_row 805 word16_5 ?_ ?_
  · exact word16_5_ok
  refine push_row 806 word16_6 ?_ ?_
  · exact word16_6_ok
  refine push_row 807 word16_7 ?_ ?_
  · exact word16_7_ok
  refine push_row 808 word16_8 ?_ ?_
  · exact word16_8_ok
  refine push_row 809 word16_9 ?_ ?_
  · exact word16_9_ok
  refine push_row 810 word16_10 ?_ ?_
  · exact word16_10_ok
  refine push_row 811 word16_11 ?_ ?_
  · exact word16_11_ok
  refine push_row 812 word16_12 ?_ ?_
  · exact word16_12_ok
  refine push_row 813 word16_13 ?_ ?_
  · exact word16_13_ok
  refine push_row 814 word16_14 ?_ ?_
  · exact word16_14_ok
  refine push_row 815 word16_15 ?_ ?_
  · exact word16_15_ok
  refine push_row 850 word17_0 ?_ ?_
  · exact word17_0_ok
  refine push_row 851 word17_1 ?_ ?_
  · exact word17_1_ok
  refine push_row 852 word17_2 ?_ ?_
  · exact word17_2_ok
  refine push_row 853 word17_3 ?_ ?_
  · exact word17_3_ok
  refine push_row 854 word17_4 ?_ ?_
  · exact word17_4_ok
  refine push_row 855 word17_5 ?_ ?_
  · exact word17_5_ok
  refine push_row 856 word17_6 ?_ ?_
  · exact word17_6_ok
  refine push_row 857 word17_7 ?_ ?_
  · exact word17_7_ok
  refine push_row 858 word17_8 ?_ ?_
  · exact word17_8_ok
  refine push_row 859 word17_9 ?_ ?_
  · exact word17_9_ok
  refine push_row 860 word17_10 ?_ ?_
  · exact word17_10_ok
  refine push_row 861 word17_11 ?_ ?_
  · exact word17_11_ok
  refine push_row 862 word17_12 ?_ ?_
  · exact word17_12_ok
  refine push_row 900 word18_0 ?_ ?_
  · exact word18_0_ok
  refine push_row 901 word18_1 ?_ ?_
  · exact word18_1_ok
  refine push_row 902 word18_2 ?_ ?_
  · exact word18_2_ok
  refine push_row 903 word18_3 ?_ ?_
  · exact word18_3_ok
  refine push_row 904 word18_4 ?_ ?_
  · exact word18_4_ok
  refine push_row 905 word18_5 ?_ ?_
  · exact word18_5_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
