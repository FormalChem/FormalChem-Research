module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W008
public import FormalChemResearch.PerdewSunFx.Blocks.W009
public import FormalChemResearch.PerdewSunFx.Blocks.W010
public import FormalChemResearch.PerdewSunFx.Blocks.W011

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group02 : List (ℕ × List ℕ) := [
  (92,word1_42),
  (93,word1_43),
  (94,word1_44),
  (95,word1_45),
  (96,word1_46),
  (97,word1_47),
  (98,word1_48),
  (99,word1_49),
  (100,word2_0),
  (101,word2_1),
  (102,word2_2),
  (103,word2_3),
  (104,word2_4),
  (105,word2_5),
  (106,word2_6),
  (107,word2_7),
  (108,word2_8),
  (109,word2_9),
  (110,word2_10),
  (111,word2_11),
  (112,word2_12),
  (113,word2_13),
  (114,word2_14),
  (115,word2_15),
  (116,word2_16),
  (117,word2_17),
  (118,word2_18),
  (119,word2_19),
  (120,word2_20),
  (121,word2_21),
  (122,word2_22),
  (123,word2_23)]

theorem batch02 : Batch group02 := by
  refine push_row 92 word1_42 ?_ ?_
  · exact word1_42_ok
  refine push_row 93 word1_43 ?_ ?_
  · exact word1_43_ok
  refine push_row 94 word1_44 ?_ ?_
  · exact word1_44_ok
  refine push_row 95 word1_45 ?_ ?_
  · exact word1_45_ok
  refine push_row 96 word1_46 ?_ ?_
  · exact word1_46_ok
  refine push_row 97 word1_47 ?_ ?_
  · exact word1_47_ok
  refine push_row 98 word1_48 ?_ ?_
  · exact word1_48_ok
  refine push_row 99 word1_49 ?_ ?_
  · exact word1_49_ok
  refine push_row 100 word2_0 ?_ ?_
  · exact word2_0_ok
  refine push_row 101 word2_1 ?_ ?_
  · exact word2_1_ok
  refine push_row 102 word2_2 ?_ ?_
  · exact word2_2_ok
  refine push_row 103 word2_3 ?_ ?_
  · exact word2_3_ok
  refine push_row 104 word2_4 ?_ ?_
  · exact word2_4_ok
  refine push_row 105 word2_5 ?_ ?_
  · exact word2_5_ok
  refine push_row 106 word2_6 ?_ ?_
  · exact word2_6_ok
  refine push_row 107 word2_7 ?_ ?_
  · exact word2_7_ok
  refine push_row 108 word2_8 ?_ ?_
  · exact word2_8_ok
  refine push_row 109 word2_9 ?_ ?_
  · exact word2_9_ok
  refine push_row 110 word2_10 ?_ ?_
  · exact word2_10_ok
  refine push_row 111 word2_11 ?_ ?_
  · exact word2_11_ok
  refine push_row 112 word2_12 ?_ ?_
  · exact word2_12_ok
  refine push_row 113 word2_13 ?_ ?_
  · exact word2_13_ok
  refine push_row 114 word2_14 ?_ ?_
  · exact word2_14_ok
  refine push_row 115 word2_15 ?_ ?_
  · exact word2_15_ok
  refine push_row 116 word2_16 ?_ ?_
  · exact word2_16_ok
  refine push_row 117 word2_17 ?_ ?_
  · exact word2_17_ok
  refine push_row 118 word2_18 ?_ ?_
  · exact word2_18_ok
  refine push_row 119 word2_19 ?_ ?_
  · exact word2_19_ok
  refine push_row 120 word2_20 ?_ ?_
  · exact word2_20_ok
  refine push_row 121 word2_21 ?_ ?_
  · exact word2_21_ok
  refine push_row 122 word2_22 ?_ ?_
  · exact word2_22_ok
  refine push_row 123 word2_23 ?_ ?_
  · exact word2_23_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
