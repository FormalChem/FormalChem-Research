module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W012
public import FormalChemResearch.PerdewSunFx.Blocks.W013
public import FormalChemResearch.PerdewSunFx.Blocks.W014
public import FormalChemResearch.PerdewSunFx.Blocks.W015

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group03 : List (ℕ × List ℕ) := [
  (124,word2_24),
  (141,word2_41),
  (142,word2_42),
  (143,word2_43),
  (144,word2_44),
  (145,word2_45),
  (146,word2_46),
  (147,word2_47),
  (148,word2_48),
  (149,word2_49),
  (150,word3_0),
  (151,word3_1),
  (152,word3_2),
  (153,word3_3),
  (154,word3_4),
  (155,word3_5),
  (156,word3_6),
  (157,word3_7),
  (158,word3_8),
  (159,word3_9),
  (160,word3_10),
  (161,word3_11),
  (162,word3_12),
  (163,word3_13),
  (164,word3_14),
  (165,word3_15),
  (166,word3_16),
  (167,word3_17),
  (168,word3_18),
  (169,word3_19),
  (170,word3_20),
  (171,word3_21)]

theorem batch03 : Batch group03 := by
  refine push_row 124 word2_24 ?_ ?_
  · exact word2_24_ok
  refine push_row 141 word2_41 ?_ ?_
  · exact word2_41_ok
  refine push_row 142 word2_42 ?_ ?_
  · exact word2_42_ok
  refine push_row 143 word2_43 ?_ ?_
  · exact word2_43_ok
  refine push_row 144 word2_44 ?_ ?_
  · exact word2_44_ok
  refine push_row 145 word2_45 ?_ ?_
  · exact word2_45_ok
  refine push_row 146 word2_46 ?_ ?_
  · exact word2_46_ok
  refine push_row 147 word2_47 ?_ ?_
  · exact word2_47_ok
  refine push_row 148 word2_48 ?_ ?_
  · exact word2_48_ok
  refine push_row 149 word2_49 ?_ ?_
  · exact word2_49_ok
  refine push_row 150 word3_0 ?_ ?_
  · exact word3_0_ok
  refine push_row 151 word3_1 ?_ ?_
  · exact word3_1_ok
  refine push_row 152 word3_2 ?_ ?_
  · exact word3_2_ok
  refine push_row 153 word3_3 ?_ ?_
  · exact word3_3_ok
  refine push_row 154 word3_4 ?_ ?_
  · exact word3_4_ok
  refine push_row 155 word3_5 ?_ ?_
  · exact word3_5_ok
  refine push_row 156 word3_6 ?_ ?_
  · exact word3_6_ok
  refine push_row 157 word3_7 ?_ ?_
  · exact word3_7_ok
  refine push_row 158 word3_8 ?_ ?_
  · exact word3_8_ok
  refine push_row 159 word3_9 ?_ ?_
  · exact word3_9_ok
  refine push_row 160 word3_10 ?_ ?_
  · exact word3_10_ok
  refine push_row 161 word3_11 ?_ ?_
  · exact word3_11_ok
  refine push_row 162 word3_12 ?_ ?_
  · exact word3_12_ok
  refine push_row 163 word3_13 ?_ ?_
  · exact word3_13_ok
  refine push_row 164 word3_14 ?_ ?_
  · exact word3_14_ok
  refine push_row 165 word3_15 ?_ ?_
  · exact word3_15_ok
  refine push_row 166 word3_16 ?_ ?_
  · exact word3_16_ok
  refine push_row 167 word3_17 ?_ ?_
  · exact word3_17_ok
  refine push_row 168 word3_18 ?_ ?_
  · exact word3_18_ok
  refine push_row 169 word3_19 ?_ ?_
  · exact word3_19_ok
  refine push_row 170 word3_20 ?_ ?_
  · exact word3_20_ok
  refine push_row 171 word3_21 ?_ ?_
  · exact word3_21_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
