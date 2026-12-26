module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W004
public import FormalChemResearch.PerdewSunFx.Blocks.W005
public import FormalChemResearch.PerdewSunFx.Blocks.W006
public import FormalChemResearch.PerdewSunFx.Blocks.W007

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group01 : List (ℕ × List ℕ) := [
  (44,word0_44),
  (45,word0_45),
  (46,word0_46),
  (47,word0_47),
  (48,word0_48),
  (49,word0_49),
  (50,word1_0),
  (51,word1_1),
  (52,word1_2),
  (53,word1_3),
  (54,word1_4),
  (55,word1_5),
  (56,word1_6),
  (57,word1_7),
  (58,word1_8),
  (59,word1_9),
  (60,word1_10),
  (61,word1_11),
  (62,word1_12),
  (63,word1_13),
  (64,word1_14),
  (65,word1_15),
  (66,word1_16),
  (67,word1_17),
  (68,word1_18),
  (69,word1_19),
  (70,word1_20),
  (71,word1_21),
  (72,word1_22),
  (73,word1_23),
  (74,word1_24),
  (91,word1_41)]

theorem batch01 : Batch group01 := by
  refine push_row 44 word0_44 ?_ ?_
  · exact word0_44_ok
  refine push_row 45 word0_45 ?_ ?_
  · exact word0_45_ok
  refine push_row 46 word0_46 ?_ ?_
  · exact word0_46_ok
  refine push_row 47 word0_47 ?_ ?_
  · exact word0_47_ok
  refine push_row 48 word0_48 ?_ ?_
  · exact word0_48_ok
  refine push_row 49 word0_49 ?_ ?_
  · exact word0_49_ok
  refine push_row 50 word1_0 ?_ ?_
  · exact word1_0_ok
  refine push_row 51 word1_1 ?_ ?_
  · exact word1_1_ok
  refine push_row 52 word1_2 ?_ ?_
  · exact word1_2_ok
  refine push_row 53 word1_3 ?_ ?_
  · exact word1_3_ok
  refine push_row 54 word1_4 ?_ ?_
  · exact word1_4_ok
  refine push_row 55 word1_5 ?_ ?_
  · exact word1_5_ok
  refine push_row 56 word1_6 ?_ ?_
  · exact word1_6_ok
  refine push_row 57 word1_7 ?_ ?_
  · exact word1_7_ok
  refine push_row 58 word1_8 ?_ ?_
  · exact word1_8_ok
  refine push_row 59 word1_9 ?_ ?_
  · exact word1_9_ok
  refine push_row 60 word1_10 ?_ ?_
  · exact word1_10_ok
  refine push_row 61 word1_11 ?_ ?_
  · exact word1_11_ok
  refine push_row 62 word1_12 ?_ ?_
  · exact word1_12_ok
  refine push_row 63 word1_13 ?_ ?_
  · exact word1_13_ok
  refine push_row 64 word1_14 ?_ ?_
  · exact word1_14_ok
  refine push_row 65 word1_15 ?_ ?_
  · exact word1_15_ok
  refine push_row 66 word1_16 ?_ ?_
  · exact word1_16_ok
  refine push_row 67 word1_17 ?_ ?_
  · exact word1_17_ok
  refine push_row 68 word1_18 ?_ ?_
  · exact word1_18_ok
  refine push_row 69 word1_19 ?_ ?_
  · exact word1_19_ok
  refine push_row 70 word1_20 ?_ ?_
  · exact word1_20_ok
  refine push_row 71 word1_21 ?_ ?_
  · exact word1_21_ok
  refine push_row 72 word1_22 ?_ ?_
  · exact word1_22_ok
  refine push_row 73 word1_23 ?_ ?_
  · exact word1_23_ok
  refine push_row 74 word1_24 ?_ ?_
  · exact word1_24_ok
  refine push_row 91 word1_41 ?_ ?_
  · exact word1_41_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
