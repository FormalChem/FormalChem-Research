module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W000
public import FormalChemResearch.PerdewSunFx.Blocks.W001
public import FormalChemResearch.PerdewSunFx.Blocks.W002
public import FormalChemResearch.PerdewSunFx.Blocks.W003

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group00 : List (ℕ × List ℕ) := [
  (0,word0_0),
  (1,word0_1),
  (2,word0_2),
  (3,word0_3),
  (4,word0_4),
  (5,word0_5),
  (6,word0_6),
  (7,word0_7),
  (8,word0_8),
  (9,word0_9),
  (10,word0_10),
  (11,word0_11),
  (12,word0_12),
  (13,word0_13),
  (14,word0_14),
  (15,word0_15),
  (16,word0_16),
  (17,word0_17),
  (18,word0_18),
  (19,word0_19),
  (20,word0_20),
  (21,word0_21),
  (22,word0_22),
  (23,word0_23),
  (24,word0_24),
  (41,word0_41),
  (42,word0_42),
  (43,word0_43)]

theorem batch00 : Batch group00 := by
  refine push_row 0 word0_0 ?_ ?_
  · exact word0_0_ok
  refine push_row 1 word0_1 ?_ ?_
  · exact word0_1_ok
  refine push_row 2 word0_2 ?_ ?_
  · exact word0_2_ok
  refine push_row 3 word0_3 ?_ ?_
  · exact word0_3_ok
  refine push_row 4 word0_4 ?_ ?_
  · exact word0_4_ok
  refine push_row 5 word0_5 ?_ ?_
  · exact word0_5_ok
  refine push_row 6 word0_6 ?_ ?_
  · exact word0_6_ok
  refine push_row 7 word0_7 ?_ ?_
  · exact word0_7_ok
  refine push_row 8 word0_8 ?_ ?_
  · exact word0_8_ok
  refine push_row 9 word0_9 ?_ ?_
  · exact word0_9_ok
  refine push_row 10 word0_10 ?_ ?_
  · exact word0_10_ok
  refine push_row 11 word0_11 ?_ ?_
  · exact word0_11_ok
  refine push_row 12 word0_12 ?_ ?_
  · exact word0_12_ok
  refine push_row 13 word0_13 ?_ ?_
  · exact word0_13_ok
  refine push_row 14 word0_14 ?_ ?_
  · exact word0_14_ok
  refine push_row 15 word0_15 ?_ ?_
  · exact word0_15_ok
  refine push_row 16 word0_16 ?_ ?_
  · exact word0_16_ok
  refine push_row 17 word0_17 ?_ ?_
  · exact word0_17_ok
  refine push_row 18 word0_18 ?_ ?_
  · exact word0_18_ok
  refine push_row 19 word0_19 ?_ ?_
  · exact word0_19_ok
  refine push_row 20 word0_20 ?_ ?_
  · exact word0_20_ok
  refine push_row 21 word0_21 ?_ ?_
  · exact word0_21_ok
  refine push_row 22 word0_22 ?_ ?_
  · exact word0_22_ok
  refine push_row 23 word0_23 ?_ ?_
  · exact word0_23_ok
  refine push_row 24 word0_24 ?_ ?_
  · exact word0_24_ok
  refine push_row 41 word0_41 ?_ ?_
  · exact word0_41_ok
  refine push_row 42 word0_42 ?_ ?_
  · exact word0_42_ok
  refine push_row 43 word0_43 ?_ ?_
  · exact word0_43_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
