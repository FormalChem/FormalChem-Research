module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W064
public import FormalChemResearch.PerdewSunFx.Blocks.W065
public import FormalChemResearch.PerdewSunFx.Blocks.W066

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group16 : List (ℕ × List ℕ) := [
  (906,word18_6),
  (907,word18_7),
  (908,word18_8),
  (909,word18_9),
  (950,word19_0),
  (951,word19_1),
  (952,word19_2),
  (953,word19_3),
  (954,word19_4),
  (955,word19_5),
  (956,word19_6),
  (957,word19_7),
  (1000,word20_0),
  (1001,word20_1),
  (1002,word20_2),
  (1003,word20_3),
  (1004,word20_4),
  (1050,word21_0),
  (1051,word21_1),
  (1052,word21_2),
  (1100,word22_0),
  (1150,word23_0)]

theorem batch16 : Batch group16 := by
  refine push_row 906 word18_6 ?_ ?_
  · exact word18_6_ok
  refine push_row 907 word18_7 ?_ ?_
  · exact word18_7_ok
  refine push_row 908 word18_8 ?_ ?_
  · exact word18_8_ok
  refine push_row 909 word18_9 ?_ ?_
  · exact word18_9_ok
  refine push_row 950 word19_0 ?_ ?_
  · exact word19_0_ok
  refine push_row 951 word19_1 ?_ ?_
  · exact word19_1_ok
  refine push_row 952 word19_2 ?_ ?_
  · exact word19_2_ok
  refine push_row 953 word19_3 ?_ ?_
  · exact word19_3_ok
  refine push_row 954 word19_4 ?_ ?_
  · exact word19_4_ok
  refine push_row 955 word19_5 ?_ ?_
  · exact word19_5_ok
  refine push_row 956 word19_6 ?_ ?_
  · exact word19_6_ok
  refine push_row 957 word19_7 ?_ ?_
  · exact word19_7_ok
  refine push_row 1000 word20_0 ?_ ?_
  · exact word20_0_ok
  refine push_row 1001 word20_1 ?_ ?_
  · exact word20_1_ok
  refine push_row 1002 word20_2 ?_ ?_
  · exact word20_2_ok
  refine push_row 1003 word20_3 ?_ ?_
  · exact word20_3_ok
  refine push_row 1004 word20_4 ?_ ?_
  · exact word20_4_ok
  refine push_row 1050 word21_0 ?_ ?_
  · exact word21_0_ok
  refine push_row 1051 word21_1 ?_ ?_
  · exact word21_1_ok
  refine push_row 1052 word21_2 ?_ ?_
  · exact word21_2_ok
  refine push_row 1100 word22_0 ?_ ?_
  · exact word22_0_ok
  refine push_row 1150 word23_0 ?_ ?_
  · exact word23_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
