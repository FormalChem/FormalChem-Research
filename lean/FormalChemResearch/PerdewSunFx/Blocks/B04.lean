module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W016
public import FormalChemResearch.PerdewSunFx.Blocks.W017
public import FormalChemResearch.PerdewSunFx.Blocks.W018
public import FormalChemResearch.PerdewSunFx.Blocks.W019

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group04 : List (ℕ × List ℕ) := [
  (172,word3_22),
  (173,word3_23),
  (174,word3_24),
  (191,word3_41),
  (192,word3_42),
  (193,word3_43),
  (194,word3_44),
  (195,word3_45),
  (196,word3_46),
  (197,word3_47),
  (198,word3_48),
  (199,word3_49),
  (200,word4_0),
  (201,word4_1),
  (202,word4_2),
  (203,word4_3),
  (204,word4_4),
  (205,word4_5),
  (206,word4_6),
  (207,word4_7),
  (208,word4_8),
  (209,word4_9),
  (210,word4_10),
  (211,word4_11),
  (212,word4_12),
  (213,word4_13),
  (214,word4_14),
  (215,word4_15),
  (216,word4_16),
  (217,word4_17),
  (218,word4_18),
  (219,word4_19)]

theorem batch04 : Batch group04 := by
  refine push_row 172 word3_22 ?_ ?_
  · exact word3_22_ok
  refine push_row 173 word3_23 ?_ ?_
  · exact word3_23_ok
  refine push_row 174 word3_24 ?_ ?_
  · exact word3_24_ok
  refine push_row 191 word3_41 ?_ ?_
  · exact word3_41_ok
  refine push_row 192 word3_42 ?_ ?_
  · exact word3_42_ok
  refine push_row 193 word3_43 ?_ ?_
  · exact word3_43_ok
  refine push_row 194 word3_44 ?_ ?_
  · exact word3_44_ok
  refine push_row 195 word3_45 ?_ ?_
  · exact word3_45_ok
  refine push_row 196 word3_46 ?_ ?_
  · exact word3_46_ok
  refine push_row 197 word3_47 ?_ ?_
  · exact word3_47_ok
  refine push_row 198 word3_48 ?_ ?_
  · exact word3_48_ok
  refine push_row 199 word3_49 ?_ ?_
  · exact word3_49_ok
  refine push_row 200 word4_0 ?_ ?_
  · exact word4_0_ok
  refine push_row 201 word4_1 ?_ ?_
  · exact word4_1_ok
  refine push_row 202 word4_2 ?_ ?_
  · exact word4_2_ok
  refine push_row 203 word4_3 ?_ ?_
  · exact word4_3_ok
  refine push_row 204 word4_4 ?_ ?_
  · exact word4_4_ok
  refine push_row 205 word4_5 ?_ ?_
  · exact word4_5_ok
  refine push_row 206 word4_6 ?_ ?_
  · exact word4_6_ok
  refine push_row 207 word4_7 ?_ ?_
  · exact word4_7_ok
  refine push_row 208 word4_8 ?_ ?_
  · exact word4_8_ok
  refine push_row 209 word4_9 ?_ ?_
  · exact word4_9_ok
  refine push_row 210 word4_10 ?_ ?_
  · exact word4_10_ok
  refine push_row 211 word4_11 ?_ ?_
  · exact word4_11_ok
  refine push_row 212 word4_12 ?_ ?_
  · exact word4_12_ok
  refine push_row 213 word4_13 ?_ ?_
  · exact word4_13_ok
  refine push_row 214 word4_14 ?_ ?_
  · exact word4_14_ok
  refine push_row 215 word4_15 ?_ ?_
  · exact word4_15_ok
  refine push_row 216 word4_16 ?_ ?_
  · exact word4_16_ok
  refine push_row 217 word4_17 ?_ ?_
  · exact word4_17_ok
  refine push_row 218 word4_18 ?_ ?_
  · exact word4_18_ok
  refine push_row 219 word4_19 ?_ ?_
  · exact word4_19_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
