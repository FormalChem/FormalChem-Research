module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W020
public import FormalChemResearch.PerdewSunFx.Blocks.W021
public import FormalChemResearch.PerdewSunFx.Blocks.W022
public import FormalChemResearch.PerdewSunFx.Blocks.W023

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group05 : List (ℕ × List ℕ) := [
  (220,word4_20),
  (221,word4_21),
  (222,word4_22),
  (223,word4_23),
  (224,word4_24),
  (241,word4_41),
  (242,word4_42),
  (243,word4_43),
  (244,word4_44),
  (245,word4_45),
  (246,word4_46),
  (247,word4_47),
  (248,word4_48),
  (249,word4_49),
  (250,word5_0),
  (251,word5_1),
  (252,word5_2),
  (253,word5_3),
  (254,word5_4),
  (255,word5_5),
  (256,word5_6),
  (257,word5_7),
  (258,word5_8),
  (259,word5_9),
  (260,word5_10),
  (261,word5_11),
  (262,word5_12),
  (263,word5_13),
  (264,word5_14),
  (265,word5_15),
  (266,word5_16),
  (267,word5_17)]

theorem batch05 : Batch group05 := by
  refine push_row 220 word4_20 ?_ ?_
  · exact word4_20_ok
  refine push_row 221 word4_21 ?_ ?_
  · exact word4_21_ok
  refine push_row 222 word4_22 ?_ ?_
  · exact word4_22_ok
  refine push_row 223 word4_23 ?_ ?_
  · exact word4_23_ok
  refine push_row 224 word4_24 ?_ ?_
  · exact word4_24_ok
  refine push_row 241 word4_41 ?_ ?_
  · exact word4_41_ok
  refine push_row 242 word4_42 ?_ ?_
  · exact word4_42_ok
  refine push_row 243 word4_43 ?_ ?_
  · exact word4_43_ok
  refine push_row 244 word4_44 ?_ ?_
  · exact word4_44_ok
  refine push_row 245 word4_45 ?_ ?_
  · exact word4_45_ok
  refine push_row 246 word4_46 ?_ ?_
  · exact word4_46_ok
  refine push_row 247 word4_47 ?_ ?_
  · exact word4_47_ok
  refine push_row 248 word4_48 ?_ ?_
  · exact word4_48_ok
  refine push_row 249 word4_49 ?_ ?_
  · exact word4_49_ok
  refine push_row 250 word5_0 ?_ ?_
  · exact word5_0_ok
  refine push_row 251 word5_1 ?_ ?_
  · exact word5_1_ok
  refine push_row 252 word5_2 ?_ ?_
  · exact word5_2_ok
  refine push_row 253 word5_3 ?_ ?_
  · exact word5_3_ok
  refine push_row 254 word5_4 ?_ ?_
  · exact word5_4_ok
  refine push_row 255 word5_5 ?_ ?_
  · exact word5_5_ok
  refine push_row 256 word5_6 ?_ ?_
  · exact word5_6_ok
  refine push_row 257 word5_7 ?_ ?_
  · exact word5_7_ok
  refine push_row 258 word5_8 ?_ ?_
  · exact word5_8_ok
  refine push_row 259 word5_9 ?_ ?_
  · exact word5_9_ok
  refine push_row 260 word5_10 ?_ ?_
  · exact word5_10_ok
  refine push_row 261 word5_11 ?_ ?_
  · exact word5_11_ok
  refine push_row 262 word5_12 ?_ ?_
  · exact word5_12_ok
  refine push_row 263 word5_13 ?_ ?_
  · exact word5_13_ok
  refine push_row 264 word5_14 ?_ ?_
  · exact word5_14_ok
  refine push_row 265 word5_15 ?_ ?_
  · exact word5_15_ok
  refine push_row 266 word5_16 ?_ ?_
  · exact word5_16_ok
  refine push_row 267 word5_17 ?_ ?_
  · exact word5_17_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
