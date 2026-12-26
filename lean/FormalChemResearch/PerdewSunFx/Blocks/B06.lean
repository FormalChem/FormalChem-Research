module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W024
public import FormalChemResearch.PerdewSunFx.Blocks.W025
public import FormalChemResearch.PerdewSunFx.Blocks.W026
public import FormalChemResearch.PerdewSunFx.Blocks.W027

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group06 : List (ℕ × List ℕ) := [
  (268,word5_18),
  (269,word5_19),
  (270,word5_20),
  (271,word5_21),
  (272,word5_22),
  (273,word5_23),
  (274,word5_24),
  (292,word5_42),
  (293,word5_43),
  (294,word5_44),
  (295,word5_45),
  (296,word5_46),
  (297,word5_47),
  (298,word5_48),
  (299,word5_49),
  (300,word6_0),
  (301,word6_1),
  (302,word6_2),
  (303,word6_3),
  (304,word6_4),
  (305,word6_5),
  (306,word6_6),
  (307,word6_7),
  (308,word6_8),
  (309,word6_9),
  (310,word6_10),
  (311,word6_11),
  (312,word6_12),
  (313,word6_13),
  (314,word6_14),
  (315,word6_15),
  (316,word6_16)]

theorem batch06 : Batch group06 := by
  refine push_row 268 word5_18 ?_ ?_
  · exact word5_18_ok
  refine push_row 269 word5_19 ?_ ?_
  · exact word5_19_ok
  refine push_row 270 word5_20 ?_ ?_
  · exact word5_20_ok
  refine push_row 271 word5_21 ?_ ?_
  · exact word5_21_ok
  refine push_row 272 word5_22 ?_ ?_
  · exact word5_22_ok
  refine push_row 273 word5_23 ?_ ?_
  · exact word5_23_ok
  refine push_row 274 word5_24 ?_ ?_
  · exact word5_24_ok
  refine push_row 292 word5_42 ?_ ?_
  · exact word5_42_ok
  refine push_row 293 word5_43 ?_ ?_
  · exact word5_43_ok
  refine push_row 294 word5_44 ?_ ?_
  · exact word5_44_ok
  refine push_row 295 word5_45 ?_ ?_
  · exact word5_45_ok
  refine push_row 296 word5_46 ?_ ?_
  · exact word5_46_ok
  refine push_row 297 word5_47 ?_ ?_
  · exact word5_47_ok
  refine push_row 298 word5_48 ?_ ?_
  · exact word5_48_ok
  refine push_row 299 word5_49 ?_ ?_
  · exact word5_49_ok
  refine push_row 300 word6_0 ?_ ?_
  · exact word6_0_ok
  refine push_row 301 word6_1 ?_ ?_
  · exact word6_1_ok
  refine push_row 302 word6_2 ?_ ?_
  · exact word6_2_ok
  refine push_row 303 word6_3 ?_ ?_
  · exact word6_3_ok
  refine push_row 304 word6_4 ?_ ?_
  · exact word6_4_ok
  refine push_row 305 word6_5 ?_ ?_
  · exact word6_5_ok
  refine push_row 306 word6_6 ?_ ?_
  · exact word6_6_ok
  refine push_row 307 word6_7 ?_ ?_
  · exact word6_7_ok
  refine push_row 308 word6_8 ?_ ?_
  · exact word6_8_ok
  refine push_row 309 word6_9 ?_ ?_
  · exact word6_9_ok
  refine push_row 310 word6_10 ?_ ?_
  · exact word6_10_ok
  refine push_row 311 word6_11 ?_ ?_
  · exact word6_11_ok
  refine push_row 312 word6_12 ?_ ?_
  · exact word6_12_ok
  refine push_row 313 word6_13 ?_ ?_
  · exact word6_13_ok
  refine push_row 314 word6_14 ?_ ?_
  · exact word6_14_ok
  refine push_row 315 word6_15 ?_ ?_
  · exact word6_15_ok
  refine push_row 316 word6_16 ?_ ?_
  · exact word6_16_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
