module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W028
public import FormalChemResearch.PerdewSunFx.Blocks.W029
public import FormalChemResearch.PerdewSunFx.Blocks.W030
public import FormalChemResearch.PerdewSunFx.Blocks.W031

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group07 : List (ℕ × List ℕ) := [
  (317,word6_17),
  (318,word6_18),
  (319,word6_19),
  (320,word6_20),
  (321,word6_21),
  (322,word6_22),
  (323,word6_23),
  (324,word6_24),
  (342,word6_42),
  (343,word6_43),
  (344,word6_44),
  (345,word6_45),
  (346,word6_46),
  (347,word6_47),
  (348,word6_48),
  (349,word6_49),
  (350,word7_0),
  (351,word7_1),
  (352,word7_2),
  (353,word7_3),
  (354,word7_4),
  (355,word7_5),
  (356,word7_6),
  (357,word7_7),
  (358,word7_8),
  (359,word7_9),
  (360,word7_10),
  (361,word7_11),
  (362,word7_12),
  (363,word7_13),
  (364,word7_14),
  (365,word7_15)]

theorem batch07 : Batch group07 := by
  refine push_row 317 word6_17 ?_ ?_
  · exact word6_17_ok
  refine push_row 318 word6_18 ?_ ?_
  · exact word6_18_ok
  refine push_row 319 word6_19 ?_ ?_
  · exact word6_19_ok
  refine push_row 320 word6_20 ?_ ?_
  · exact word6_20_ok
  refine push_row 321 word6_21 ?_ ?_
  · exact word6_21_ok
  refine push_row 322 word6_22 ?_ ?_
  · exact word6_22_ok
  refine push_row 323 word6_23 ?_ ?_
  · exact word6_23_ok
  refine push_row 324 word6_24 ?_ ?_
  · exact word6_24_ok
  refine push_row 342 word6_42 ?_ ?_
  · exact word6_42_ok
  refine push_row 343 word6_43 ?_ ?_
  · exact word6_43_ok
  refine push_row 344 word6_44 ?_ ?_
  · exact word6_44_ok
  refine push_row 345 word6_45 ?_ ?_
  · exact word6_45_ok
  refine push_row 346 word6_46 ?_ ?_
  · exact word6_46_ok
  refine push_row 347 word6_47 ?_ ?_
  · exact word6_47_ok
  refine push_row 348 word6_48 ?_ ?_
  · exact word6_48_ok
  refine push_row 349 word6_49 ?_ ?_
  · exact word6_49_ok
  refine push_row 350 word7_0 ?_ ?_
  · exact word7_0_ok
  refine push_row 351 word7_1 ?_ ?_
  · exact word7_1_ok
  refine push_row 352 word7_2 ?_ ?_
  · exact word7_2_ok
  refine push_row 353 word7_3 ?_ ?_
  · exact word7_3_ok
  refine push_row 354 word7_4 ?_ ?_
  · exact word7_4_ok
  refine push_row 355 word7_5 ?_ ?_
  · exact word7_5_ok
  refine push_row 356 word7_6 ?_ ?_
  · exact word7_6_ok
  refine push_row 357 word7_7 ?_ ?_
  · exact word7_7_ok
  refine push_row 358 word7_8 ?_ ?_
  · exact word7_8_ok
  refine push_row 359 word7_9 ?_ ?_
  · exact word7_9_ok
  refine push_row 360 word7_10 ?_ ?_
  · exact word7_10_ok
  refine push_row 361 word7_11 ?_ ?_
  · exact word7_11_ok
  refine push_row 362 word7_12 ?_ ?_
  · exact word7_12_ok
  refine push_row 363 word7_13 ?_ ?_
  · exact word7_13_ok
  refine push_row 364 word7_14 ?_ ?_
  · exact word7_14_ok
  refine push_row 365 word7_15 ?_ ?_
  · exact word7_15_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
