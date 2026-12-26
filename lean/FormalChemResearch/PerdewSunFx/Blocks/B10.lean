module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W040
public import FormalChemResearch.PerdewSunFx.Blocks.W041
public import FormalChemResearch.PerdewSunFx.Blocks.W042
public import FormalChemResearch.PerdewSunFx.Blocks.W043

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group10 : List (ℕ × List ℕ) := [
  (467,word9_17),
  (468,word9_18),
  (469,word9_19),
  (470,word9_20),
  (471,word9_21),
  (472,word9_22),
  (473,word9_23),
  (474,word9_24),
  (495,word9_45),
  (496,word9_46),
  (497,word9_47),
  (498,word9_48),
  (499,word9_49),
  (500,word10_0),
  (501,word10_1),
  (502,word10_2),
  (503,word10_3),
  (504,word10_4),
  (505,word10_5),
  (506,word10_6),
  (507,word10_7),
  (508,word10_8),
  (509,word10_9),
  (510,word10_10),
  (511,word10_11),
  (512,word10_12),
  (513,word10_13),
  (514,word10_14),
  (515,word10_15),
  (516,word10_16),
  (517,word10_17),
  (518,word10_18)]

theorem batch10 : Batch group10 := by
  refine push_row 467 word9_17 ?_ ?_
  · exact word9_17_ok
  refine push_row 468 word9_18 ?_ ?_
  · exact word9_18_ok
  refine push_row 469 word9_19 ?_ ?_
  · exact word9_19_ok
  refine push_row 470 word9_20 ?_ ?_
  · exact word9_20_ok
  refine push_row 471 word9_21 ?_ ?_
  · exact word9_21_ok
  refine push_row 472 word9_22 ?_ ?_
  · exact word9_22_ok
  refine push_row 473 word9_23 ?_ ?_
  · exact word9_23_ok
  refine push_row 474 word9_24 ?_ ?_
  · exact word9_24_ok
  refine push_row 495 word9_45 ?_ ?_
  · exact word9_45_ok
  refine push_row 496 word9_46 ?_ ?_
  · exact word9_46_ok
  refine push_row 497 word9_47 ?_ ?_
  · exact word9_47_ok
  refine push_row 498 word9_48 ?_ ?_
  · exact word9_48_ok
  refine push_row 499 word9_49 ?_ ?_
  · exact word9_49_ok
  refine push_row 500 word10_0 ?_ ?_
  · exact word10_0_ok
  refine push_row 501 word10_1 ?_ ?_
  · exact word10_1_ok
  refine push_row 502 word10_2 ?_ ?_
  · exact word10_2_ok
  refine push_row 503 word10_3 ?_ ?_
  · exact word10_3_ok
  refine push_row 504 word10_4 ?_ ?_
  · exact word10_4_ok
  refine push_row 505 word10_5 ?_ ?_
  · exact word10_5_ok
  refine push_row 506 word10_6 ?_ ?_
  · exact word10_6_ok
  refine push_row 507 word10_7 ?_ ?_
  · exact word10_7_ok
  refine push_row 508 word10_8 ?_ ?_
  · exact word10_8_ok
  refine push_row 509 word10_9 ?_ ?_
  · exact word10_9_ok
  refine push_row 510 word10_10 ?_ ?_
  · exact word10_10_ok
  refine push_row 511 word10_11 ?_ ?_
  · exact word10_11_ok
  refine push_row 512 word10_12 ?_ ?_
  · exact word10_12_ok
  refine push_row 513 word10_13 ?_ ?_
  · exact word10_13_ok
  refine push_row 514 word10_14 ?_ ?_
  · exact word10_14_ok
  refine push_row 515 word10_15 ?_ ?_
  · exact word10_15_ok
  refine push_row 516 word10_16 ?_ ?_
  · exact word10_16_ok
  refine push_row 517 word10_17 ?_ ?_
  · exact word10_17_ok
  refine push_row 518 word10_18 ?_ ?_
  · exact word10_18_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
