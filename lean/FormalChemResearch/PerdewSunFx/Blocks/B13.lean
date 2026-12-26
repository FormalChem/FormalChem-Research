module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W052
public import FormalChemResearch.PerdewSunFx.Blocks.W053
public import FormalChemResearch.PerdewSunFx.Blocks.W054
public import FormalChemResearch.PerdewSunFx.Blocks.W055

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group13 : List (ℕ × List ℕ) := [
  (651,word13_1),
  (652,word13_2),
  (653,word13_3),
  (654,word13_4),
  (655,word13_5),
  (656,word13_6),
  (657,word13_7),
  (658,word13_8),
  (659,word13_9),
  (660,word13_10),
  (661,word13_11),
  (662,word13_12),
  (663,word13_13),
  (664,word13_14),
  (665,word13_15),
  (666,word13_16),
  (667,word13_17),
  (668,word13_18),
  (669,word13_19),
  (670,word13_20),
  (671,word13_21),
  (672,word13_22),
  (700,word14_0),
  (701,word14_1),
  (702,word14_2),
  (703,word14_3),
  (704,word14_4),
  (705,word14_5),
  (706,word14_6),
  (707,word14_7),
  (708,word14_8),
  (709,word14_9)]

theorem batch13 : Batch group13 := by
  refine push_row 651 word13_1 ?_ ?_
  · exact word13_1_ok
  refine push_row 652 word13_2 ?_ ?_
  · exact word13_2_ok
  refine push_row 653 word13_3 ?_ ?_
  · exact word13_3_ok
  refine push_row 654 word13_4 ?_ ?_
  · exact word13_4_ok
  refine push_row 655 word13_5 ?_ ?_
  · exact word13_5_ok
  refine push_row 656 word13_6 ?_ ?_
  · exact word13_6_ok
  refine push_row 657 word13_7 ?_ ?_
  · exact word13_7_ok
  refine push_row 658 word13_8 ?_ ?_
  · exact word13_8_ok
  refine push_row 659 word13_9 ?_ ?_
  · exact word13_9_ok
  refine push_row 660 word13_10 ?_ ?_
  · exact word13_10_ok
  refine push_row 661 word13_11 ?_ ?_
  · exact word13_11_ok
  refine push_row 662 word13_12 ?_ ?_
  · exact word13_12_ok
  refine push_row 663 word13_13 ?_ ?_
  · exact word13_13_ok
  refine push_row 664 word13_14 ?_ ?_
  · exact word13_14_ok
  refine push_row 665 word13_15 ?_ ?_
  · exact word13_15_ok
  refine push_row 666 word13_16 ?_ ?_
  · exact word13_16_ok
  refine push_row 667 word13_17 ?_ ?_
  · exact word13_17_ok
  refine push_row 668 word13_18 ?_ ?_
  · exact word13_18_ok
  refine push_row 669 word13_19 ?_ ?_
  · exact word13_19_ok
  refine push_row 670 word13_20 ?_ ?_
  · exact word13_20_ok
  refine push_row 671 word13_21 ?_ ?_
  · exact word13_21_ok
  refine push_row 672 word13_22 ?_ ?_
  · exact word13_22_ok
  refine push_row 700 word14_0 ?_ ?_
  · exact word14_0_ok
  refine push_row 701 word14_1 ?_ ?_
  · exact word14_1_ok
  refine push_row 702 word14_2 ?_ ?_
  · exact word14_2_ok
  refine push_row 703 word14_3 ?_ ?_
  · exact word14_3_ok
  refine push_row 704 word14_4 ?_ ?_
  · exact word14_4_ok
  refine push_row 705 word14_5 ?_ ?_
  · exact word14_5_ok
  refine push_row 706 word14_6 ?_ ?_
  · exact word14_6_ok
  refine push_row 707 word14_7 ?_ ?_
  · exact word14_7_ok
  refine push_row 708 word14_8 ?_ ?_
  · exact word14_8_ok
  refine push_row 709 word14_9 ?_ ?_
  · exact word14_9_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
