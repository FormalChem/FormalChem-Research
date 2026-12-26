module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W044
public import FormalChemResearch.PerdewSunFx.Blocks.W045
public import FormalChemResearch.PerdewSunFx.Blocks.W046
public import FormalChemResearch.PerdewSunFx.Blocks.W047

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group11 : List (ℕ × List ℕ) := [
  (519,word10_19),
  (520,word10_20),
  (521,word10_21),
  (522,word10_22),
  (523,word10_23),
  (524,word10_24),
  (546,word10_46),
  (547,word10_47),
  (548,word10_48),
  (549,word10_49),
  (550,word11_0),
  (551,word11_1),
  (552,word11_2),
  (553,word11_3),
  (554,word11_4),
  (555,word11_5),
  (556,word11_6),
  (557,word11_7),
  (558,word11_8),
  (559,word11_9),
  (560,word11_10),
  (561,word11_11),
  (562,word11_12),
  (563,word11_13),
  (564,word11_14),
  (565,word11_15),
  (566,word11_16),
  (567,word11_17),
  (568,word11_18),
  (569,word11_19),
  (570,word11_20),
  (571,word11_21)]

theorem batch11 : Batch group11 := by
  refine push_row 519 word10_19 ?_ ?_
  · exact word10_19_ok
  refine push_row 520 word10_20 ?_ ?_
  · exact word10_20_ok
  refine push_row 521 word10_21 ?_ ?_
  · exact word10_21_ok
  refine push_row 522 word10_22 ?_ ?_
  · exact word10_22_ok
  refine push_row 523 word10_23 ?_ ?_
  · exact word10_23_ok
  refine push_row 524 word10_24 ?_ ?_
  · exact word10_24_ok
  refine push_row 546 word10_46 ?_ ?_
  · exact word10_46_ok
  refine push_row 547 word10_47 ?_ ?_
  · exact word10_47_ok
  refine push_row 548 word10_48 ?_ ?_
  · exact word10_48_ok
  refine push_row 549 word10_49 ?_ ?_
  · exact word10_49_ok
  refine push_row 550 word11_0 ?_ ?_
  · exact word11_0_ok
  refine push_row 551 word11_1 ?_ ?_
  · exact word11_1_ok
  refine push_row 552 word11_2 ?_ ?_
  · exact word11_2_ok
  refine push_row 553 word11_3 ?_ ?_
  · exact word11_3_ok
  refine push_row 554 word11_4 ?_ ?_
  · exact word11_4_ok
  refine push_row 555 word11_5 ?_ ?_
  · exact word11_5_ok
  refine push_row 556 word11_6 ?_ ?_
  · exact word11_6_ok
  refine push_row 557 word11_7 ?_ ?_
  · exact word11_7_ok
  refine push_row 558 word11_8 ?_ ?_
  · exact word11_8_ok
  refine push_row 559 word11_9 ?_ ?_
  · exact word11_9_ok
  refine push_row 560 word11_10 ?_ ?_
  · exact word11_10_ok
  refine push_row 561 word11_11 ?_ ?_
  · exact word11_11_ok
  refine push_row 562 word11_12 ?_ ?_
  · exact word11_12_ok
  refine push_row 563 word11_13 ?_ ?_
  · exact word11_13_ok
  refine push_row 564 word11_14 ?_ ?_
  · exact word11_14_ok
  refine push_row 565 word11_15 ?_ ?_
  · exact word11_15_ok
  refine push_row 566 word11_16 ?_ ?_
  · exact word11_16_ok
  refine push_row 567 word11_17 ?_ ?_
  · exact word11_17_ok
  refine push_row 568 word11_18 ?_ ?_
  · exact word11_18_ok
  refine push_row 569 word11_19 ?_ ?_
  · exact word11_19_ok
  refine push_row 570 word11_20 ?_ ?_
  · exact word11_20_ok
  refine push_row 571 word11_21 ?_ ?_
  · exact word11_21_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
