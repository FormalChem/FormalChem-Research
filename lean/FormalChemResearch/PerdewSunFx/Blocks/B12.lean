module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W048
public import FormalChemResearch.PerdewSunFx.Blocks.W049
public import FormalChemResearch.PerdewSunFx.Blocks.W050
public import FormalChemResearch.PerdewSunFx.Blocks.W051

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group12 : List (ℕ × List ℕ) := [
  (572,word11_22),
  (573,word11_23),
  (574,word11_24),
  (597,word11_47),
  (598,word11_48),
  (599,word11_49),
  (600,word12_0),
  (601,word12_1),
  (602,word12_2),
  (603,word12_3),
  (604,word12_4),
  (605,word12_5),
  (606,word12_6),
  (607,word12_7),
  (608,word12_8),
  (609,word12_9),
  (610,word12_10),
  (611,word12_11),
  (612,word12_12),
  (613,word12_13),
  (614,word12_14),
  (615,word12_15),
  (616,word12_16),
  (617,word12_17),
  (618,word12_18),
  (619,word12_19),
  (620,word12_20),
  (621,word12_21),
  (622,word12_22),
  (623,word12_23),
  (624,word12_24),
  (650,word13_0)]

theorem batch12 : Batch group12 := by
  refine push_row 572 word11_22 ?_ ?_
  · exact word11_22_ok
  refine push_row 573 word11_23 ?_ ?_
  · exact word11_23_ok
  refine push_row 574 word11_24 ?_ ?_
  · exact word11_24_ok
  refine push_row 597 word11_47 ?_ ?_
  · exact word11_47_ok
  refine push_row 598 word11_48 ?_ ?_
  · exact word11_48_ok
  refine push_row 599 word11_49 ?_ ?_
  · exact word11_49_ok
  refine push_row 600 word12_0 ?_ ?_
  · exact word12_0_ok
  refine push_row 601 word12_1 ?_ ?_
  · exact word12_1_ok
  refine push_row 602 word12_2 ?_ ?_
  · exact word12_2_ok
  refine push_row 603 word12_3 ?_ ?_
  · exact word12_3_ok
  refine push_row 604 word12_4 ?_ ?_
  · exact word12_4_ok
  refine push_row 605 word12_5 ?_ ?_
  · exact word12_5_ok
  refine push_row 606 word12_6 ?_ ?_
  · exact word12_6_ok
  refine push_row 607 word12_7 ?_ ?_
  · exact word12_7_ok
  refine push_row 608 word12_8 ?_ ?_
  · exact word12_8_ok
  refine push_row 609 word12_9 ?_ ?_
  · exact word12_9_ok
  refine push_row 610 word12_10 ?_ ?_
  · exact word12_10_ok
  refine push_row 611 word12_11 ?_ ?_
  · exact word12_11_ok
  refine push_row 612 word12_12 ?_ ?_
  · exact word12_12_ok
  refine push_row 613 word12_13 ?_ ?_
  · exact word12_13_ok
  refine push_row 614 word12_14 ?_ ?_
  · exact word12_14_ok
  refine push_row 615 word12_15 ?_ ?_
  · exact word12_15_ok
  refine push_row 616 word12_16 ?_ ?_
  · exact word12_16_ok
  refine push_row 617 word12_17 ?_ ?_
  · exact word12_17_ok
  refine push_row 618 word12_18 ?_ ?_
  · exact word12_18_ok
  refine push_row 619 word12_19 ?_ ?_
  · exact word12_19_ok
  refine push_row 620 word12_20 ?_ ?_
  · exact word12_20_ok
  refine push_row 621 word12_21 ?_ ?_
  · exact word12_21_ok
  refine push_row 622 word12_22 ?_ ?_
  · exact word12_22_ok
  refine push_row 623 word12_23 ?_ ?_
  · exact word12_23_ok
  refine push_row 624 word12_24 ?_ ?_
  · exact word12_24_ok
  refine push_row 650 word13_0 ?_ ?_
  · exact word13_0_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
