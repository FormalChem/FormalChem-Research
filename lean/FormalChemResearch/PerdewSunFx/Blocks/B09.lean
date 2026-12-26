module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W036
public import FormalChemResearch.PerdewSunFx.Blocks.W037
public import FormalChemResearch.PerdewSunFx.Blocks.W038
public import FormalChemResearch.PerdewSunFx.Blocks.W039

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group09 : List (ℕ × List ℕ) := [
  (416,word8_16),
  (417,word8_17),
  (418,word8_18),
  (419,word8_19),
  (420,word8_20),
  (421,word8_21),
  (422,word8_22),
  (423,word8_23),
  (424,word8_24),
  (444,word8_44),
  (445,word8_45),
  (446,word8_46),
  (447,word8_47),
  (448,word8_48),
  (449,word8_49),
  (450,word9_0),
  (451,word9_1),
  (452,word9_2),
  (453,word9_3),
  (454,word9_4),
  (455,word9_5),
  (456,word9_6),
  (457,word9_7),
  (458,word9_8),
  (459,word9_9),
  (460,word9_10),
  (461,word9_11),
  (462,word9_12),
  (463,word9_13),
  (464,word9_14),
  (465,word9_15),
  (466,word9_16)]

theorem batch09 : Batch group09 := by
  refine push_row 416 word8_16 ?_ ?_
  · exact word8_16_ok
  refine push_row 417 word8_17 ?_ ?_
  · exact word8_17_ok
  refine push_row 418 word8_18 ?_ ?_
  · exact word8_18_ok
  refine push_row 419 word8_19 ?_ ?_
  · exact word8_19_ok
  refine push_row 420 word8_20 ?_ ?_
  · exact word8_20_ok
  refine push_row 421 word8_21 ?_ ?_
  · exact word8_21_ok
  refine push_row 422 word8_22 ?_ ?_
  · exact word8_22_ok
  refine push_row 423 word8_23 ?_ ?_
  · exact word8_23_ok
  refine push_row 424 word8_24 ?_ ?_
  · exact word8_24_ok
  refine push_row 444 word8_44 ?_ ?_
  · exact word8_44_ok
  refine push_row 445 word8_45 ?_ ?_
  · exact word8_45_ok
  refine push_row 446 word8_46 ?_ ?_
  · exact word8_46_ok
  refine push_row 447 word8_47 ?_ ?_
  · exact word8_47_ok
  refine push_row 448 word8_48 ?_ ?_
  · exact word8_48_ok
  refine push_row 449 word8_49 ?_ ?_
  · exact word8_49_ok
  refine push_row 450 word9_0 ?_ ?_
  · exact word9_0_ok
  refine push_row 451 word9_1 ?_ ?_
  · exact word9_1_ok
  refine push_row 452 word9_2 ?_ ?_
  · exact word9_2_ok
  refine push_row 453 word9_3 ?_ ?_
  · exact word9_3_ok
  refine push_row 454 word9_4 ?_ ?_
  · exact word9_4_ok
  refine push_row 455 word9_5 ?_ ?_
  · exact word9_5_ok
  refine push_row 456 word9_6 ?_ ?_
  · exact word9_6_ok
  refine push_row 457 word9_7 ?_ ?_
  · exact word9_7_ok
  refine push_row 458 word9_8 ?_ ?_
  · exact word9_8_ok
  refine push_row 459 word9_9 ?_ ?_
  · exact word9_9_ok
  refine push_row 460 word9_10 ?_ ?_
  · exact word9_10_ok
  refine push_row 461 word9_11 ?_ ?_
  · exact word9_11_ok
  refine push_row 462 word9_12 ?_ ?_
  · exact word9_12_ok
  refine push_row 463 word9_13 ?_ ?_
  · exact word9_13_ok
  refine push_row 464 word9_14 ?_ ?_
  · exact word9_14_ok
  refine push_row 465 word9_15 ?_ ?_
  · exact word9_15_ok
  refine push_row 466 word9_16 ?_ ?_
  · exact word9_16_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
