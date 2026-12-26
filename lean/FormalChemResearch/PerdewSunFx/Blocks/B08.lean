module

public import FormalChemResearch.PerdewSunFx.Materialized
public import FormalChemResearch.PerdewSunFx.Blocks.W032
public import FormalChemResearch.PerdewSunFx.Blocks.W033
public import FormalChemResearch.PerdewSunFx.Blocks.W034
public import FormalChemResearch.PerdewSunFx.Blocks.W035

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def group08 : List (ℕ × List ℕ) := [
  (366,word7_16),
  (367,word7_17),
  (368,word7_18),
  (369,word7_19),
  (370,word7_20),
  (371,word7_21),
  (372,word7_22),
  (373,word7_23),
  (374,word7_24),
  (393,word7_43),
  (394,word7_44),
  (395,word7_45),
  (396,word7_46),
  (397,word7_47),
  (398,word7_48),
  (399,word7_49),
  (400,word8_0),
  (401,word8_1),
  (402,word8_2),
  (403,word8_3),
  (404,word8_4),
  (405,word8_5),
  (406,word8_6),
  (407,word8_7),
  (408,word8_8),
  (409,word8_9),
  (410,word8_10),
  (411,word8_11),
  (412,word8_12),
  (413,word8_13),
  (414,word8_14),
  (415,word8_15)]

theorem batch08 : Batch group08 := by
  refine push_row 366 word7_16 ?_ ?_
  · exact word7_16_ok
  refine push_row 367 word7_17 ?_ ?_
  · exact word7_17_ok
  refine push_row 368 word7_18 ?_ ?_
  · exact word7_18_ok
  refine push_row 369 word7_19 ?_ ?_
  · exact word7_19_ok
  refine push_row 370 word7_20 ?_ ?_
  · exact word7_20_ok
  refine push_row 371 word7_21 ?_ ?_
  · exact word7_21_ok
  refine push_row 372 word7_22 ?_ ?_
  · exact word7_22_ok
  refine push_row 373 word7_23 ?_ ?_
  · exact word7_23_ok
  refine push_row 374 word7_24 ?_ ?_
  · exact word7_24_ok
  refine push_row 393 word7_43 ?_ ?_
  · exact word7_43_ok
  refine push_row 394 word7_44 ?_ ?_
  · exact word7_44_ok
  refine push_row 395 word7_45 ?_ ?_
  · exact word7_45_ok
  refine push_row 396 word7_46 ?_ ?_
  · exact word7_46_ok
  refine push_row 397 word7_47 ?_ ?_
  · exact word7_47_ok
  refine push_row 398 word7_48 ?_ ?_
  · exact word7_48_ok
  refine push_row 399 word7_49 ?_ ?_
  · exact word7_49_ok
  refine push_row 400 word8_0 ?_ ?_
  · exact word8_0_ok
  refine push_row 401 word8_1 ?_ ?_
  · exact word8_1_ok
  refine push_row 402 word8_2 ?_ ?_
  · exact word8_2_ok
  refine push_row 403 word8_3 ?_ ?_
  · exact word8_3_ok
  refine push_row 404 word8_4 ?_ ?_
  · exact word8_4_ok
  refine push_row 405 word8_5 ?_ ?_
  · exact word8_5_ok
  refine push_row 406 word8_6 ?_ ?_
  · exact word8_6_ok
  refine push_row 407 word8_7 ?_ ?_
  · exact word8_7_ok
  refine push_row 408 word8_8 ?_ ?_
  · exact word8_8_ok
  refine push_row 409 word8_9 ?_ ?_
  · exact word8_9_ok
  refine push_row 410 word8_10 ?_ ?_
  · exact word8_10_ok
  refine push_row 411 word8_11 ?_ ?_
  · exact word8_11_ok
  refine push_row 412 word8_12 ?_ ?_
  · exact word8_12_ok
  refine push_row 413 word8_13 ?_ ?_
  · exact word8_13_ok
  refine push_row 414 word8_14 ?_ ?_
  · exact word8_14_ok
  refine push_row 415 word8_15 ?_ ?_
  · exact word8_15_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
