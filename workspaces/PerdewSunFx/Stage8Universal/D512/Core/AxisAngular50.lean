import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a50 : Data := yReal 50
def b50 : Data := yImag 50
theorem yr50_0 : block (angChecks 50 a50 b50) 0 34 = true := angBlock_to_block 50 a50 b50 0 34 (by decide +kernel)
theorem yr50_1 : block (angChecks 50 a50 b50) 34 34 = true := angBlock_to_block 50 a50 b50 34 34 (by decide +kernel)
theorem yr50_2 : block (angChecks 50 a50 b50) 68 34 = true := angBlock_to_block 50 a50 b50 68 34 (by decide +kernel)
theorem yr50_3 : block (angChecks 50 a50 b50) 102 34 = true := angBlock_to_block 50 a50 b50 102 34 (by decide +kernel)
theorem yr50_4 : block (angChecks 50 a50 b50) 136 34 = true := angBlock_to_block 50 a50 b50 136 34 (by decide +kernel)
theorem yr50_5 : block (angChecks 50 a50 b50) 170 34 = true := angBlock_to_block 50 a50 b50 170 34 (by decide +kernel)
theorem yr50_6 : block (angChecks 50 a50 b50) 204 34 = true := angBlock_to_block 50 a50 b50 204 34 (by decide +kernel)
theorem yr50_7 : block (angChecks 50 a50 b50) 238 34 = true := angBlock_to_block 50 a50 b50 238 34 (by decide +kernel)
theorem yr50_8 : block (angChecks 50 a50 b50) 272 34 = true := angBlock_to_block 50 a50 b50 272 34 (by decide +kernel)
theorem yr50_9 : block (angChecks 50 a50 b50) 306 34 = true := angBlock_to_block 50 a50 b50 306 34 (by decide +kernel)
theorem yr50_10 : block (angChecks 50 a50 b50) 340 34 = true := angBlock_to_block 50 a50 b50 340 34 (by decide +kernel)
theorem yr50_11 : block (angChecks 50 a50 b50) 374 34 = true := angBlock_to_block 50 a50 b50 374 34 (by decide +kernel)
theorem yr50_12 : block (angChecks 50 a50 b50) 408 34 = true := angBlock_to_block 50 a50 b50 408 34 (by decide +kernel)
theorem yr50_13 : block (angChecks 50 a50 b50) 442 34 = true := angBlock_to_block 50 a50 b50 442 34 (by decide +kernel)
theorem yr50_14 : block (angChecks 50 a50 b50) 476 34 = true := angBlock_to_block 50 a50 b50 476 34 (by decide +kernel)
theorem yr50_15 : block (angChecks 50 a50 b50) 510 34 = true := angBlock_to_block 50 a50 b50 510 34 (by decide +kernel)
theorem yr50_16 : block (angChecks 50 a50 b50) 544 34 = true := angBlock_to_block 50 a50 b50 544 34 (by decide +kernel)
theorem yr50_17 : block (angChecks 50 a50 b50) 578 34 = true := angBlock_to_block 50 a50 b50 578 34 (by decide +kernel)
theorem yr50_18 : block (angChecks 50 a50 b50) 612 34 = true := angBlock_to_block 50 a50 b50 612 34 (by decide +kernel)
theorem yr50_19 : block (angChecks 50 a50 b50) 646 34 = true := angBlock_to_block 50 a50 b50 646 34 (by decide +kernel)
theorem yr50_20 : block (angChecks 50 a50 b50) 680 34 = true := angBlock_to_block 50 a50 b50 680 34 (by decide +kernel)
theorem yr50_21 : block (angChecks 50 a50 b50) 714 34 = true := angBlock_to_block 50 a50 b50 714 34 (by decide +kernel)
theorem yr50_22 : block (angChecks 50 a50 b50) 748 34 = true := angBlock_to_block 50 a50 b50 748 34 (by decide +kernel)
theorem yr50_23 : block (angChecks 50 a50 b50) 782 34 = true := angBlock_to_block 50 a50 b50 782 34 (by decide +kernel)
theorem yr50_24 : block (angChecks 50 a50 b50) 816 34 = true := angBlock_to_block 50 a50 b50 816 34 (by decide +kernel)
theorem yr50_25 : block (angChecks 50 a50 b50) 850 34 = true := angBlock_to_block 50 a50 b50 850 34 (by decide +kernel)
theorem yr50_26 : block (angChecks 50 a50 b50) 884 34 = true := angBlock_to_block 50 a50 b50 884 34 (by decide +kernel)
theorem yr50_27 : block (angChecks 50 a50 b50) 918 34 = true := angBlock_to_block 50 a50 b50 918 34 (by decide +kernel)
theorem yr50_28 : block (angChecks 50 a50 b50) 952 34 = true := angBlock_to_block 50 a50 b50 952 34 (by decide +kernel)
theorem yr50_29 : block (angChecks 50 a50 b50) 986 34 = true := angBlock_to_block 50 a50 b50 986 34 (by decide +kernel)
theorem yr50_30 : block (angChecks 50 a50 b50) 1020 6 = true := angBlock_to_block 50 a50 b50 1020 6 (by decide +kernel)
theorem yr50 : angularOK (ycell 50) (read a50) (read b50) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr50_0 yr50_1 rfl rfl) yr50_2 rfl rfl) yr50_3 rfl rfl) yr50_4 rfl rfl) yr50_5 rfl rfl) yr50_6 rfl rfl) yr50_7 rfl rfl) yr50_8 rfl rfl) yr50_9 rfl rfl) yr50_10 rfl rfl) yr50_11 rfl rfl) yr50_12 rfl rfl) yr50_13 rfl rfl) yr50_14 rfl rfl) yr50_15 rfl rfl) yr50_16 rfl rfl) yr50_17 rfl rfl) yr50_18 rfl rfl) yr50_19 rfl rfl) yr50_20 rfl rfl) yr50_21 rfl rfl) yr50_22 rfl rfl) yr50_23 rfl rfl) yr50_24 rfl rfl) yr50_25 rfl rfl) yr50_26 rfl rfl) yr50_27 rfl rfl) yr50_28 rfl rfl) yr50_29 rfl rfl) yr50_30 rfl rfl) (by decide +kernel)

def yv50 : PackedRows := yPacked 50
theorem yt50_0 : block (taylorOK (read b50) yv50) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 0 65 (by decide +kernel)
theorem yt50_1 : block (taylorOK (read b50) yv50) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 65 65 (by decide +kernel)
theorem yt50_2 : block (taylorOK (read b50) yv50) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 130 65 (by decide +kernel)
theorem yt50_3 : block (taylorOK (read b50) yv50) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 195 65 (by decide +kernel)
theorem yt50_4 : block (taylorOK (read b50) yv50) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 260 65 (by decide +kernel)
theorem yt50_5 : block (taylorOK (read b50) yv50) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 325 65 (by decide +kernel)
theorem yt50_6 : block (taylorOK (read b50) yv50) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 390 65 (by decide +kernel)
theorem yt50_7 : block (taylorOK (read b50) yv50) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 455 65 (by decide +kernel)
theorem yt50_8 : block (taylorOK (read b50) yv50) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 520 65 (by decide +kernel)
theorem yt50_9 : block (taylorOK (read b50) yv50) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 585 65 (by decide +kernel)
theorem yt50_10 : block (taylorOK (read b50) yv50) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 650 65 (by decide +kernel)
theorem yt50_11 : block (taylorOK (read b50) yv50) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 715 65 (by decide +kernel)
theorem yt50_12 : block (taylorOK (read b50) yv50) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 780 65 (by decide +kernel)
theorem yt50_13 : block (taylorOK (read b50) yv50) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 845 65 (by decide +kernel)
theorem yt50_14 : block (taylorOK (read b50) yv50) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 910 65 (by decide +kernel)
theorem yt50_15 : block (taylorOK (read b50) yv50) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b50 yv50 975 51 (by decide +kernel)
theorem yt50 : every (taylorOK (read b50) yv50) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt50_0 yt50_1 rfl rfl) yt50_2 rfl rfl) yt50_3 rfl rfl) yt50_4 rfl rfl) yt50_5 rfl rfl) yt50_6 rfl rfl) yt50_7 rfl rfl) yt50_8 rfl rfl) yt50_9 rfl rfl) yt50_10 rfl rfl) yt50_11 rfl rfl) yt50_12 rfl rfl) yt50_13 rfl rfl) yt50_14 rfl rfl) yt50_15 rfl rfl)
theorem yc50_0 : block (columnOK true (flip 50) yv50 ws angular50) 0 1 = true := by decide +kernel
theorem yc50_1 : block (columnOK true (flip 50) yv50 ws angular50) 1 1 = true := by decide +kernel
theorem yc50_2 : block (columnOK true (flip 50) yv50 ws angular50) 2 1 = true := by decide +kernel
theorem yc50_3 : block (columnOK true (flip 50) yv50 ws angular50) 3 1 = true := by decide +kernel
theorem yc50_4 : block (columnOK true (flip 50) yv50 ws angular50) 4 1 = true := by decide +kernel
theorem yc50_5 : block (columnOK true (flip 50) yv50 ws angular50) 5 1 = true := by decide +kernel
theorem yc50_6 : block (columnOK true (flip 50) yv50 ws angular50) 6 1 = true := by decide +kernel
theorem yc50_7 : block (columnOK true (flip 50) yv50 ws angular50) 7 1 = true := by decide +kernel
theorem yc50_8 : block (columnOK true (flip 50) yv50 ws angular50) 8 1 = true := by decide +kernel
theorem yc50_9 : block (columnOK true (flip 50) yv50 ws angular50) 9 1 = true := by decide +kernel
theorem yc50_10 : block (columnOK true (flip 50) yv50 ws angular50) 10 1 = true := by decide +kernel
theorem yc50_11 : block (columnOK true (flip 50) yv50 ws angular50) 11 1 = true := by decide +kernel
theorem yc50_12 : block (columnOK true (flip 50) yv50 ws angular50) 12 1 = true := by decide +kernel
theorem yc50_13 : block (columnOK true (flip 50) yv50 ws angular50) 13 1 = true := by decide +kernel
theorem yc50_14 : block (columnOK true (flip 50) yv50 ws angular50) 14 1 = true := by decide +kernel
theorem yc50_15 : block (columnOK true (flip 50) yv50 ws angular50) 15 1 = true := by decide +kernel
theorem yc50_16 : block (columnOK true (flip 50) yv50 ws angular50) 16 1 = true := by decide +kernel
theorem yc50_17 : block (columnOK true (flip 50) yv50 ws angular50) 17 1 = true := by decide +kernel
theorem yc50_18 : block (columnOK true (flip 50) yv50 ws angular50) 18 1 = true := by decide +kernel
theorem yc50_19 : block (columnOK true (flip 50) yv50 ws angular50) 19 1 = true := by decide +kernel
theorem yc50_20 : block (columnOK true (flip 50) yv50 ws angular50) 20 1 = true := by decide +kernel
theorem yc50_21 : block (columnOK true (flip 50) yv50 ws angular50) 21 1 = true := by decide +kernel
theorem yc50_22 : block (columnOK true (flip 50) yv50 ws angular50) 22 1 = true := by decide +kernel
theorem yc50_23 : block (columnOK true (flip 50) yv50 ws angular50) 23 1 = true := by decide +kernel
theorem yc50_24 : block (columnOK true (flip 50) yv50 ws angular50) 24 1 = true := by decide +kernel
theorem yc50_25 : block (columnOK true (flip 50) yv50 ws angular50) 25 1 = true := by decide +kernel
theorem yc50_26 : block (columnOK true (flip 50) yv50 ws angular50) 26 1 = true := by decide +kernel
theorem yc50_27 : block (columnOK true (flip 50) yv50 ws angular50) 27 1 = true := by decide +kernel
theorem yc50_28 : block (columnOK true (flip 50) yv50 ws angular50) 28 1 = true := by decide +kernel
theorem yc50_29 : block (columnOK true (flip 50) yv50 ws angular50) 29 1 = true := by decide +kernel
theorem yc50_30 : block (columnOK true (flip 50) yv50 ws angular50) 30 1 = true := by decide +kernel
theorem yc50_31 : block (columnOK true (flip 50) yv50 ws angular50) 31 1 = true := by decide +kernel
theorem yc50_32 : block (columnOK true (flip 50) yv50 ws angular50) 32 1 = true := by decide +kernel
theorem yc50_33 : block (columnOK true (flip 50) yv50 ws angular50) 33 1 = true := by decide +kernel
theorem yc50_34 : block (columnOK true (flip 50) yv50 ws angular50) 34 1 = true := by decide +kernel
theorem yc50_35 : block (columnOK true (flip 50) yv50 ws angular50) 35 1 = true := by decide +kernel
theorem yc50_36 : block (columnOK true (flip 50) yv50 ws angular50) 36 1 = true := by decide +kernel
theorem yc50_37 : block (columnOK true (flip 50) yv50 ws angular50) 37 1 = true := by decide +kernel
theorem yc50_38 : block (columnOK true (flip 50) yv50 ws angular50) 38 1 = true := by decide +kernel
theorem yc50_39 : block (columnOK true (flip 50) yv50 ws angular50) 39 1 = true := by decide +kernel
theorem yc50_40 : block (columnOK true (flip 50) yv50 ws angular50) 40 1 = true := by decide +kernel
theorem yc50_41 : block (columnOK true (flip 50) yv50 ws angular50) 41 1 = true := by decide +kernel
theorem yc50_42 : block (columnOK true (flip 50) yv50 ws angular50) 42 1 = true := by decide +kernel
theorem yc50_43 : block (columnOK true (flip 50) yv50 ws angular50) 43 1 = true := by decide +kernel
theorem yc50_44 : block (columnOK true (flip 50) yv50 ws angular50) 44 1 = true := by decide +kernel
theorem yc50_45 : block (columnOK true (flip 50) yv50 ws angular50) 45 1 = true := by decide +kernel
theorem yc50_46 : block (columnOK true (flip 50) yv50 ws angular50) 46 1 = true := by decide +kernel
theorem yc50_47 : block (columnOK true (flip 50) yv50 ws angular50) 47 1 = true := by decide +kernel
theorem yc50_48 : block (columnOK true (flip 50) yv50 ws angular50) 48 1 = true := by decide +kernel
theorem yc50_49 : block (columnOK true (flip 50) yv50 ws angular50) 49 1 = true := by decide +kernel
theorem yc50_50 : block (columnOK true (flip 50) yv50 ws angular50) 50 1 = true := by decide +kernel
theorem yc50_51 : block (columnOK true (flip 50) yv50 ws angular50) 51 1 = true := by decide +kernel
theorem yc50_52 : block (columnOK true (flip 50) yv50 ws angular50) 52 1 = true := by decide +kernel
theorem yc50_53 : block (columnOK true (flip 50) yv50 ws angular50) 53 1 = true := by decide +kernel
theorem yc50_54 : block (columnOK true (flip 50) yv50 ws angular50) 54 1 = true := by decide +kernel
theorem yc50_55 : block (columnOK true (flip 50) yv50 ws angular50) 55 1 = true := by decide +kernel
theorem yc50_56 : block (columnOK true (flip 50) yv50 ws angular50) 56 1 = true := by decide +kernel
theorem yc50_57 : block (columnOK true (flip 50) yv50 ws angular50) 57 1 = true := by decide +kernel
theorem yc50_58 : block (columnOK true (flip 50) yv50 ws angular50) 58 1 = true := by decide +kernel
theorem yc50_59 : block (columnOK true (flip 50) yv50 ws angular50) 59 1 = true := by decide +kernel
theorem yc50_60 : block (columnOK true (flip 50) yv50 ws angular50) 60 1 = true := by decide +kernel
theorem yc50 : every (columnOK true (flip 50) yv50 ws angular50) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc50_0 yc50_1 rfl rfl) yc50_2 rfl rfl) yc50_3 rfl rfl) yc50_4 rfl rfl) yc50_5 rfl rfl) yc50_6 rfl rfl) yc50_7 rfl rfl) yc50_8 rfl rfl) yc50_9 rfl rfl) yc50_10 rfl rfl) yc50_11 rfl rfl) yc50_12 rfl rfl) yc50_13 rfl rfl) yc50_14 rfl rfl) yc50_15 rfl rfl) yc50_16 rfl rfl) yc50_17 rfl rfl) yc50_18 rfl rfl) yc50_19 rfl rfl) yc50_20 rfl rfl) yc50_21 rfl rfl) yc50_22 rfl rfl) yc50_23 rfl rfl) yc50_24 rfl rfl) yc50_25 rfl rfl) yc50_26 rfl rfl) yc50_27 rfl rfl) yc50_28 rfl rfl) yc50_29 rfl rfl) yc50_30 rfl rfl) yc50_31 rfl rfl) yc50_32 rfl rfl) yc50_33 rfl rfl) yc50_34 rfl rfl) yc50_35 rfl rfl) yc50_36 rfl rfl) yc50_37 rfl rfl) yc50_38 rfl rfl) yc50_39 rfl rfl) yc50_40 rfl rfl) yc50_41 rfl rfl) yc50_42 rfl rfl) yc50_43 rfl rfl) yc50_44 rfl rfl) yc50_45 rfl rfl) yc50_46 rfl rfl) yc50_47 rfl rfl) yc50_48 rfl rfl) yc50_49 rfl rfl) yc50_50 rfl rfl) yc50_51 rfl rfl) yc50_52 rfl rfl) yc50_53 rfl rfl) yc50_54 rfl rfl) yc50_55 rfl rfl) yc50_56 rfl rfl) yc50_57 rfl rfl) yc50_58 rfl rfl) yc50_59 rfl rfl) yc50_60 rfl rfl)
theorem yl50 : link 1026 true (flip 50) (read b50) yv50 ws angular50 = true :=
  linkFull yt50 yc50 (by decide +kernel)
theorem mid50 : intermediateOK angular50 = true := by decide +kernel
theorem yc147_0 : block (columnOK true (flip 147) yv50 ws angular147) 0 1 = true := by decide +kernel
theorem yc147_1 : block (columnOK true (flip 147) yv50 ws angular147) 1 1 = true := by decide +kernel
theorem yc147_2 : block (columnOK true (flip 147) yv50 ws angular147) 2 1 = true := by decide +kernel
theorem yc147_3 : block (columnOK true (flip 147) yv50 ws angular147) 3 1 = true := by decide +kernel
theorem yc147_4 : block (columnOK true (flip 147) yv50 ws angular147) 4 1 = true := by decide +kernel
theorem yc147_5 : block (columnOK true (flip 147) yv50 ws angular147) 5 1 = true := by decide +kernel
theorem yc147_6 : block (columnOK true (flip 147) yv50 ws angular147) 6 1 = true := by decide +kernel
theorem yc147_7 : block (columnOK true (flip 147) yv50 ws angular147) 7 1 = true := by decide +kernel
theorem yc147_8 : block (columnOK true (flip 147) yv50 ws angular147) 8 1 = true := by decide +kernel
theorem yc147_9 : block (columnOK true (flip 147) yv50 ws angular147) 9 1 = true := by decide +kernel
theorem yc147_10 : block (columnOK true (flip 147) yv50 ws angular147) 10 1 = true := by decide +kernel
theorem yc147_11 : block (columnOK true (flip 147) yv50 ws angular147) 11 1 = true := by decide +kernel
theorem yc147_12 : block (columnOK true (flip 147) yv50 ws angular147) 12 1 = true := by decide +kernel
theorem yc147_13 : block (columnOK true (flip 147) yv50 ws angular147) 13 1 = true := by decide +kernel
theorem yc147_14 : block (columnOK true (flip 147) yv50 ws angular147) 14 1 = true := by decide +kernel
theorem yc147_15 : block (columnOK true (flip 147) yv50 ws angular147) 15 1 = true := by decide +kernel
theorem yc147_16 : block (columnOK true (flip 147) yv50 ws angular147) 16 1 = true := by decide +kernel
theorem yc147_17 : block (columnOK true (flip 147) yv50 ws angular147) 17 1 = true := by decide +kernel
theorem yc147_18 : block (columnOK true (flip 147) yv50 ws angular147) 18 1 = true := by decide +kernel
theorem yc147_19 : block (columnOK true (flip 147) yv50 ws angular147) 19 1 = true := by decide +kernel
theorem yc147_20 : block (columnOK true (flip 147) yv50 ws angular147) 20 1 = true := by decide +kernel
theorem yc147_21 : block (columnOK true (flip 147) yv50 ws angular147) 21 1 = true := by decide +kernel
theorem yc147_22 : block (columnOK true (flip 147) yv50 ws angular147) 22 1 = true := by decide +kernel
theorem yc147_23 : block (columnOK true (flip 147) yv50 ws angular147) 23 1 = true := by decide +kernel
theorem yc147_24 : block (columnOK true (flip 147) yv50 ws angular147) 24 1 = true := by decide +kernel
theorem yc147_25 : block (columnOK true (flip 147) yv50 ws angular147) 25 1 = true := by decide +kernel
theorem yc147_26 : block (columnOK true (flip 147) yv50 ws angular147) 26 1 = true := by decide +kernel
theorem yc147_27 : block (columnOK true (flip 147) yv50 ws angular147) 27 1 = true := by decide +kernel
theorem yc147_28 : block (columnOK true (flip 147) yv50 ws angular147) 28 1 = true := by decide +kernel
theorem yc147_29 : block (columnOK true (flip 147) yv50 ws angular147) 29 1 = true := by decide +kernel
theorem yc147_30 : block (columnOK true (flip 147) yv50 ws angular147) 30 1 = true := by decide +kernel
theorem yc147_31 : block (columnOK true (flip 147) yv50 ws angular147) 31 1 = true := by decide +kernel
theorem yc147_32 : block (columnOK true (flip 147) yv50 ws angular147) 32 1 = true := by decide +kernel
theorem yc147_33 : block (columnOK true (flip 147) yv50 ws angular147) 33 1 = true := by decide +kernel
theorem yc147_34 : block (columnOK true (flip 147) yv50 ws angular147) 34 1 = true := by decide +kernel
theorem yc147_35 : block (columnOK true (flip 147) yv50 ws angular147) 35 1 = true := by decide +kernel
theorem yc147_36 : block (columnOK true (flip 147) yv50 ws angular147) 36 1 = true := by decide +kernel
theorem yc147_37 : block (columnOK true (flip 147) yv50 ws angular147) 37 1 = true := by decide +kernel
theorem yc147_38 : block (columnOK true (flip 147) yv50 ws angular147) 38 1 = true := by decide +kernel
theorem yc147_39 : block (columnOK true (flip 147) yv50 ws angular147) 39 1 = true := by decide +kernel
theorem yc147_40 : block (columnOK true (flip 147) yv50 ws angular147) 40 1 = true := by decide +kernel
theorem yc147_41 : block (columnOK true (flip 147) yv50 ws angular147) 41 1 = true := by decide +kernel
theorem yc147_42 : block (columnOK true (flip 147) yv50 ws angular147) 42 1 = true := by decide +kernel
theorem yc147_43 : block (columnOK true (flip 147) yv50 ws angular147) 43 1 = true := by decide +kernel
theorem yc147_44 : block (columnOK true (flip 147) yv50 ws angular147) 44 1 = true := by decide +kernel
theorem yc147_45 : block (columnOK true (flip 147) yv50 ws angular147) 45 1 = true := by decide +kernel
theorem yc147_46 : block (columnOK true (flip 147) yv50 ws angular147) 46 1 = true := by decide +kernel
theorem yc147_47 : block (columnOK true (flip 147) yv50 ws angular147) 47 1 = true := by decide +kernel
theorem yc147_48 : block (columnOK true (flip 147) yv50 ws angular147) 48 1 = true := by decide +kernel
theorem yc147_49 : block (columnOK true (flip 147) yv50 ws angular147) 49 1 = true := by decide +kernel
theorem yc147_50 : block (columnOK true (flip 147) yv50 ws angular147) 50 1 = true := by decide +kernel
theorem yc147_51 : block (columnOK true (flip 147) yv50 ws angular147) 51 1 = true := by decide +kernel
theorem yc147_52 : block (columnOK true (flip 147) yv50 ws angular147) 52 1 = true := by decide +kernel
theorem yc147_53 : block (columnOK true (flip 147) yv50 ws angular147) 53 1 = true := by decide +kernel
theorem yc147_54 : block (columnOK true (flip 147) yv50 ws angular147) 54 1 = true := by decide +kernel
theorem yc147_55 : block (columnOK true (flip 147) yv50 ws angular147) 55 1 = true := by decide +kernel
theorem yc147_56 : block (columnOK true (flip 147) yv50 ws angular147) 56 1 = true := by decide +kernel
theorem yc147_57 : block (columnOK true (flip 147) yv50 ws angular147) 57 1 = true := by decide +kernel
theorem yc147_58 : block (columnOK true (flip 147) yv50 ws angular147) 58 1 = true := by decide +kernel
theorem yc147_59 : block (columnOK true (flip 147) yv50 ws angular147) 59 1 = true := by decide +kernel
theorem yc147_60 : block (columnOK true (flip 147) yv50 ws angular147) 60 1 = true := by decide +kernel
theorem yc147 : every (columnOK true (flip 147) yv50 ws angular147) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc147_0 yc147_1 rfl rfl) yc147_2 rfl rfl) yc147_3 rfl rfl) yc147_4 rfl rfl) yc147_5 rfl rfl) yc147_6 rfl rfl) yc147_7 rfl rfl) yc147_8 rfl rfl) yc147_9 rfl rfl) yc147_10 rfl rfl) yc147_11 rfl rfl) yc147_12 rfl rfl) yc147_13 rfl rfl) yc147_14 rfl rfl) yc147_15 rfl rfl) yc147_16 rfl rfl) yc147_17 rfl rfl) yc147_18 rfl rfl) yc147_19 rfl rfl) yc147_20 rfl rfl) yc147_21 rfl rfl) yc147_22 rfl rfl) yc147_23 rfl rfl) yc147_24 rfl rfl) yc147_25 rfl rfl) yc147_26 rfl rfl) yc147_27 rfl rfl) yc147_28 rfl rfl) yc147_29 rfl rfl) yc147_30 rfl rfl) yc147_31 rfl rfl) yc147_32 rfl rfl) yc147_33 rfl rfl) yc147_34 rfl rfl) yc147_35 rfl rfl) yc147_36 rfl rfl) yc147_37 rfl rfl) yc147_38 rfl rfl) yc147_39 rfl rfl) yc147_40 rfl rfl) yc147_41 rfl rfl) yc147_42 rfl rfl) yc147_43 rfl rfl) yc147_44 rfl rfl) yc147_45 rfl rfl) yc147_46 rfl rfl) yc147_47 rfl rfl) yc147_48 rfl rfl) yc147_49 rfl rfl) yc147_50 rfl rfl) yc147_51 rfl rfl) yc147_52 rfl rfl) yc147_53 rfl rfl) yc147_54 rfl rfl) yc147_55 rfl rfl) yc147_56 rfl rfl) yc147_57 rfl rfl) yc147_58 rfl rfl) yc147_59 rfl rfl) yc147_60 rfl rfl)
theorem yl147 : link 1026 true (flip 147) (read b50) yv50 ws angular147 = true :=
  linkFull yt50 yc147 (by decide +kernel)
theorem mid147 : intermediateOK angular147 = true := by decide +kernel
