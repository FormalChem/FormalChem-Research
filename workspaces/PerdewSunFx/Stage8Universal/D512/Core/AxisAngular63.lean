import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a63 : Data := yReal 63
def b63 : Data := yImag 63
theorem yr63_0 : block (angChecks 63 a63 b63) 0 34 = true := angBlock_to_block 63 a63 b63 0 34 (by decide +kernel)
theorem yr63_1 : block (angChecks 63 a63 b63) 34 34 = true := angBlock_to_block 63 a63 b63 34 34 (by decide +kernel)
theorem yr63_2 : block (angChecks 63 a63 b63) 68 34 = true := angBlock_to_block 63 a63 b63 68 34 (by decide +kernel)
theorem yr63_3 : block (angChecks 63 a63 b63) 102 34 = true := angBlock_to_block 63 a63 b63 102 34 (by decide +kernel)
theorem yr63_4 : block (angChecks 63 a63 b63) 136 34 = true := angBlock_to_block 63 a63 b63 136 34 (by decide +kernel)
theorem yr63_5 : block (angChecks 63 a63 b63) 170 34 = true := angBlock_to_block 63 a63 b63 170 34 (by decide +kernel)
theorem yr63_6 : block (angChecks 63 a63 b63) 204 34 = true := angBlock_to_block 63 a63 b63 204 34 (by decide +kernel)
theorem yr63_7 : block (angChecks 63 a63 b63) 238 34 = true := angBlock_to_block 63 a63 b63 238 34 (by decide +kernel)
theorem yr63_8 : block (angChecks 63 a63 b63) 272 34 = true := angBlock_to_block 63 a63 b63 272 34 (by decide +kernel)
theorem yr63_9 : block (angChecks 63 a63 b63) 306 34 = true := angBlock_to_block 63 a63 b63 306 34 (by decide +kernel)
theorem yr63_10 : block (angChecks 63 a63 b63) 340 34 = true := angBlock_to_block 63 a63 b63 340 34 (by decide +kernel)
theorem yr63_11 : block (angChecks 63 a63 b63) 374 34 = true := angBlock_to_block 63 a63 b63 374 34 (by decide +kernel)
theorem yr63_12 : block (angChecks 63 a63 b63) 408 34 = true := angBlock_to_block 63 a63 b63 408 34 (by decide +kernel)
theorem yr63_13 : block (angChecks 63 a63 b63) 442 34 = true := angBlock_to_block 63 a63 b63 442 34 (by decide +kernel)
theorem yr63_14 : block (angChecks 63 a63 b63) 476 34 = true := angBlock_to_block 63 a63 b63 476 34 (by decide +kernel)
theorem yr63_15 : block (angChecks 63 a63 b63) 510 34 = true := angBlock_to_block 63 a63 b63 510 34 (by decide +kernel)
theorem yr63_16 : block (angChecks 63 a63 b63) 544 34 = true := angBlock_to_block 63 a63 b63 544 34 (by decide +kernel)
theorem yr63_17 : block (angChecks 63 a63 b63) 578 34 = true := angBlock_to_block 63 a63 b63 578 34 (by decide +kernel)
theorem yr63_18 : block (angChecks 63 a63 b63) 612 34 = true := angBlock_to_block 63 a63 b63 612 34 (by decide +kernel)
theorem yr63_19 : block (angChecks 63 a63 b63) 646 34 = true := angBlock_to_block 63 a63 b63 646 34 (by decide +kernel)
theorem yr63_20 : block (angChecks 63 a63 b63) 680 34 = true := angBlock_to_block 63 a63 b63 680 34 (by decide +kernel)
theorem yr63_21 : block (angChecks 63 a63 b63) 714 34 = true := angBlock_to_block 63 a63 b63 714 34 (by decide +kernel)
theorem yr63_22 : block (angChecks 63 a63 b63) 748 34 = true := angBlock_to_block 63 a63 b63 748 34 (by decide +kernel)
theorem yr63_23 : block (angChecks 63 a63 b63) 782 34 = true := angBlock_to_block 63 a63 b63 782 34 (by decide +kernel)
theorem yr63_24 : block (angChecks 63 a63 b63) 816 34 = true := angBlock_to_block 63 a63 b63 816 34 (by decide +kernel)
theorem yr63_25 : block (angChecks 63 a63 b63) 850 34 = true := angBlock_to_block 63 a63 b63 850 34 (by decide +kernel)
theorem yr63_26 : block (angChecks 63 a63 b63) 884 34 = true := angBlock_to_block 63 a63 b63 884 34 (by decide +kernel)
theorem yr63_27 : block (angChecks 63 a63 b63) 918 34 = true := angBlock_to_block 63 a63 b63 918 34 (by decide +kernel)
theorem yr63_28 : block (angChecks 63 a63 b63) 952 34 = true := angBlock_to_block 63 a63 b63 952 34 (by decide +kernel)
theorem yr63_29 : block (angChecks 63 a63 b63) 986 34 = true := angBlock_to_block 63 a63 b63 986 34 (by decide +kernel)
theorem yr63_30 : block (angChecks 63 a63 b63) 1020 6 = true := angBlock_to_block 63 a63 b63 1020 6 (by decide +kernel)
theorem yr63 : angularOK (ycell 63) (read a63) (read b63) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr63_0 yr63_1 rfl rfl) yr63_2 rfl rfl) yr63_3 rfl rfl) yr63_4 rfl rfl) yr63_5 rfl rfl) yr63_6 rfl rfl) yr63_7 rfl rfl) yr63_8 rfl rfl) yr63_9 rfl rfl) yr63_10 rfl rfl) yr63_11 rfl rfl) yr63_12 rfl rfl) yr63_13 rfl rfl) yr63_14 rfl rfl) yr63_15 rfl rfl) yr63_16 rfl rfl) yr63_17 rfl rfl) yr63_18 rfl rfl) yr63_19 rfl rfl) yr63_20 rfl rfl) yr63_21 rfl rfl) yr63_22 rfl rfl) yr63_23 rfl rfl) yr63_24 rfl rfl) yr63_25 rfl rfl) yr63_26 rfl rfl) yr63_27 rfl rfl) yr63_28 rfl rfl) yr63_29 rfl rfl) yr63_30 rfl rfl) (by decide +kernel)

def yv63 : PackedRows := yPacked 63
theorem yt63_0 : block (taylorOK (read b63) yv63) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 0 65 (by decide +kernel)
theorem yt63_1 : block (taylorOK (read b63) yv63) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 65 65 (by decide +kernel)
theorem yt63_2 : block (taylorOK (read b63) yv63) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 130 65 (by decide +kernel)
theorem yt63_3 : block (taylorOK (read b63) yv63) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 195 65 (by decide +kernel)
theorem yt63_4 : block (taylorOK (read b63) yv63) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 260 65 (by decide +kernel)
theorem yt63_5 : block (taylorOK (read b63) yv63) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 325 65 (by decide +kernel)
theorem yt63_6 : block (taylorOK (read b63) yv63) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 390 65 (by decide +kernel)
theorem yt63_7 : block (taylorOK (read b63) yv63) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 455 65 (by decide +kernel)
theorem yt63_8 : block (taylorOK (read b63) yv63) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 520 65 (by decide +kernel)
theorem yt63_9 : block (taylorOK (read b63) yv63) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 585 65 (by decide +kernel)
theorem yt63_10 : block (taylorOK (read b63) yv63) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 650 65 (by decide +kernel)
theorem yt63_11 : block (taylorOK (read b63) yv63) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 715 65 (by decide +kernel)
theorem yt63_12 : block (taylorOK (read b63) yv63) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 780 65 (by decide +kernel)
theorem yt63_13 : block (taylorOK (read b63) yv63) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 845 65 (by decide +kernel)
theorem yt63_14 : block (taylorOK (read b63) yv63) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 910 65 (by decide +kernel)
theorem yt63_15 : block (taylorOK (read b63) yv63) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b63 yv63 975 51 (by decide +kernel)
theorem yt63 : every (taylorOK (read b63) yv63) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt63_0 yt63_1 rfl rfl) yt63_2 rfl rfl) yt63_3 rfl rfl) yt63_4 rfl rfl) yt63_5 rfl rfl) yt63_6 rfl rfl) yt63_7 rfl rfl) yt63_8 rfl rfl) yt63_9 rfl rfl) yt63_10 rfl rfl) yt63_11 rfl rfl) yt63_12 rfl rfl) yt63_13 rfl rfl) yt63_14 rfl rfl) yt63_15 rfl rfl)
theorem yc63_0 : block (columnOK true (flip 63) yv63 ws angular63) 0 1 = true := by decide +kernel
theorem yc63_1 : block (columnOK true (flip 63) yv63 ws angular63) 1 1 = true := by decide +kernel
theorem yc63_2 : block (columnOK true (flip 63) yv63 ws angular63) 2 1 = true := by decide +kernel
theorem yc63_3 : block (columnOK true (flip 63) yv63 ws angular63) 3 1 = true := by decide +kernel
theorem yc63_4 : block (columnOK true (flip 63) yv63 ws angular63) 4 1 = true := by decide +kernel
theorem yc63_5 : block (columnOK true (flip 63) yv63 ws angular63) 5 1 = true := by decide +kernel
theorem yc63_6 : block (columnOK true (flip 63) yv63 ws angular63) 6 1 = true := by decide +kernel
theorem yc63_7 : block (columnOK true (flip 63) yv63 ws angular63) 7 1 = true := by decide +kernel
theorem yc63_8 : block (columnOK true (flip 63) yv63 ws angular63) 8 1 = true := by decide +kernel
theorem yc63_9 : block (columnOK true (flip 63) yv63 ws angular63) 9 1 = true := by decide +kernel
theorem yc63_10 : block (columnOK true (flip 63) yv63 ws angular63) 10 1 = true := by decide +kernel
theorem yc63_11 : block (columnOK true (flip 63) yv63 ws angular63) 11 1 = true := by decide +kernel
theorem yc63_12 : block (columnOK true (flip 63) yv63 ws angular63) 12 1 = true := by decide +kernel
theorem yc63_13 : block (columnOK true (flip 63) yv63 ws angular63) 13 1 = true := by decide +kernel
theorem yc63_14 : block (columnOK true (flip 63) yv63 ws angular63) 14 1 = true := by decide +kernel
theorem yc63_15 : block (columnOK true (flip 63) yv63 ws angular63) 15 1 = true := by decide +kernel
theorem yc63_16 : block (columnOK true (flip 63) yv63 ws angular63) 16 1 = true := by decide +kernel
theorem yc63_17 : block (columnOK true (flip 63) yv63 ws angular63) 17 1 = true := by decide +kernel
theorem yc63_18 : block (columnOK true (flip 63) yv63 ws angular63) 18 1 = true := by decide +kernel
theorem yc63_19 : block (columnOK true (flip 63) yv63 ws angular63) 19 1 = true := by decide +kernel
theorem yc63_20 : block (columnOK true (flip 63) yv63 ws angular63) 20 1 = true := by decide +kernel
theorem yc63_21 : block (columnOK true (flip 63) yv63 ws angular63) 21 1 = true := by decide +kernel
theorem yc63_22 : block (columnOK true (flip 63) yv63 ws angular63) 22 1 = true := by decide +kernel
theorem yc63_23 : block (columnOK true (flip 63) yv63 ws angular63) 23 1 = true := by decide +kernel
theorem yc63_24 : block (columnOK true (flip 63) yv63 ws angular63) 24 1 = true := by decide +kernel
theorem yc63_25 : block (columnOK true (flip 63) yv63 ws angular63) 25 1 = true := by decide +kernel
theorem yc63_26 : block (columnOK true (flip 63) yv63 ws angular63) 26 1 = true := by decide +kernel
theorem yc63_27 : block (columnOK true (flip 63) yv63 ws angular63) 27 1 = true := by decide +kernel
theorem yc63_28 : block (columnOK true (flip 63) yv63 ws angular63) 28 1 = true := by decide +kernel
theorem yc63_29 : block (columnOK true (flip 63) yv63 ws angular63) 29 1 = true := by decide +kernel
theorem yc63_30 : block (columnOK true (flip 63) yv63 ws angular63) 30 1 = true := by decide +kernel
theorem yc63_31 : block (columnOK true (flip 63) yv63 ws angular63) 31 1 = true := by decide +kernel
theorem yc63_32 : block (columnOK true (flip 63) yv63 ws angular63) 32 1 = true := by decide +kernel
theorem yc63_33 : block (columnOK true (flip 63) yv63 ws angular63) 33 1 = true := by decide +kernel
theorem yc63_34 : block (columnOK true (flip 63) yv63 ws angular63) 34 1 = true := by decide +kernel
theorem yc63_35 : block (columnOK true (flip 63) yv63 ws angular63) 35 1 = true := by decide +kernel
theorem yc63_36 : block (columnOK true (flip 63) yv63 ws angular63) 36 1 = true := by decide +kernel
theorem yc63_37 : block (columnOK true (flip 63) yv63 ws angular63) 37 1 = true := by decide +kernel
theorem yc63_38 : block (columnOK true (flip 63) yv63 ws angular63) 38 1 = true := by decide +kernel
theorem yc63_39 : block (columnOK true (flip 63) yv63 ws angular63) 39 1 = true := by decide +kernel
theorem yc63_40 : block (columnOK true (flip 63) yv63 ws angular63) 40 1 = true := by decide +kernel
theorem yc63_41 : block (columnOK true (flip 63) yv63 ws angular63) 41 1 = true := by decide +kernel
theorem yc63_42 : block (columnOK true (flip 63) yv63 ws angular63) 42 1 = true := by decide +kernel
theorem yc63_43 : block (columnOK true (flip 63) yv63 ws angular63) 43 1 = true := by decide +kernel
theorem yc63_44 : block (columnOK true (flip 63) yv63 ws angular63) 44 1 = true := by decide +kernel
theorem yc63_45 : block (columnOK true (flip 63) yv63 ws angular63) 45 1 = true := by decide +kernel
theorem yc63_46 : block (columnOK true (flip 63) yv63 ws angular63) 46 1 = true := by decide +kernel
theorem yc63_47 : block (columnOK true (flip 63) yv63 ws angular63) 47 1 = true := by decide +kernel
theorem yc63_48 : block (columnOK true (flip 63) yv63 ws angular63) 48 1 = true := by decide +kernel
theorem yc63_49 : block (columnOK true (flip 63) yv63 ws angular63) 49 1 = true := by decide +kernel
theorem yc63_50 : block (columnOK true (flip 63) yv63 ws angular63) 50 1 = true := by decide +kernel
theorem yc63_51 : block (columnOK true (flip 63) yv63 ws angular63) 51 1 = true := by decide +kernel
theorem yc63_52 : block (columnOK true (flip 63) yv63 ws angular63) 52 1 = true := by decide +kernel
theorem yc63_53 : block (columnOK true (flip 63) yv63 ws angular63) 53 1 = true := by decide +kernel
theorem yc63_54 : block (columnOK true (flip 63) yv63 ws angular63) 54 1 = true := by decide +kernel
theorem yc63_55 : block (columnOK true (flip 63) yv63 ws angular63) 55 1 = true := by decide +kernel
theorem yc63_56 : block (columnOK true (flip 63) yv63 ws angular63) 56 1 = true := by decide +kernel
theorem yc63_57 : block (columnOK true (flip 63) yv63 ws angular63) 57 1 = true := by decide +kernel
theorem yc63_58 : block (columnOK true (flip 63) yv63 ws angular63) 58 1 = true := by decide +kernel
theorem yc63_59 : block (columnOK true (flip 63) yv63 ws angular63) 59 1 = true := by decide +kernel
theorem yc63_60 : block (columnOK true (flip 63) yv63 ws angular63) 60 1 = true := by decide +kernel
theorem yc63 : every (columnOK true (flip 63) yv63 ws angular63) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc63_0 yc63_1 rfl rfl) yc63_2 rfl rfl) yc63_3 rfl rfl) yc63_4 rfl rfl) yc63_5 rfl rfl) yc63_6 rfl rfl) yc63_7 rfl rfl) yc63_8 rfl rfl) yc63_9 rfl rfl) yc63_10 rfl rfl) yc63_11 rfl rfl) yc63_12 rfl rfl) yc63_13 rfl rfl) yc63_14 rfl rfl) yc63_15 rfl rfl) yc63_16 rfl rfl) yc63_17 rfl rfl) yc63_18 rfl rfl) yc63_19 rfl rfl) yc63_20 rfl rfl) yc63_21 rfl rfl) yc63_22 rfl rfl) yc63_23 rfl rfl) yc63_24 rfl rfl) yc63_25 rfl rfl) yc63_26 rfl rfl) yc63_27 rfl rfl) yc63_28 rfl rfl) yc63_29 rfl rfl) yc63_30 rfl rfl) yc63_31 rfl rfl) yc63_32 rfl rfl) yc63_33 rfl rfl) yc63_34 rfl rfl) yc63_35 rfl rfl) yc63_36 rfl rfl) yc63_37 rfl rfl) yc63_38 rfl rfl) yc63_39 rfl rfl) yc63_40 rfl rfl) yc63_41 rfl rfl) yc63_42 rfl rfl) yc63_43 rfl rfl) yc63_44 rfl rfl) yc63_45 rfl rfl) yc63_46 rfl rfl) yc63_47 rfl rfl) yc63_48 rfl rfl) yc63_49 rfl rfl) yc63_50 rfl rfl) yc63_51 rfl rfl) yc63_52 rfl rfl) yc63_53 rfl rfl) yc63_54 rfl rfl) yc63_55 rfl rfl) yc63_56 rfl rfl) yc63_57 rfl rfl) yc63_58 rfl rfl) yc63_59 rfl rfl) yc63_60 rfl rfl)
theorem yl63 : link 1026 true (flip 63) (read b63) yv63 ws angular63 = true :=
  linkFull yt63 yc63 (by decide +kernel)
theorem mid63 : intermediateOK angular63 = true := by decide +kernel
theorem yc160_0 : block (columnOK true (flip 160) yv63 ws angular160) 0 1 = true := by decide +kernel
theorem yc160_1 : block (columnOK true (flip 160) yv63 ws angular160) 1 1 = true := by decide +kernel
theorem yc160_2 : block (columnOK true (flip 160) yv63 ws angular160) 2 1 = true := by decide +kernel
theorem yc160_3 : block (columnOK true (flip 160) yv63 ws angular160) 3 1 = true := by decide +kernel
theorem yc160_4 : block (columnOK true (flip 160) yv63 ws angular160) 4 1 = true := by decide +kernel
theorem yc160_5 : block (columnOK true (flip 160) yv63 ws angular160) 5 1 = true := by decide +kernel
theorem yc160_6 : block (columnOK true (flip 160) yv63 ws angular160) 6 1 = true := by decide +kernel
theorem yc160_7 : block (columnOK true (flip 160) yv63 ws angular160) 7 1 = true := by decide +kernel
theorem yc160_8 : block (columnOK true (flip 160) yv63 ws angular160) 8 1 = true := by decide +kernel
theorem yc160_9 : block (columnOK true (flip 160) yv63 ws angular160) 9 1 = true := by decide +kernel
theorem yc160_10 : block (columnOK true (flip 160) yv63 ws angular160) 10 1 = true := by decide +kernel
theorem yc160_11 : block (columnOK true (flip 160) yv63 ws angular160) 11 1 = true := by decide +kernel
theorem yc160_12 : block (columnOK true (flip 160) yv63 ws angular160) 12 1 = true := by decide +kernel
theorem yc160_13 : block (columnOK true (flip 160) yv63 ws angular160) 13 1 = true := by decide +kernel
theorem yc160_14 : block (columnOK true (flip 160) yv63 ws angular160) 14 1 = true := by decide +kernel
theorem yc160_15 : block (columnOK true (flip 160) yv63 ws angular160) 15 1 = true := by decide +kernel
theorem yc160_16 : block (columnOK true (flip 160) yv63 ws angular160) 16 1 = true := by decide +kernel
theorem yc160_17 : block (columnOK true (flip 160) yv63 ws angular160) 17 1 = true := by decide +kernel
theorem yc160_18 : block (columnOK true (flip 160) yv63 ws angular160) 18 1 = true := by decide +kernel
theorem yc160_19 : block (columnOK true (flip 160) yv63 ws angular160) 19 1 = true := by decide +kernel
theorem yc160_20 : block (columnOK true (flip 160) yv63 ws angular160) 20 1 = true := by decide +kernel
theorem yc160_21 : block (columnOK true (flip 160) yv63 ws angular160) 21 1 = true := by decide +kernel
theorem yc160_22 : block (columnOK true (flip 160) yv63 ws angular160) 22 1 = true := by decide +kernel
theorem yc160_23 : block (columnOK true (flip 160) yv63 ws angular160) 23 1 = true := by decide +kernel
theorem yc160_24 : block (columnOK true (flip 160) yv63 ws angular160) 24 1 = true := by decide +kernel
theorem yc160_25 : block (columnOK true (flip 160) yv63 ws angular160) 25 1 = true := by decide +kernel
theorem yc160_26 : block (columnOK true (flip 160) yv63 ws angular160) 26 1 = true := by decide +kernel
theorem yc160_27 : block (columnOK true (flip 160) yv63 ws angular160) 27 1 = true := by decide +kernel
theorem yc160_28 : block (columnOK true (flip 160) yv63 ws angular160) 28 1 = true := by decide +kernel
theorem yc160_29 : block (columnOK true (flip 160) yv63 ws angular160) 29 1 = true := by decide +kernel
theorem yc160_30 : block (columnOK true (flip 160) yv63 ws angular160) 30 1 = true := by decide +kernel
theorem yc160_31 : block (columnOK true (flip 160) yv63 ws angular160) 31 1 = true := by decide +kernel
theorem yc160_32 : block (columnOK true (flip 160) yv63 ws angular160) 32 1 = true := by decide +kernel
theorem yc160_33 : block (columnOK true (flip 160) yv63 ws angular160) 33 1 = true := by decide +kernel
theorem yc160_34 : block (columnOK true (flip 160) yv63 ws angular160) 34 1 = true := by decide +kernel
theorem yc160_35 : block (columnOK true (flip 160) yv63 ws angular160) 35 1 = true := by decide +kernel
theorem yc160_36 : block (columnOK true (flip 160) yv63 ws angular160) 36 1 = true := by decide +kernel
theorem yc160_37 : block (columnOK true (flip 160) yv63 ws angular160) 37 1 = true := by decide +kernel
theorem yc160_38 : block (columnOK true (flip 160) yv63 ws angular160) 38 1 = true := by decide +kernel
theorem yc160_39 : block (columnOK true (flip 160) yv63 ws angular160) 39 1 = true := by decide +kernel
theorem yc160_40 : block (columnOK true (flip 160) yv63 ws angular160) 40 1 = true := by decide +kernel
theorem yc160_41 : block (columnOK true (flip 160) yv63 ws angular160) 41 1 = true := by decide +kernel
theorem yc160_42 : block (columnOK true (flip 160) yv63 ws angular160) 42 1 = true := by decide +kernel
theorem yc160_43 : block (columnOK true (flip 160) yv63 ws angular160) 43 1 = true := by decide +kernel
theorem yc160_44 : block (columnOK true (flip 160) yv63 ws angular160) 44 1 = true := by decide +kernel
theorem yc160_45 : block (columnOK true (flip 160) yv63 ws angular160) 45 1 = true := by decide +kernel
theorem yc160_46 : block (columnOK true (flip 160) yv63 ws angular160) 46 1 = true := by decide +kernel
theorem yc160_47 : block (columnOK true (flip 160) yv63 ws angular160) 47 1 = true := by decide +kernel
theorem yc160_48 : block (columnOK true (flip 160) yv63 ws angular160) 48 1 = true := by decide +kernel
theorem yc160_49 : block (columnOK true (flip 160) yv63 ws angular160) 49 1 = true := by decide +kernel
theorem yc160_50 : block (columnOK true (flip 160) yv63 ws angular160) 50 1 = true := by decide +kernel
theorem yc160_51 : block (columnOK true (flip 160) yv63 ws angular160) 51 1 = true := by decide +kernel
theorem yc160_52 : block (columnOK true (flip 160) yv63 ws angular160) 52 1 = true := by decide +kernel
theorem yc160_53 : block (columnOK true (flip 160) yv63 ws angular160) 53 1 = true := by decide +kernel
theorem yc160_54 : block (columnOK true (flip 160) yv63 ws angular160) 54 1 = true := by decide +kernel
theorem yc160_55 : block (columnOK true (flip 160) yv63 ws angular160) 55 1 = true := by decide +kernel
theorem yc160_56 : block (columnOK true (flip 160) yv63 ws angular160) 56 1 = true := by decide +kernel
theorem yc160_57 : block (columnOK true (flip 160) yv63 ws angular160) 57 1 = true := by decide +kernel
theorem yc160_58 : block (columnOK true (flip 160) yv63 ws angular160) 58 1 = true := by decide +kernel
theorem yc160_59 : block (columnOK true (flip 160) yv63 ws angular160) 59 1 = true := by decide +kernel
theorem yc160_60 : block (columnOK true (flip 160) yv63 ws angular160) 60 1 = true := by decide +kernel
theorem yc160 : every (columnOK true (flip 160) yv63 ws angular160) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc160_0 yc160_1 rfl rfl) yc160_2 rfl rfl) yc160_3 rfl rfl) yc160_4 rfl rfl) yc160_5 rfl rfl) yc160_6 rfl rfl) yc160_7 rfl rfl) yc160_8 rfl rfl) yc160_9 rfl rfl) yc160_10 rfl rfl) yc160_11 rfl rfl) yc160_12 rfl rfl) yc160_13 rfl rfl) yc160_14 rfl rfl) yc160_15 rfl rfl) yc160_16 rfl rfl) yc160_17 rfl rfl) yc160_18 rfl rfl) yc160_19 rfl rfl) yc160_20 rfl rfl) yc160_21 rfl rfl) yc160_22 rfl rfl) yc160_23 rfl rfl) yc160_24 rfl rfl) yc160_25 rfl rfl) yc160_26 rfl rfl) yc160_27 rfl rfl) yc160_28 rfl rfl) yc160_29 rfl rfl) yc160_30 rfl rfl) yc160_31 rfl rfl) yc160_32 rfl rfl) yc160_33 rfl rfl) yc160_34 rfl rfl) yc160_35 rfl rfl) yc160_36 rfl rfl) yc160_37 rfl rfl) yc160_38 rfl rfl) yc160_39 rfl rfl) yc160_40 rfl rfl) yc160_41 rfl rfl) yc160_42 rfl rfl) yc160_43 rfl rfl) yc160_44 rfl rfl) yc160_45 rfl rfl) yc160_46 rfl rfl) yc160_47 rfl rfl) yc160_48 rfl rfl) yc160_49 rfl rfl) yc160_50 rfl rfl) yc160_51 rfl rfl) yc160_52 rfl rfl) yc160_53 rfl rfl) yc160_54 rfl rfl) yc160_55 rfl rfl) yc160_56 rfl rfl) yc160_57 rfl rfl) yc160_58 rfl rfl) yc160_59 rfl rfl) yc160_60 rfl rfl)
theorem yl160 : link 1026 true (flip 160) (read b63) yv63 ws angular160 = true :=
  linkFull yt63 yc160 (by decide +kernel)
theorem mid160 : intermediateOK angular160 = true := by decide +kernel
