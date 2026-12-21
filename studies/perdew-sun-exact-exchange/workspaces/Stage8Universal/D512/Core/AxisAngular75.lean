import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a75 : Data := yReal 75
def b75 : Data := yImag 75
theorem yr75_0 : block (angChecks 75 a75 b75) 0 34 = true := angBlock_to_block 75 a75 b75 0 34 (by decide +kernel)
theorem yr75_1 : block (angChecks 75 a75 b75) 34 34 = true := angBlock_to_block 75 a75 b75 34 34 (by decide +kernel)
theorem yr75_2 : block (angChecks 75 a75 b75) 68 34 = true := angBlock_to_block 75 a75 b75 68 34 (by decide +kernel)
theorem yr75_3 : block (angChecks 75 a75 b75) 102 34 = true := angBlock_to_block 75 a75 b75 102 34 (by decide +kernel)
theorem yr75_4 : block (angChecks 75 a75 b75) 136 34 = true := angBlock_to_block 75 a75 b75 136 34 (by decide +kernel)
theorem yr75_5 : block (angChecks 75 a75 b75) 170 34 = true := angBlock_to_block 75 a75 b75 170 34 (by decide +kernel)
theorem yr75_6 : block (angChecks 75 a75 b75) 204 34 = true := angBlock_to_block 75 a75 b75 204 34 (by decide +kernel)
theorem yr75_7 : block (angChecks 75 a75 b75) 238 34 = true := angBlock_to_block 75 a75 b75 238 34 (by decide +kernel)
theorem yr75_8 : block (angChecks 75 a75 b75) 272 34 = true := angBlock_to_block 75 a75 b75 272 34 (by decide +kernel)
theorem yr75_9 : block (angChecks 75 a75 b75) 306 34 = true := angBlock_to_block 75 a75 b75 306 34 (by decide +kernel)
theorem yr75_10 : block (angChecks 75 a75 b75) 340 34 = true := angBlock_to_block 75 a75 b75 340 34 (by decide +kernel)
theorem yr75_11 : block (angChecks 75 a75 b75) 374 34 = true := angBlock_to_block 75 a75 b75 374 34 (by decide +kernel)
theorem yr75_12 : block (angChecks 75 a75 b75) 408 34 = true := angBlock_to_block 75 a75 b75 408 34 (by decide +kernel)
theorem yr75_13 : block (angChecks 75 a75 b75) 442 34 = true := angBlock_to_block 75 a75 b75 442 34 (by decide +kernel)
theorem yr75_14 : block (angChecks 75 a75 b75) 476 34 = true := angBlock_to_block 75 a75 b75 476 34 (by decide +kernel)
theorem yr75_15 : block (angChecks 75 a75 b75) 510 34 = true := angBlock_to_block 75 a75 b75 510 34 (by decide +kernel)
theorem yr75_16 : block (angChecks 75 a75 b75) 544 34 = true := angBlock_to_block 75 a75 b75 544 34 (by decide +kernel)
theorem yr75_17 : block (angChecks 75 a75 b75) 578 34 = true := angBlock_to_block 75 a75 b75 578 34 (by decide +kernel)
theorem yr75_18 : block (angChecks 75 a75 b75) 612 34 = true := angBlock_to_block 75 a75 b75 612 34 (by decide +kernel)
theorem yr75_19 : block (angChecks 75 a75 b75) 646 34 = true := angBlock_to_block 75 a75 b75 646 34 (by decide +kernel)
theorem yr75_20 : block (angChecks 75 a75 b75) 680 34 = true := angBlock_to_block 75 a75 b75 680 34 (by decide +kernel)
theorem yr75_21 : block (angChecks 75 a75 b75) 714 34 = true := angBlock_to_block 75 a75 b75 714 34 (by decide +kernel)
theorem yr75_22 : block (angChecks 75 a75 b75) 748 34 = true := angBlock_to_block 75 a75 b75 748 34 (by decide +kernel)
theorem yr75_23 : block (angChecks 75 a75 b75) 782 34 = true := angBlock_to_block 75 a75 b75 782 34 (by decide +kernel)
theorem yr75_24 : block (angChecks 75 a75 b75) 816 34 = true := angBlock_to_block 75 a75 b75 816 34 (by decide +kernel)
theorem yr75_25 : block (angChecks 75 a75 b75) 850 34 = true := angBlock_to_block 75 a75 b75 850 34 (by decide +kernel)
theorem yr75_26 : block (angChecks 75 a75 b75) 884 34 = true := angBlock_to_block 75 a75 b75 884 34 (by decide +kernel)
theorem yr75_27 : block (angChecks 75 a75 b75) 918 34 = true := angBlock_to_block 75 a75 b75 918 34 (by decide +kernel)
theorem yr75_28 : block (angChecks 75 a75 b75) 952 34 = true := angBlock_to_block 75 a75 b75 952 34 (by decide +kernel)
theorem yr75_29 : block (angChecks 75 a75 b75) 986 34 = true := angBlock_to_block 75 a75 b75 986 34 (by decide +kernel)
theorem yr75_30 : block (angChecks 75 a75 b75) 1020 6 = true := angBlock_to_block 75 a75 b75 1020 6 (by decide +kernel)
theorem yr75 : angularOK (ycell 75) (read a75) (read b75) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr75_0 yr75_1 rfl rfl) yr75_2 rfl rfl) yr75_3 rfl rfl) yr75_4 rfl rfl) yr75_5 rfl rfl) yr75_6 rfl rfl) yr75_7 rfl rfl) yr75_8 rfl rfl) yr75_9 rfl rfl) yr75_10 rfl rfl) yr75_11 rfl rfl) yr75_12 rfl rfl) yr75_13 rfl rfl) yr75_14 rfl rfl) yr75_15 rfl rfl) yr75_16 rfl rfl) yr75_17 rfl rfl) yr75_18 rfl rfl) yr75_19 rfl rfl) yr75_20 rfl rfl) yr75_21 rfl rfl) yr75_22 rfl rfl) yr75_23 rfl rfl) yr75_24 rfl rfl) yr75_25 rfl rfl) yr75_26 rfl rfl) yr75_27 rfl rfl) yr75_28 rfl rfl) yr75_29 rfl rfl) yr75_30 rfl rfl) (by decide +kernel)

def yv75 : PackedRows := yPacked 75
theorem yt75_0 : block (taylorOK (read b75) yv75) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 0 65 (by decide +kernel)
theorem yt75_1 : block (taylorOK (read b75) yv75) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 65 65 (by decide +kernel)
theorem yt75_2 : block (taylorOK (read b75) yv75) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 130 65 (by decide +kernel)
theorem yt75_3 : block (taylorOK (read b75) yv75) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 195 65 (by decide +kernel)
theorem yt75_4 : block (taylorOK (read b75) yv75) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 260 65 (by decide +kernel)
theorem yt75_5 : block (taylorOK (read b75) yv75) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 325 65 (by decide +kernel)
theorem yt75_6 : block (taylorOK (read b75) yv75) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 390 65 (by decide +kernel)
theorem yt75_7 : block (taylorOK (read b75) yv75) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 455 65 (by decide +kernel)
theorem yt75_8 : block (taylorOK (read b75) yv75) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 520 65 (by decide +kernel)
theorem yt75_9 : block (taylorOK (read b75) yv75) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 585 65 (by decide +kernel)
theorem yt75_10 : block (taylorOK (read b75) yv75) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 650 65 (by decide +kernel)
theorem yt75_11 : block (taylorOK (read b75) yv75) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 715 65 (by decide +kernel)
theorem yt75_12 : block (taylorOK (read b75) yv75) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 780 65 (by decide +kernel)
theorem yt75_13 : block (taylorOK (read b75) yv75) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 845 65 (by decide +kernel)
theorem yt75_14 : block (taylorOK (read b75) yv75) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 910 65 (by decide +kernel)
theorem yt75_15 : block (taylorOK (read b75) yv75) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b75 yv75 975 51 (by decide +kernel)
theorem yt75 : every (taylorOK (read b75) yv75) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt75_0 yt75_1 rfl rfl) yt75_2 rfl rfl) yt75_3 rfl rfl) yt75_4 rfl rfl) yt75_5 rfl rfl) yt75_6 rfl rfl) yt75_7 rfl rfl) yt75_8 rfl rfl) yt75_9 rfl rfl) yt75_10 rfl rfl) yt75_11 rfl rfl) yt75_12 rfl rfl) yt75_13 rfl rfl) yt75_14 rfl rfl) yt75_15 rfl rfl)
theorem yc75_0 : block (columnOK true (flip 75) yv75 ws angular75) 0 1 = true := by decide +kernel
theorem yc75_1 : block (columnOK true (flip 75) yv75 ws angular75) 1 1 = true := by decide +kernel
theorem yc75_2 : block (columnOK true (flip 75) yv75 ws angular75) 2 1 = true := by decide +kernel
theorem yc75_3 : block (columnOK true (flip 75) yv75 ws angular75) 3 1 = true := by decide +kernel
theorem yc75_4 : block (columnOK true (flip 75) yv75 ws angular75) 4 1 = true := by decide +kernel
theorem yc75_5 : block (columnOK true (flip 75) yv75 ws angular75) 5 1 = true := by decide +kernel
theorem yc75_6 : block (columnOK true (flip 75) yv75 ws angular75) 6 1 = true := by decide +kernel
theorem yc75_7 : block (columnOK true (flip 75) yv75 ws angular75) 7 1 = true := by decide +kernel
theorem yc75_8 : block (columnOK true (flip 75) yv75 ws angular75) 8 1 = true := by decide +kernel
theorem yc75_9 : block (columnOK true (flip 75) yv75 ws angular75) 9 1 = true := by decide +kernel
theorem yc75_10 : block (columnOK true (flip 75) yv75 ws angular75) 10 1 = true := by decide +kernel
theorem yc75_11 : block (columnOK true (flip 75) yv75 ws angular75) 11 1 = true := by decide +kernel
theorem yc75_12 : block (columnOK true (flip 75) yv75 ws angular75) 12 1 = true := by decide +kernel
theorem yc75_13 : block (columnOK true (flip 75) yv75 ws angular75) 13 1 = true := by decide +kernel
theorem yc75_14 : block (columnOK true (flip 75) yv75 ws angular75) 14 1 = true := by decide +kernel
theorem yc75_15 : block (columnOK true (flip 75) yv75 ws angular75) 15 1 = true := by decide +kernel
theorem yc75_16 : block (columnOK true (flip 75) yv75 ws angular75) 16 1 = true := by decide +kernel
theorem yc75_17 : block (columnOK true (flip 75) yv75 ws angular75) 17 1 = true := by decide +kernel
theorem yc75_18 : block (columnOK true (flip 75) yv75 ws angular75) 18 1 = true := by decide +kernel
theorem yc75_19 : block (columnOK true (flip 75) yv75 ws angular75) 19 1 = true := by decide +kernel
theorem yc75_20 : block (columnOK true (flip 75) yv75 ws angular75) 20 1 = true := by decide +kernel
theorem yc75_21 : block (columnOK true (flip 75) yv75 ws angular75) 21 1 = true := by decide +kernel
theorem yc75_22 : block (columnOK true (flip 75) yv75 ws angular75) 22 1 = true := by decide +kernel
theorem yc75_23 : block (columnOK true (flip 75) yv75 ws angular75) 23 1 = true := by decide +kernel
theorem yc75_24 : block (columnOK true (flip 75) yv75 ws angular75) 24 1 = true := by decide +kernel
theorem yc75_25 : block (columnOK true (flip 75) yv75 ws angular75) 25 1 = true := by decide +kernel
theorem yc75_26 : block (columnOK true (flip 75) yv75 ws angular75) 26 1 = true := by decide +kernel
theorem yc75_27 : block (columnOK true (flip 75) yv75 ws angular75) 27 1 = true := by decide +kernel
theorem yc75_28 : block (columnOK true (flip 75) yv75 ws angular75) 28 1 = true := by decide +kernel
theorem yc75_29 : block (columnOK true (flip 75) yv75 ws angular75) 29 1 = true := by decide +kernel
theorem yc75_30 : block (columnOK true (flip 75) yv75 ws angular75) 30 1 = true := by decide +kernel
theorem yc75_31 : block (columnOK true (flip 75) yv75 ws angular75) 31 1 = true := by decide +kernel
theorem yc75_32 : block (columnOK true (flip 75) yv75 ws angular75) 32 1 = true := by decide +kernel
theorem yc75_33 : block (columnOK true (flip 75) yv75 ws angular75) 33 1 = true := by decide +kernel
theorem yc75_34 : block (columnOK true (flip 75) yv75 ws angular75) 34 1 = true := by decide +kernel
theorem yc75_35 : block (columnOK true (flip 75) yv75 ws angular75) 35 1 = true := by decide +kernel
theorem yc75_36 : block (columnOK true (flip 75) yv75 ws angular75) 36 1 = true := by decide +kernel
theorem yc75_37 : block (columnOK true (flip 75) yv75 ws angular75) 37 1 = true := by decide +kernel
theorem yc75_38 : block (columnOK true (flip 75) yv75 ws angular75) 38 1 = true := by decide +kernel
theorem yc75_39 : block (columnOK true (flip 75) yv75 ws angular75) 39 1 = true := by decide +kernel
theorem yc75_40 : block (columnOK true (flip 75) yv75 ws angular75) 40 1 = true := by decide +kernel
theorem yc75_41 : block (columnOK true (flip 75) yv75 ws angular75) 41 1 = true := by decide +kernel
theorem yc75_42 : block (columnOK true (flip 75) yv75 ws angular75) 42 1 = true := by decide +kernel
theorem yc75_43 : block (columnOK true (flip 75) yv75 ws angular75) 43 1 = true := by decide +kernel
theorem yc75_44 : block (columnOK true (flip 75) yv75 ws angular75) 44 1 = true := by decide +kernel
theorem yc75_45 : block (columnOK true (flip 75) yv75 ws angular75) 45 1 = true := by decide +kernel
theorem yc75_46 : block (columnOK true (flip 75) yv75 ws angular75) 46 1 = true := by decide +kernel
theorem yc75_47 : block (columnOK true (flip 75) yv75 ws angular75) 47 1 = true := by decide +kernel
theorem yc75_48 : block (columnOK true (flip 75) yv75 ws angular75) 48 1 = true := by decide +kernel
theorem yc75_49 : block (columnOK true (flip 75) yv75 ws angular75) 49 1 = true := by decide +kernel
theorem yc75_50 : block (columnOK true (flip 75) yv75 ws angular75) 50 1 = true := by decide +kernel
theorem yc75_51 : block (columnOK true (flip 75) yv75 ws angular75) 51 1 = true := by decide +kernel
theorem yc75_52 : block (columnOK true (flip 75) yv75 ws angular75) 52 1 = true := by decide +kernel
theorem yc75_53 : block (columnOK true (flip 75) yv75 ws angular75) 53 1 = true := by decide +kernel
theorem yc75_54 : block (columnOK true (flip 75) yv75 ws angular75) 54 1 = true := by decide +kernel
theorem yc75_55 : block (columnOK true (flip 75) yv75 ws angular75) 55 1 = true := by decide +kernel
theorem yc75_56 : block (columnOK true (flip 75) yv75 ws angular75) 56 1 = true := by decide +kernel
theorem yc75_57 : block (columnOK true (flip 75) yv75 ws angular75) 57 1 = true := by decide +kernel
theorem yc75_58 : block (columnOK true (flip 75) yv75 ws angular75) 58 1 = true := by decide +kernel
theorem yc75_59 : block (columnOK true (flip 75) yv75 ws angular75) 59 1 = true := by decide +kernel
theorem yc75_60 : block (columnOK true (flip 75) yv75 ws angular75) 60 1 = true := by decide +kernel
theorem yc75 : every (columnOK true (flip 75) yv75 ws angular75) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc75_0 yc75_1 rfl rfl) yc75_2 rfl rfl) yc75_3 rfl rfl) yc75_4 rfl rfl) yc75_5 rfl rfl) yc75_6 rfl rfl) yc75_7 rfl rfl) yc75_8 rfl rfl) yc75_9 rfl rfl) yc75_10 rfl rfl) yc75_11 rfl rfl) yc75_12 rfl rfl) yc75_13 rfl rfl) yc75_14 rfl rfl) yc75_15 rfl rfl) yc75_16 rfl rfl) yc75_17 rfl rfl) yc75_18 rfl rfl) yc75_19 rfl rfl) yc75_20 rfl rfl) yc75_21 rfl rfl) yc75_22 rfl rfl) yc75_23 rfl rfl) yc75_24 rfl rfl) yc75_25 rfl rfl) yc75_26 rfl rfl) yc75_27 rfl rfl) yc75_28 rfl rfl) yc75_29 rfl rfl) yc75_30 rfl rfl) yc75_31 rfl rfl) yc75_32 rfl rfl) yc75_33 rfl rfl) yc75_34 rfl rfl) yc75_35 rfl rfl) yc75_36 rfl rfl) yc75_37 rfl rfl) yc75_38 rfl rfl) yc75_39 rfl rfl) yc75_40 rfl rfl) yc75_41 rfl rfl) yc75_42 rfl rfl) yc75_43 rfl rfl) yc75_44 rfl rfl) yc75_45 rfl rfl) yc75_46 rfl rfl) yc75_47 rfl rfl) yc75_48 rfl rfl) yc75_49 rfl rfl) yc75_50 rfl rfl) yc75_51 rfl rfl) yc75_52 rfl rfl) yc75_53 rfl rfl) yc75_54 rfl rfl) yc75_55 rfl rfl) yc75_56 rfl rfl) yc75_57 rfl rfl) yc75_58 rfl rfl) yc75_59 rfl rfl) yc75_60 rfl rfl)
theorem yl75 : link 1026 true (flip 75) (read b75) yv75 ws angular75 = true :=
  linkFull yt75 yc75 (by decide +kernel)
theorem mid75 : intermediateOK angular75 = true := by decide +kernel
theorem yc172_0 : block (columnOK true (flip 172) yv75 ws angular172) 0 1 = true := by decide +kernel
theorem yc172_1 : block (columnOK true (flip 172) yv75 ws angular172) 1 1 = true := by decide +kernel
theorem yc172_2 : block (columnOK true (flip 172) yv75 ws angular172) 2 1 = true := by decide +kernel
theorem yc172_3 : block (columnOK true (flip 172) yv75 ws angular172) 3 1 = true := by decide +kernel
theorem yc172_4 : block (columnOK true (flip 172) yv75 ws angular172) 4 1 = true := by decide +kernel
theorem yc172_5 : block (columnOK true (flip 172) yv75 ws angular172) 5 1 = true := by decide +kernel
theorem yc172_6 : block (columnOK true (flip 172) yv75 ws angular172) 6 1 = true := by decide +kernel
theorem yc172_7 : block (columnOK true (flip 172) yv75 ws angular172) 7 1 = true := by decide +kernel
theorem yc172_8 : block (columnOK true (flip 172) yv75 ws angular172) 8 1 = true := by decide +kernel
theorem yc172_9 : block (columnOK true (flip 172) yv75 ws angular172) 9 1 = true := by decide +kernel
theorem yc172_10 : block (columnOK true (flip 172) yv75 ws angular172) 10 1 = true := by decide +kernel
theorem yc172_11 : block (columnOK true (flip 172) yv75 ws angular172) 11 1 = true := by decide +kernel
theorem yc172_12 : block (columnOK true (flip 172) yv75 ws angular172) 12 1 = true := by decide +kernel
theorem yc172_13 : block (columnOK true (flip 172) yv75 ws angular172) 13 1 = true := by decide +kernel
theorem yc172_14 : block (columnOK true (flip 172) yv75 ws angular172) 14 1 = true := by decide +kernel
theorem yc172_15 : block (columnOK true (flip 172) yv75 ws angular172) 15 1 = true := by decide +kernel
theorem yc172_16 : block (columnOK true (flip 172) yv75 ws angular172) 16 1 = true := by decide +kernel
theorem yc172_17 : block (columnOK true (flip 172) yv75 ws angular172) 17 1 = true := by decide +kernel
theorem yc172_18 : block (columnOK true (flip 172) yv75 ws angular172) 18 1 = true := by decide +kernel
theorem yc172_19 : block (columnOK true (flip 172) yv75 ws angular172) 19 1 = true := by decide +kernel
theorem yc172_20 : block (columnOK true (flip 172) yv75 ws angular172) 20 1 = true := by decide +kernel
theorem yc172_21 : block (columnOK true (flip 172) yv75 ws angular172) 21 1 = true := by decide +kernel
theorem yc172_22 : block (columnOK true (flip 172) yv75 ws angular172) 22 1 = true := by decide +kernel
theorem yc172_23 : block (columnOK true (flip 172) yv75 ws angular172) 23 1 = true := by decide +kernel
theorem yc172_24 : block (columnOK true (flip 172) yv75 ws angular172) 24 1 = true := by decide +kernel
theorem yc172_25 : block (columnOK true (flip 172) yv75 ws angular172) 25 1 = true := by decide +kernel
theorem yc172_26 : block (columnOK true (flip 172) yv75 ws angular172) 26 1 = true := by decide +kernel
theorem yc172_27 : block (columnOK true (flip 172) yv75 ws angular172) 27 1 = true := by decide +kernel
theorem yc172_28 : block (columnOK true (flip 172) yv75 ws angular172) 28 1 = true := by decide +kernel
theorem yc172_29 : block (columnOK true (flip 172) yv75 ws angular172) 29 1 = true := by decide +kernel
theorem yc172_30 : block (columnOK true (flip 172) yv75 ws angular172) 30 1 = true := by decide +kernel
theorem yc172_31 : block (columnOK true (flip 172) yv75 ws angular172) 31 1 = true := by decide +kernel
theorem yc172_32 : block (columnOK true (flip 172) yv75 ws angular172) 32 1 = true := by decide +kernel
theorem yc172_33 : block (columnOK true (flip 172) yv75 ws angular172) 33 1 = true := by decide +kernel
theorem yc172_34 : block (columnOK true (flip 172) yv75 ws angular172) 34 1 = true := by decide +kernel
theorem yc172_35 : block (columnOK true (flip 172) yv75 ws angular172) 35 1 = true := by decide +kernel
theorem yc172_36 : block (columnOK true (flip 172) yv75 ws angular172) 36 1 = true := by decide +kernel
theorem yc172_37 : block (columnOK true (flip 172) yv75 ws angular172) 37 1 = true := by decide +kernel
theorem yc172_38 : block (columnOK true (flip 172) yv75 ws angular172) 38 1 = true := by decide +kernel
theorem yc172_39 : block (columnOK true (flip 172) yv75 ws angular172) 39 1 = true := by decide +kernel
theorem yc172_40 : block (columnOK true (flip 172) yv75 ws angular172) 40 1 = true := by decide +kernel
theorem yc172_41 : block (columnOK true (flip 172) yv75 ws angular172) 41 1 = true := by decide +kernel
theorem yc172_42 : block (columnOK true (flip 172) yv75 ws angular172) 42 1 = true := by decide +kernel
theorem yc172_43 : block (columnOK true (flip 172) yv75 ws angular172) 43 1 = true := by decide +kernel
theorem yc172_44 : block (columnOK true (flip 172) yv75 ws angular172) 44 1 = true := by decide +kernel
theorem yc172_45 : block (columnOK true (flip 172) yv75 ws angular172) 45 1 = true := by decide +kernel
theorem yc172_46 : block (columnOK true (flip 172) yv75 ws angular172) 46 1 = true := by decide +kernel
theorem yc172_47 : block (columnOK true (flip 172) yv75 ws angular172) 47 1 = true := by decide +kernel
theorem yc172_48 : block (columnOK true (flip 172) yv75 ws angular172) 48 1 = true := by decide +kernel
theorem yc172_49 : block (columnOK true (flip 172) yv75 ws angular172) 49 1 = true := by decide +kernel
theorem yc172_50 : block (columnOK true (flip 172) yv75 ws angular172) 50 1 = true := by decide +kernel
theorem yc172_51 : block (columnOK true (flip 172) yv75 ws angular172) 51 1 = true := by decide +kernel
theorem yc172_52 : block (columnOK true (flip 172) yv75 ws angular172) 52 1 = true := by decide +kernel
theorem yc172_53 : block (columnOK true (flip 172) yv75 ws angular172) 53 1 = true := by decide +kernel
theorem yc172_54 : block (columnOK true (flip 172) yv75 ws angular172) 54 1 = true := by decide +kernel
theorem yc172_55 : block (columnOK true (flip 172) yv75 ws angular172) 55 1 = true := by decide +kernel
theorem yc172_56 : block (columnOK true (flip 172) yv75 ws angular172) 56 1 = true := by decide +kernel
theorem yc172_57 : block (columnOK true (flip 172) yv75 ws angular172) 57 1 = true := by decide +kernel
theorem yc172_58 : block (columnOK true (flip 172) yv75 ws angular172) 58 1 = true := by decide +kernel
theorem yc172_59 : block (columnOK true (flip 172) yv75 ws angular172) 59 1 = true := by decide +kernel
theorem yc172_60 : block (columnOK true (flip 172) yv75 ws angular172) 60 1 = true := by decide +kernel
theorem yc172 : every (columnOK true (flip 172) yv75 ws angular172) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc172_0 yc172_1 rfl rfl) yc172_2 rfl rfl) yc172_3 rfl rfl) yc172_4 rfl rfl) yc172_5 rfl rfl) yc172_6 rfl rfl) yc172_7 rfl rfl) yc172_8 rfl rfl) yc172_9 rfl rfl) yc172_10 rfl rfl) yc172_11 rfl rfl) yc172_12 rfl rfl) yc172_13 rfl rfl) yc172_14 rfl rfl) yc172_15 rfl rfl) yc172_16 rfl rfl) yc172_17 rfl rfl) yc172_18 rfl rfl) yc172_19 rfl rfl) yc172_20 rfl rfl) yc172_21 rfl rfl) yc172_22 rfl rfl) yc172_23 rfl rfl) yc172_24 rfl rfl) yc172_25 rfl rfl) yc172_26 rfl rfl) yc172_27 rfl rfl) yc172_28 rfl rfl) yc172_29 rfl rfl) yc172_30 rfl rfl) yc172_31 rfl rfl) yc172_32 rfl rfl) yc172_33 rfl rfl) yc172_34 rfl rfl) yc172_35 rfl rfl) yc172_36 rfl rfl) yc172_37 rfl rfl) yc172_38 rfl rfl) yc172_39 rfl rfl) yc172_40 rfl rfl) yc172_41 rfl rfl) yc172_42 rfl rfl) yc172_43 rfl rfl) yc172_44 rfl rfl) yc172_45 rfl rfl) yc172_46 rfl rfl) yc172_47 rfl rfl) yc172_48 rfl rfl) yc172_49 rfl rfl) yc172_50 rfl rfl) yc172_51 rfl rfl) yc172_52 rfl rfl) yc172_53 rfl rfl) yc172_54 rfl rfl) yc172_55 rfl rfl) yc172_56 rfl rfl) yc172_57 rfl rfl) yc172_58 rfl rfl) yc172_59 rfl rfl) yc172_60 rfl rfl)
theorem yl172 : link 1026 true (flip 172) (read b75) yv75 ws angular172 = true :=
  linkFull yt75 yc172 (by decide +kernel)
theorem mid172 : intermediateOK angular172 = true := by decide +kernel
