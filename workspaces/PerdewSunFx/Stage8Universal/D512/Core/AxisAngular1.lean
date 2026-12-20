import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a1 : Data := yReal 1
def b1 : Data := yImag 1
theorem yr1_0 : block (angChecks 1 a1 b1) 0 34 = true := angBlock_to_block 1 a1 b1 0 34 (by decide +kernel)
theorem yr1_1 : block (angChecks 1 a1 b1) 34 34 = true := angBlock_to_block 1 a1 b1 34 34 (by decide +kernel)
theorem yr1_2 : block (angChecks 1 a1 b1) 68 34 = true := angBlock_to_block 1 a1 b1 68 34 (by decide +kernel)
theorem yr1_3 : block (angChecks 1 a1 b1) 102 34 = true := angBlock_to_block 1 a1 b1 102 34 (by decide +kernel)
theorem yr1_4 : block (angChecks 1 a1 b1) 136 34 = true := angBlock_to_block 1 a1 b1 136 34 (by decide +kernel)
theorem yr1_5 : block (angChecks 1 a1 b1) 170 34 = true := angBlock_to_block 1 a1 b1 170 34 (by decide +kernel)
theorem yr1_6 : block (angChecks 1 a1 b1) 204 34 = true := angBlock_to_block 1 a1 b1 204 34 (by decide +kernel)
theorem yr1_7 : block (angChecks 1 a1 b1) 238 34 = true := angBlock_to_block 1 a1 b1 238 34 (by decide +kernel)
theorem yr1_8 : block (angChecks 1 a1 b1) 272 34 = true := angBlock_to_block 1 a1 b1 272 34 (by decide +kernel)
theorem yr1_9 : block (angChecks 1 a1 b1) 306 34 = true := angBlock_to_block 1 a1 b1 306 34 (by decide +kernel)
theorem yr1_10 : block (angChecks 1 a1 b1) 340 34 = true := angBlock_to_block 1 a1 b1 340 34 (by decide +kernel)
theorem yr1_11 : block (angChecks 1 a1 b1) 374 34 = true := angBlock_to_block 1 a1 b1 374 34 (by decide +kernel)
theorem yr1_12 : block (angChecks 1 a1 b1) 408 34 = true := angBlock_to_block 1 a1 b1 408 34 (by decide +kernel)
theorem yr1_13 : block (angChecks 1 a1 b1) 442 34 = true := angBlock_to_block 1 a1 b1 442 34 (by decide +kernel)
theorem yr1_14 : block (angChecks 1 a1 b1) 476 34 = true := angBlock_to_block 1 a1 b1 476 34 (by decide +kernel)
theorem yr1_15 : block (angChecks 1 a1 b1) 510 34 = true := angBlock_to_block 1 a1 b1 510 34 (by decide +kernel)
theorem yr1_16 : block (angChecks 1 a1 b1) 544 34 = true := angBlock_to_block 1 a1 b1 544 34 (by decide +kernel)
theorem yr1_17 : block (angChecks 1 a1 b1) 578 34 = true := angBlock_to_block 1 a1 b1 578 34 (by decide +kernel)
theorem yr1_18 : block (angChecks 1 a1 b1) 612 34 = true := angBlock_to_block 1 a1 b1 612 34 (by decide +kernel)
theorem yr1_19 : block (angChecks 1 a1 b1) 646 34 = true := angBlock_to_block 1 a1 b1 646 34 (by decide +kernel)
theorem yr1_20 : block (angChecks 1 a1 b1) 680 34 = true := angBlock_to_block 1 a1 b1 680 34 (by decide +kernel)
theorem yr1_21 : block (angChecks 1 a1 b1) 714 34 = true := angBlock_to_block 1 a1 b1 714 34 (by decide +kernel)
theorem yr1_22 : block (angChecks 1 a1 b1) 748 34 = true := angBlock_to_block 1 a1 b1 748 34 (by decide +kernel)
theorem yr1_23 : block (angChecks 1 a1 b1) 782 34 = true := angBlock_to_block 1 a1 b1 782 34 (by decide +kernel)
theorem yr1_24 : block (angChecks 1 a1 b1) 816 34 = true := angBlock_to_block 1 a1 b1 816 34 (by decide +kernel)
theorem yr1_25 : block (angChecks 1 a1 b1) 850 34 = true := angBlock_to_block 1 a1 b1 850 34 (by decide +kernel)
theorem yr1_26 : block (angChecks 1 a1 b1) 884 34 = true := angBlock_to_block 1 a1 b1 884 34 (by decide +kernel)
theorem yr1_27 : block (angChecks 1 a1 b1) 918 34 = true := angBlock_to_block 1 a1 b1 918 34 (by decide +kernel)
theorem yr1_28 : block (angChecks 1 a1 b1) 952 34 = true := angBlock_to_block 1 a1 b1 952 34 (by decide +kernel)
theorem yr1_29 : block (angChecks 1 a1 b1) 986 34 = true := angBlock_to_block 1 a1 b1 986 34 (by decide +kernel)
theorem yr1_30 : block (angChecks 1 a1 b1) 1020 6 = true := angBlock_to_block 1 a1 b1 1020 6 (by decide +kernel)
theorem yr1 : angularOK (ycell 1) (read a1) (read b1) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr1_0 yr1_1 rfl rfl) yr1_2 rfl rfl) yr1_3 rfl rfl) yr1_4 rfl rfl) yr1_5 rfl rfl) yr1_6 rfl rfl) yr1_7 rfl rfl) yr1_8 rfl rfl) yr1_9 rfl rfl) yr1_10 rfl rfl) yr1_11 rfl rfl) yr1_12 rfl rfl) yr1_13 rfl rfl) yr1_14 rfl rfl) yr1_15 rfl rfl) yr1_16 rfl rfl) yr1_17 rfl rfl) yr1_18 rfl rfl) yr1_19 rfl rfl) yr1_20 rfl rfl) yr1_21 rfl rfl) yr1_22 rfl rfl) yr1_23 rfl rfl) yr1_24 rfl rfl) yr1_25 rfl rfl) yr1_26 rfl rfl) yr1_27 rfl rfl) yr1_28 rfl rfl) yr1_29 rfl rfl) yr1_30 rfl rfl) (by decide +kernel)

def yv1 : PackedRows := yPacked 1
theorem yt1_0 : block (taylorOK (read b1) yv1) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 0 65 (by decide +kernel)
theorem yt1_1 : block (taylorOK (read b1) yv1) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 65 65 (by decide +kernel)
theorem yt1_2 : block (taylorOK (read b1) yv1) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 130 65 (by decide +kernel)
theorem yt1_3 : block (taylorOK (read b1) yv1) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 195 65 (by decide +kernel)
theorem yt1_4 : block (taylorOK (read b1) yv1) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 260 65 (by decide +kernel)
theorem yt1_5 : block (taylorOK (read b1) yv1) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 325 65 (by decide +kernel)
theorem yt1_6 : block (taylorOK (read b1) yv1) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 390 65 (by decide +kernel)
theorem yt1_7 : block (taylorOK (read b1) yv1) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 455 65 (by decide +kernel)
theorem yt1_8 : block (taylorOK (read b1) yv1) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 520 65 (by decide +kernel)
theorem yt1_9 : block (taylorOK (read b1) yv1) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 585 65 (by decide +kernel)
theorem yt1_10 : block (taylorOK (read b1) yv1) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 650 65 (by decide +kernel)
theorem yt1_11 : block (taylorOK (read b1) yv1) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 715 65 (by decide +kernel)
theorem yt1_12 : block (taylorOK (read b1) yv1) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 780 65 (by decide +kernel)
theorem yt1_13 : block (taylorOK (read b1) yv1) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 845 65 (by decide +kernel)
theorem yt1_14 : block (taylorOK (read b1) yv1) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 910 65 (by decide +kernel)
theorem yt1_15 : block (taylorOK (read b1) yv1) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b1 yv1 975 51 (by decide +kernel)
theorem yt1 : every (taylorOK (read b1) yv1) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt1_0 yt1_1 rfl rfl) yt1_2 rfl rfl) yt1_3 rfl rfl) yt1_4 rfl rfl) yt1_5 rfl rfl) yt1_6 rfl rfl) yt1_7 rfl rfl) yt1_8 rfl rfl) yt1_9 rfl rfl) yt1_10 rfl rfl) yt1_11 rfl rfl) yt1_12 rfl rfl) yt1_13 rfl rfl) yt1_14 rfl rfl) yt1_15 rfl rfl)
theorem yc1_0 : block (columnOK true (flip 1) yv1 ws angular1) 0 1 = true := by decide +kernel
theorem yc1_1 : block (columnOK true (flip 1) yv1 ws angular1) 1 1 = true := by decide +kernel
theorem yc1_2 : block (columnOK true (flip 1) yv1 ws angular1) 2 1 = true := by decide +kernel
theorem yc1_3 : block (columnOK true (flip 1) yv1 ws angular1) 3 1 = true := by decide +kernel
theorem yc1_4 : block (columnOK true (flip 1) yv1 ws angular1) 4 1 = true := by decide +kernel
theorem yc1_5 : block (columnOK true (flip 1) yv1 ws angular1) 5 1 = true := by decide +kernel
theorem yc1_6 : block (columnOK true (flip 1) yv1 ws angular1) 6 1 = true := by decide +kernel
theorem yc1_7 : block (columnOK true (flip 1) yv1 ws angular1) 7 1 = true := by decide +kernel
theorem yc1_8 : block (columnOK true (flip 1) yv1 ws angular1) 8 1 = true := by decide +kernel
theorem yc1_9 : block (columnOK true (flip 1) yv1 ws angular1) 9 1 = true := by decide +kernel
theorem yc1_10 : block (columnOK true (flip 1) yv1 ws angular1) 10 1 = true := by decide +kernel
theorem yc1_11 : block (columnOK true (flip 1) yv1 ws angular1) 11 1 = true := by decide +kernel
theorem yc1_12 : block (columnOK true (flip 1) yv1 ws angular1) 12 1 = true := by decide +kernel
theorem yc1_13 : block (columnOK true (flip 1) yv1 ws angular1) 13 1 = true := by decide +kernel
theorem yc1_14 : block (columnOK true (flip 1) yv1 ws angular1) 14 1 = true := by decide +kernel
theorem yc1_15 : block (columnOK true (flip 1) yv1 ws angular1) 15 1 = true := by decide +kernel
theorem yc1_16 : block (columnOK true (flip 1) yv1 ws angular1) 16 1 = true := by decide +kernel
theorem yc1_17 : block (columnOK true (flip 1) yv1 ws angular1) 17 1 = true := by decide +kernel
theorem yc1_18 : block (columnOK true (flip 1) yv1 ws angular1) 18 1 = true := by decide +kernel
theorem yc1_19 : block (columnOK true (flip 1) yv1 ws angular1) 19 1 = true := by decide +kernel
theorem yc1_20 : block (columnOK true (flip 1) yv1 ws angular1) 20 1 = true := by decide +kernel
theorem yc1_21 : block (columnOK true (flip 1) yv1 ws angular1) 21 1 = true := by decide +kernel
theorem yc1_22 : block (columnOK true (flip 1) yv1 ws angular1) 22 1 = true := by decide +kernel
theorem yc1_23 : block (columnOK true (flip 1) yv1 ws angular1) 23 1 = true := by decide +kernel
theorem yc1_24 : block (columnOK true (flip 1) yv1 ws angular1) 24 1 = true := by decide +kernel
theorem yc1_25 : block (columnOK true (flip 1) yv1 ws angular1) 25 1 = true := by decide +kernel
theorem yc1_26 : block (columnOK true (flip 1) yv1 ws angular1) 26 1 = true := by decide +kernel
theorem yc1_27 : block (columnOK true (flip 1) yv1 ws angular1) 27 1 = true := by decide +kernel
theorem yc1_28 : block (columnOK true (flip 1) yv1 ws angular1) 28 1 = true := by decide +kernel
theorem yc1_29 : block (columnOK true (flip 1) yv1 ws angular1) 29 1 = true := by decide +kernel
theorem yc1_30 : block (columnOK true (flip 1) yv1 ws angular1) 30 1 = true := by decide +kernel
theorem yc1_31 : block (columnOK true (flip 1) yv1 ws angular1) 31 1 = true := by decide +kernel
theorem yc1_32 : block (columnOK true (flip 1) yv1 ws angular1) 32 1 = true := by decide +kernel
theorem yc1_33 : block (columnOK true (flip 1) yv1 ws angular1) 33 1 = true := by decide +kernel
theorem yc1_34 : block (columnOK true (flip 1) yv1 ws angular1) 34 1 = true := by decide +kernel
theorem yc1_35 : block (columnOK true (flip 1) yv1 ws angular1) 35 1 = true := by decide +kernel
theorem yc1_36 : block (columnOK true (flip 1) yv1 ws angular1) 36 1 = true := by decide +kernel
theorem yc1_37 : block (columnOK true (flip 1) yv1 ws angular1) 37 1 = true := by decide +kernel
theorem yc1_38 : block (columnOK true (flip 1) yv1 ws angular1) 38 1 = true := by decide +kernel
theorem yc1_39 : block (columnOK true (flip 1) yv1 ws angular1) 39 1 = true := by decide +kernel
theorem yc1_40 : block (columnOK true (flip 1) yv1 ws angular1) 40 1 = true := by decide +kernel
theorem yc1_41 : block (columnOK true (flip 1) yv1 ws angular1) 41 1 = true := by decide +kernel
theorem yc1_42 : block (columnOK true (flip 1) yv1 ws angular1) 42 1 = true := by decide +kernel
theorem yc1_43 : block (columnOK true (flip 1) yv1 ws angular1) 43 1 = true := by decide +kernel
theorem yc1_44 : block (columnOK true (flip 1) yv1 ws angular1) 44 1 = true := by decide +kernel
theorem yc1_45 : block (columnOK true (flip 1) yv1 ws angular1) 45 1 = true := by decide +kernel
theorem yc1_46 : block (columnOK true (flip 1) yv1 ws angular1) 46 1 = true := by decide +kernel
theorem yc1_47 : block (columnOK true (flip 1) yv1 ws angular1) 47 1 = true := by decide +kernel
theorem yc1_48 : block (columnOK true (flip 1) yv1 ws angular1) 48 1 = true := by decide +kernel
theorem yc1_49 : block (columnOK true (flip 1) yv1 ws angular1) 49 1 = true := by decide +kernel
theorem yc1_50 : block (columnOK true (flip 1) yv1 ws angular1) 50 1 = true := by decide +kernel
theorem yc1_51 : block (columnOK true (flip 1) yv1 ws angular1) 51 1 = true := by decide +kernel
theorem yc1_52 : block (columnOK true (flip 1) yv1 ws angular1) 52 1 = true := by decide +kernel
theorem yc1_53 : block (columnOK true (flip 1) yv1 ws angular1) 53 1 = true := by decide +kernel
theorem yc1_54 : block (columnOK true (flip 1) yv1 ws angular1) 54 1 = true := by decide +kernel
theorem yc1_55 : block (columnOK true (flip 1) yv1 ws angular1) 55 1 = true := by decide +kernel
theorem yc1_56 : block (columnOK true (flip 1) yv1 ws angular1) 56 1 = true := by decide +kernel
theorem yc1_57 : block (columnOK true (flip 1) yv1 ws angular1) 57 1 = true := by decide +kernel
theorem yc1_58 : block (columnOK true (flip 1) yv1 ws angular1) 58 1 = true := by decide +kernel
theorem yc1_59 : block (columnOK true (flip 1) yv1 ws angular1) 59 1 = true := by decide +kernel
theorem yc1_60 : block (columnOK true (flip 1) yv1 ws angular1) 60 1 = true := by decide +kernel
theorem yc1 : every (columnOK true (flip 1) yv1 ws angular1) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc1_0 yc1_1 rfl rfl) yc1_2 rfl rfl) yc1_3 rfl rfl) yc1_4 rfl rfl) yc1_5 rfl rfl) yc1_6 rfl rfl) yc1_7 rfl rfl) yc1_8 rfl rfl) yc1_9 rfl rfl) yc1_10 rfl rfl) yc1_11 rfl rfl) yc1_12 rfl rfl) yc1_13 rfl rfl) yc1_14 rfl rfl) yc1_15 rfl rfl) yc1_16 rfl rfl) yc1_17 rfl rfl) yc1_18 rfl rfl) yc1_19 rfl rfl) yc1_20 rfl rfl) yc1_21 rfl rfl) yc1_22 rfl rfl) yc1_23 rfl rfl) yc1_24 rfl rfl) yc1_25 rfl rfl) yc1_26 rfl rfl) yc1_27 rfl rfl) yc1_28 rfl rfl) yc1_29 rfl rfl) yc1_30 rfl rfl) yc1_31 rfl rfl) yc1_32 rfl rfl) yc1_33 rfl rfl) yc1_34 rfl rfl) yc1_35 rfl rfl) yc1_36 rfl rfl) yc1_37 rfl rfl) yc1_38 rfl rfl) yc1_39 rfl rfl) yc1_40 rfl rfl) yc1_41 rfl rfl) yc1_42 rfl rfl) yc1_43 rfl rfl) yc1_44 rfl rfl) yc1_45 rfl rfl) yc1_46 rfl rfl) yc1_47 rfl rfl) yc1_48 rfl rfl) yc1_49 rfl rfl) yc1_50 rfl rfl) yc1_51 rfl rfl) yc1_52 rfl rfl) yc1_53 rfl rfl) yc1_54 rfl rfl) yc1_55 rfl rfl) yc1_56 rfl rfl) yc1_57 rfl rfl) yc1_58 rfl rfl) yc1_59 rfl rfl) yc1_60 rfl rfl)
theorem yl1 : link 1026 true (flip 1) (read b1) yv1 ws angular1 = true :=
  linkFull yt1 yc1 (by decide +kernel)
theorem mid1 : intermediateOK angular1 = true := by decide +kernel
theorem yc98_0 : block (columnOK true (flip 98) yv1 ws angular98) 0 1 = true := by decide +kernel
theorem yc98_1 : block (columnOK true (flip 98) yv1 ws angular98) 1 1 = true := by decide +kernel
theorem yc98_2 : block (columnOK true (flip 98) yv1 ws angular98) 2 1 = true := by decide +kernel
theorem yc98_3 : block (columnOK true (flip 98) yv1 ws angular98) 3 1 = true := by decide +kernel
theorem yc98_4 : block (columnOK true (flip 98) yv1 ws angular98) 4 1 = true := by decide +kernel
theorem yc98_5 : block (columnOK true (flip 98) yv1 ws angular98) 5 1 = true := by decide +kernel
theorem yc98_6 : block (columnOK true (flip 98) yv1 ws angular98) 6 1 = true := by decide +kernel
theorem yc98_7 : block (columnOK true (flip 98) yv1 ws angular98) 7 1 = true := by decide +kernel
theorem yc98_8 : block (columnOK true (flip 98) yv1 ws angular98) 8 1 = true := by decide +kernel
theorem yc98_9 : block (columnOK true (flip 98) yv1 ws angular98) 9 1 = true := by decide +kernel
theorem yc98_10 : block (columnOK true (flip 98) yv1 ws angular98) 10 1 = true := by decide +kernel
theorem yc98_11 : block (columnOK true (flip 98) yv1 ws angular98) 11 1 = true := by decide +kernel
theorem yc98_12 : block (columnOK true (flip 98) yv1 ws angular98) 12 1 = true := by decide +kernel
theorem yc98_13 : block (columnOK true (flip 98) yv1 ws angular98) 13 1 = true := by decide +kernel
theorem yc98_14 : block (columnOK true (flip 98) yv1 ws angular98) 14 1 = true := by decide +kernel
theorem yc98_15 : block (columnOK true (flip 98) yv1 ws angular98) 15 1 = true := by decide +kernel
theorem yc98_16 : block (columnOK true (flip 98) yv1 ws angular98) 16 1 = true := by decide +kernel
theorem yc98_17 : block (columnOK true (flip 98) yv1 ws angular98) 17 1 = true := by decide +kernel
theorem yc98_18 : block (columnOK true (flip 98) yv1 ws angular98) 18 1 = true := by decide +kernel
theorem yc98_19 : block (columnOK true (flip 98) yv1 ws angular98) 19 1 = true := by decide +kernel
theorem yc98_20 : block (columnOK true (flip 98) yv1 ws angular98) 20 1 = true := by decide +kernel
theorem yc98_21 : block (columnOK true (flip 98) yv1 ws angular98) 21 1 = true := by decide +kernel
theorem yc98_22 : block (columnOK true (flip 98) yv1 ws angular98) 22 1 = true := by decide +kernel
theorem yc98_23 : block (columnOK true (flip 98) yv1 ws angular98) 23 1 = true := by decide +kernel
theorem yc98_24 : block (columnOK true (flip 98) yv1 ws angular98) 24 1 = true := by decide +kernel
theorem yc98_25 : block (columnOK true (flip 98) yv1 ws angular98) 25 1 = true := by decide +kernel
theorem yc98_26 : block (columnOK true (flip 98) yv1 ws angular98) 26 1 = true := by decide +kernel
theorem yc98_27 : block (columnOK true (flip 98) yv1 ws angular98) 27 1 = true := by decide +kernel
theorem yc98_28 : block (columnOK true (flip 98) yv1 ws angular98) 28 1 = true := by decide +kernel
theorem yc98_29 : block (columnOK true (flip 98) yv1 ws angular98) 29 1 = true := by decide +kernel
theorem yc98_30 : block (columnOK true (flip 98) yv1 ws angular98) 30 1 = true := by decide +kernel
theorem yc98_31 : block (columnOK true (flip 98) yv1 ws angular98) 31 1 = true := by decide +kernel
theorem yc98_32 : block (columnOK true (flip 98) yv1 ws angular98) 32 1 = true := by decide +kernel
theorem yc98_33 : block (columnOK true (flip 98) yv1 ws angular98) 33 1 = true := by decide +kernel
theorem yc98_34 : block (columnOK true (flip 98) yv1 ws angular98) 34 1 = true := by decide +kernel
theorem yc98_35 : block (columnOK true (flip 98) yv1 ws angular98) 35 1 = true := by decide +kernel
theorem yc98_36 : block (columnOK true (flip 98) yv1 ws angular98) 36 1 = true := by decide +kernel
theorem yc98_37 : block (columnOK true (flip 98) yv1 ws angular98) 37 1 = true := by decide +kernel
theorem yc98_38 : block (columnOK true (flip 98) yv1 ws angular98) 38 1 = true := by decide +kernel
theorem yc98_39 : block (columnOK true (flip 98) yv1 ws angular98) 39 1 = true := by decide +kernel
theorem yc98_40 : block (columnOK true (flip 98) yv1 ws angular98) 40 1 = true := by decide +kernel
theorem yc98_41 : block (columnOK true (flip 98) yv1 ws angular98) 41 1 = true := by decide +kernel
theorem yc98_42 : block (columnOK true (flip 98) yv1 ws angular98) 42 1 = true := by decide +kernel
theorem yc98_43 : block (columnOK true (flip 98) yv1 ws angular98) 43 1 = true := by decide +kernel
theorem yc98_44 : block (columnOK true (flip 98) yv1 ws angular98) 44 1 = true := by decide +kernel
theorem yc98_45 : block (columnOK true (flip 98) yv1 ws angular98) 45 1 = true := by decide +kernel
theorem yc98_46 : block (columnOK true (flip 98) yv1 ws angular98) 46 1 = true := by decide +kernel
theorem yc98_47 : block (columnOK true (flip 98) yv1 ws angular98) 47 1 = true := by decide +kernel
theorem yc98_48 : block (columnOK true (flip 98) yv1 ws angular98) 48 1 = true := by decide +kernel
theorem yc98_49 : block (columnOK true (flip 98) yv1 ws angular98) 49 1 = true := by decide +kernel
theorem yc98_50 : block (columnOK true (flip 98) yv1 ws angular98) 50 1 = true := by decide +kernel
theorem yc98_51 : block (columnOK true (flip 98) yv1 ws angular98) 51 1 = true := by decide +kernel
theorem yc98_52 : block (columnOK true (flip 98) yv1 ws angular98) 52 1 = true := by decide +kernel
theorem yc98_53 : block (columnOK true (flip 98) yv1 ws angular98) 53 1 = true := by decide +kernel
theorem yc98_54 : block (columnOK true (flip 98) yv1 ws angular98) 54 1 = true := by decide +kernel
theorem yc98_55 : block (columnOK true (flip 98) yv1 ws angular98) 55 1 = true := by decide +kernel
theorem yc98_56 : block (columnOK true (flip 98) yv1 ws angular98) 56 1 = true := by decide +kernel
theorem yc98_57 : block (columnOK true (flip 98) yv1 ws angular98) 57 1 = true := by decide +kernel
theorem yc98_58 : block (columnOK true (flip 98) yv1 ws angular98) 58 1 = true := by decide +kernel
theorem yc98_59 : block (columnOK true (flip 98) yv1 ws angular98) 59 1 = true := by decide +kernel
theorem yc98_60 : block (columnOK true (flip 98) yv1 ws angular98) 60 1 = true := by decide +kernel
theorem yc98 : every (columnOK true (flip 98) yv1 ws angular98) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc98_0 yc98_1 rfl rfl) yc98_2 rfl rfl) yc98_3 rfl rfl) yc98_4 rfl rfl) yc98_5 rfl rfl) yc98_6 rfl rfl) yc98_7 rfl rfl) yc98_8 rfl rfl) yc98_9 rfl rfl) yc98_10 rfl rfl) yc98_11 rfl rfl) yc98_12 rfl rfl) yc98_13 rfl rfl) yc98_14 rfl rfl) yc98_15 rfl rfl) yc98_16 rfl rfl) yc98_17 rfl rfl) yc98_18 rfl rfl) yc98_19 rfl rfl) yc98_20 rfl rfl) yc98_21 rfl rfl) yc98_22 rfl rfl) yc98_23 rfl rfl) yc98_24 rfl rfl) yc98_25 rfl rfl) yc98_26 rfl rfl) yc98_27 rfl rfl) yc98_28 rfl rfl) yc98_29 rfl rfl) yc98_30 rfl rfl) yc98_31 rfl rfl) yc98_32 rfl rfl) yc98_33 rfl rfl) yc98_34 rfl rfl) yc98_35 rfl rfl) yc98_36 rfl rfl) yc98_37 rfl rfl) yc98_38 rfl rfl) yc98_39 rfl rfl) yc98_40 rfl rfl) yc98_41 rfl rfl) yc98_42 rfl rfl) yc98_43 rfl rfl) yc98_44 rfl rfl) yc98_45 rfl rfl) yc98_46 rfl rfl) yc98_47 rfl rfl) yc98_48 rfl rfl) yc98_49 rfl rfl) yc98_50 rfl rfl) yc98_51 rfl rfl) yc98_52 rfl rfl) yc98_53 rfl rfl) yc98_54 rfl rfl) yc98_55 rfl rfl) yc98_56 rfl rfl) yc98_57 rfl rfl) yc98_58 rfl rfl) yc98_59 rfl rfl) yc98_60 rfl rfl)
theorem yl98 : link 1026 true (flip 98) (read b1) yv1 ws angular98 = true :=
  linkFull yt1 yc98 (by decide +kernel)
theorem mid98 : intermediateOK angular98 = true := by decide +kernel
