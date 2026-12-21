import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a46 : Data := yReal 46
def b46 : Data := yImag 46
theorem yr46_0 : block (angChecks 46 a46 b46) 0 34 = true := angBlock_to_block 46 a46 b46 0 34 (by decide +kernel)
theorem yr46_1 : block (angChecks 46 a46 b46) 34 34 = true := angBlock_to_block 46 a46 b46 34 34 (by decide +kernel)
theorem yr46_2 : block (angChecks 46 a46 b46) 68 34 = true := angBlock_to_block 46 a46 b46 68 34 (by decide +kernel)
theorem yr46_3 : block (angChecks 46 a46 b46) 102 34 = true := angBlock_to_block 46 a46 b46 102 34 (by decide +kernel)
theorem yr46_4 : block (angChecks 46 a46 b46) 136 34 = true := angBlock_to_block 46 a46 b46 136 34 (by decide +kernel)
theorem yr46_5 : block (angChecks 46 a46 b46) 170 34 = true := angBlock_to_block 46 a46 b46 170 34 (by decide +kernel)
theorem yr46_6 : block (angChecks 46 a46 b46) 204 34 = true := angBlock_to_block 46 a46 b46 204 34 (by decide +kernel)
theorem yr46_7 : block (angChecks 46 a46 b46) 238 34 = true := angBlock_to_block 46 a46 b46 238 34 (by decide +kernel)
theorem yr46_8 : block (angChecks 46 a46 b46) 272 34 = true := angBlock_to_block 46 a46 b46 272 34 (by decide +kernel)
theorem yr46_9 : block (angChecks 46 a46 b46) 306 34 = true := angBlock_to_block 46 a46 b46 306 34 (by decide +kernel)
theorem yr46_10 : block (angChecks 46 a46 b46) 340 34 = true := angBlock_to_block 46 a46 b46 340 34 (by decide +kernel)
theorem yr46_11 : block (angChecks 46 a46 b46) 374 34 = true := angBlock_to_block 46 a46 b46 374 34 (by decide +kernel)
theorem yr46_12 : block (angChecks 46 a46 b46) 408 34 = true := angBlock_to_block 46 a46 b46 408 34 (by decide +kernel)
theorem yr46_13 : block (angChecks 46 a46 b46) 442 34 = true := angBlock_to_block 46 a46 b46 442 34 (by decide +kernel)
theorem yr46_14 : block (angChecks 46 a46 b46) 476 34 = true := angBlock_to_block 46 a46 b46 476 34 (by decide +kernel)
theorem yr46_15 : block (angChecks 46 a46 b46) 510 34 = true := angBlock_to_block 46 a46 b46 510 34 (by decide +kernel)
theorem yr46_16 : block (angChecks 46 a46 b46) 544 34 = true := angBlock_to_block 46 a46 b46 544 34 (by decide +kernel)
theorem yr46_17 : block (angChecks 46 a46 b46) 578 34 = true := angBlock_to_block 46 a46 b46 578 34 (by decide +kernel)
theorem yr46_18 : block (angChecks 46 a46 b46) 612 34 = true := angBlock_to_block 46 a46 b46 612 34 (by decide +kernel)
theorem yr46_19 : block (angChecks 46 a46 b46) 646 34 = true := angBlock_to_block 46 a46 b46 646 34 (by decide +kernel)
theorem yr46_20 : block (angChecks 46 a46 b46) 680 34 = true := angBlock_to_block 46 a46 b46 680 34 (by decide +kernel)
theorem yr46_21 : block (angChecks 46 a46 b46) 714 34 = true := angBlock_to_block 46 a46 b46 714 34 (by decide +kernel)
theorem yr46_22 : block (angChecks 46 a46 b46) 748 34 = true := angBlock_to_block 46 a46 b46 748 34 (by decide +kernel)
theorem yr46_23 : block (angChecks 46 a46 b46) 782 34 = true := angBlock_to_block 46 a46 b46 782 34 (by decide +kernel)
theorem yr46_24 : block (angChecks 46 a46 b46) 816 34 = true := angBlock_to_block 46 a46 b46 816 34 (by decide +kernel)
theorem yr46_25 : block (angChecks 46 a46 b46) 850 34 = true := angBlock_to_block 46 a46 b46 850 34 (by decide +kernel)
theorem yr46_26 : block (angChecks 46 a46 b46) 884 34 = true := angBlock_to_block 46 a46 b46 884 34 (by decide +kernel)
theorem yr46_27 : block (angChecks 46 a46 b46) 918 34 = true := angBlock_to_block 46 a46 b46 918 34 (by decide +kernel)
theorem yr46_28 : block (angChecks 46 a46 b46) 952 34 = true := angBlock_to_block 46 a46 b46 952 34 (by decide +kernel)
theorem yr46_29 : block (angChecks 46 a46 b46) 986 34 = true := angBlock_to_block 46 a46 b46 986 34 (by decide +kernel)
theorem yr46_30 : block (angChecks 46 a46 b46) 1020 6 = true := angBlock_to_block 46 a46 b46 1020 6 (by decide +kernel)
theorem yr46 : angularOK (ycell 46) (read a46) (read b46) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr46_0 yr46_1 rfl rfl) yr46_2 rfl rfl) yr46_3 rfl rfl) yr46_4 rfl rfl) yr46_5 rfl rfl) yr46_6 rfl rfl) yr46_7 rfl rfl) yr46_8 rfl rfl) yr46_9 rfl rfl) yr46_10 rfl rfl) yr46_11 rfl rfl) yr46_12 rfl rfl) yr46_13 rfl rfl) yr46_14 rfl rfl) yr46_15 rfl rfl) yr46_16 rfl rfl) yr46_17 rfl rfl) yr46_18 rfl rfl) yr46_19 rfl rfl) yr46_20 rfl rfl) yr46_21 rfl rfl) yr46_22 rfl rfl) yr46_23 rfl rfl) yr46_24 rfl rfl) yr46_25 rfl rfl) yr46_26 rfl rfl) yr46_27 rfl rfl) yr46_28 rfl rfl) yr46_29 rfl rfl) yr46_30 rfl rfl) (by decide +kernel)

def yv46 : PackedRows := yPacked 46
theorem yt46_0 : block (taylorOK (read b46) yv46) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 0 65 (by decide +kernel)
theorem yt46_1 : block (taylorOK (read b46) yv46) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 65 65 (by decide +kernel)
theorem yt46_2 : block (taylorOK (read b46) yv46) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 130 65 (by decide +kernel)
theorem yt46_3 : block (taylorOK (read b46) yv46) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 195 65 (by decide +kernel)
theorem yt46_4 : block (taylorOK (read b46) yv46) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 260 65 (by decide +kernel)
theorem yt46_5 : block (taylorOK (read b46) yv46) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 325 65 (by decide +kernel)
theorem yt46_6 : block (taylorOK (read b46) yv46) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 390 65 (by decide +kernel)
theorem yt46_7 : block (taylorOK (read b46) yv46) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 455 65 (by decide +kernel)
theorem yt46_8 : block (taylorOK (read b46) yv46) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 520 65 (by decide +kernel)
theorem yt46_9 : block (taylorOK (read b46) yv46) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 585 65 (by decide +kernel)
theorem yt46_10 : block (taylorOK (read b46) yv46) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 650 65 (by decide +kernel)
theorem yt46_11 : block (taylorOK (read b46) yv46) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 715 65 (by decide +kernel)
theorem yt46_12 : block (taylorOK (read b46) yv46) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 780 65 (by decide +kernel)
theorem yt46_13 : block (taylorOK (read b46) yv46) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 845 65 (by decide +kernel)
theorem yt46_14 : block (taylorOK (read b46) yv46) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 910 65 (by decide +kernel)
theorem yt46_15 : block (taylorOK (read b46) yv46) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b46 yv46 975 51 (by decide +kernel)
theorem yt46 : every (taylorOK (read b46) yv46) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt46_0 yt46_1 rfl rfl) yt46_2 rfl rfl) yt46_3 rfl rfl) yt46_4 rfl rfl) yt46_5 rfl rfl) yt46_6 rfl rfl) yt46_7 rfl rfl) yt46_8 rfl rfl) yt46_9 rfl rfl) yt46_10 rfl rfl) yt46_11 rfl rfl) yt46_12 rfl rfl) yt46_13 rfl rfl) yt46_14 rfl rfl) yt46_15 rfl rfl)
theorem yc46_0 : block (columnOK true (flip 46) yv46 ws angular46) 0 1 = true := by decide +kernel
theorem yc46_1 : block (columnOK true (flip 46) yv46 ws angular46) 1 1 = true := by decide +kernel
theorem yc46_2 : block (columnOK true (flip 46) yv46 ws angular46) 2 1 = true := by decide +kernel
theorem yc46_3 : block (columnOK true (flip 46) yv46 ws angular46) 3 1 = true := by decide +kernel
theorem yc46_4 : block (columnOK true (flip 46) yv46 ws angular46) 4 1 = true := by decide +kernel
theorem yc46_5 : block (columnOK true (flip 46) yv46 ws angular46) 5 1 = true := by decide +kernel
theorem yc46_6 : block (columnOK true (flip 46) yv46 ws angular46) 6 1 = true := by decide +kernel
theorem yc46_7 : block (columnOK true (flip 46) yv46 ws angular46) 7 1 = true := by decide +kernel
theorem yc46_8 : block (columnOK true (flip 46) yv46 ws angular46) 8 1 = true := by decide +kernel
theorem yc46_9 : block (columnOK true (flip 46) yv46 ws angular46) 9 1 = true := by decide +kernel
theorem yc46_10 : block (columnOK true (flip 46) yv46 ws angular46) 10 1 = true := by decide +kernel
theorem yc46_11 : block (columnOK true (flip 46) yv46 ws angular46) 11 1 = true := by decide +kernel
theorem yc46_12 : block (columnOK true (flip 46) yv46 ws angular46) 12 1 = true := by decide +kernel
theorem yc46_13 : block (columnOK true (flip 46) yv46 ws angular46) 13 1 = true := by decide +kernel
theorem yc46_14 : block (columnOK true (flip 46) yv46 ws angular46) 14 1 = true := by decide +kernel
theorem yc46_15 : block (columnOK true (flip 46) yv46 ws angular46) 15 1 = true := by decide +kernel
theorem yc46_16 : block (columnOK true (flip 46) yv46 ws angular46) 16 1 = true := by decide +kernel
theorem yc46_17 : block (columnOK true (flip 46) yv46 ws angular46) 17 1 = true := by decide +kernel
theorem yc46_18 : block (columnOK true (flip 46) yv46 ws angular46) 18 1 = true := by decide +kernel
theorem yc46_19 : block (columnOK true (flip 46) yv46 ws angular46) 19 1 = true := by decide +kernel
theorem yc46_20 : block (columnOK true (flip 46) yv46 ws angular46) 20 1 = true := by decide +kernel
theorem yc46_21 : block (columnOK true (flip 46) yv46 ws angular46) 21 1 = true := by decide +kernel
theorem yc46_22 : block (columnOK true (flip 46) yv46 ws angular46) 22 1 = true := by decide +kernel
theorem yc46_23 : block (columnOK true (flip 46) yv46 ws angular46) 23 1 = true := by decide +kernel
theorem yc46_24 : block (columnOK true (flip 46) yv46 ws angular46) 24 1 = true := by decide +kernel
theorem yc46_25 : block (columnOK true (flip 46) yv46 ws angular46) 25 1 = true := by decide +kernel
theorem yc46_26 : block (columnOK true (flip 46) yv46 ws angular46) 26 1 = true := by decide +kernel
theorem yc46_27 : block (columnOK true (flip 46) yv46 ws angular46) 27 1 = true := by decide +kernel
theorem yc46_28 : block (columnOK true (flip 46) yv46 ws angular46) 28 1 = true := by decide +kernel
theorem yc46_29 : block (columnOK true (flip 46) yv46 ws angular46) 29 1 = true := by decide +kernel
theorem yc46_30 : block (columnOK true (flip 46) yv46 ws angular46) 30 1 = true := by decide +kernel
theorem yc46_31 : block (columnOK true (flip 46) yv46 ws angular46) 31 1 = true := by decide +kernel
theorem yc46_32 : block (columnOK true (flip 46) yv46 ws angular46) 32 1 = true := by decide +kernel
theorem yc46_33 : block (columnOK true (flip 46) yv46 ws angular46) 33 1 = true := by decide +kernel
theorem yc46_34 : block (columnOK true (flip 46) yv46 ws angular46) 34 1 = true := by decide +kernel
theorem yc46_35 : block (columnOK true (flip 46) yv46 ws angular46) 35 1 = true := by decide +kernel
theorem yc46_36 : block (columnOK true (flip 46) yv46 ws angular46) 36 1 = true := by decide +kernel
theorem yc46_37 : block (columnOK true (flip 46) yv46 ws angular46) 37 1 = true := by decide +kernel
theorem yc46_38 : block (columnOK true (flip 46) yv46 ws angular46) 38 1 = true := by decide +kernel
theorem yc46_39 : block (columnOK true (flip 46) yv46 ws angular46) 39 1 = true := by decide +kernel
theorem yc46_40 : block (columnOK true (flip 46) yv46 ws angular46) 40 1 = true := by decide +kernel
theorem yc46_41 : block (columnOK true (flip 46) yv46 ws angular46) 41 1 = true := by decide +kernel
theorem yc46_42 : block (columnOK true (flip 46) yv46 ws angular46) 42 1 = true := by decide +kernel
theorem yc46_43 : block (columnOK true (flip 46) yv46 ws angular46) 43 1 = true := by decide +kernel
theorem yc46_44 : block (columnOK true (flip 46) yv46 ws angular46) 44 1 = true := by decide +kernel
theorem yc46_45 : block (columnOK true (flip 46) yv46 ws angular46) 45 1 = true := by decide +kernel
theorem yc46_46 : block (columnOK true (flip 46) yv46 ws angular46) 46 1 = true := by decide +kernel
theorem yc46_47 : block (columnOK true (flip 46) yv46 ws angular46) 47 1 = true := by decide +kernel
theorem yc46_48 : block (columnOK true (flip 46) yv46 ws angular46) 48 1 = true := by decide +kernel
theorem yc46_49 : block (columnOK true (flip 46) yv46 ws angular46) 49 1 = true := by decide +kernel
theorem yc46_50 : block (columnOK true (flip 46) yv46 ws angular46) 50 1 = true := by decide +kernel
theorem yc46_51 : block (columnOK true (flip 46) yv46 ws angular46) 51 1 = true := by decide +kernel
theorem yc46_52 : block (columnOK true (flip 46) yv46 ws angular46) 52 1 = true := by decide +kernel
theorem yc46_53 : block (columnOK true (flip 46) yv46 ws angular46) 53 1 = true := by decide +kernel
theorem yc46_54 : block (columnOK true (flip 46) yv46 ws angular46) 54 1 = true := by decide +kernel
theorem yc46_55 : block (columnOK true (flip 46) yv46 ws angular46) 55 1 = true := by decide +kernel
theorem yc46_56 : block (columnOK true (flip 46) yv46 ws angular46) 56 1 = true := by decide +kernel
theorem yc46_57 : block (columnOK true (flip 46) yv46 ws angular46) 57 1 = true := by decide +kernel
theorem yc46_58 : block (columnOK true (flip 46) yv46 ws angular46) 58 1 = true := by decide +kernel
theorem yc46_59 : block (columnOK true (flip 46) yv46 ws angular46) 59 1 = true := by decide +kernel
theorem yc46_60 : block (columnOK true (flip 46) yv46 ws angular46) 60 1 = true := by decide +kernel
theorem yc46 : every (columnOK true (flip 46) yv46 ws angular46) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc46_0 yc46_1 rfl rfl) yc46_2 rfl rfl) yc46_3 rfl rfl) yc46_4 rfl rfl) yc46_5 rfl rfl) yc46_6 rfl rfl) yc46_7 rfl rfl) yc46_8 rfl rfl) yc46_9 rfl rfl) yc46_10 rfl rfl) yc46_11 rfl rfl) yc46_12 rfl rfl) yc46_13 rfl rfl) yc46_14 rfl rfl) yc46_15 rfl rfl) yc46_16 rfl rfl) yc46_17 rfl rfl) yc46_18 rfl rfl) yc46_19 rfl rfl) yc46_20 rfl rfl) yc46_21 rfl rfl) yc46_22 rfl rfl) yc46_23 rfl rfl) yc46_24 rfl rfl) yc46_25 rfl rfl) yc46_26 rfl rfl) yc46_27 rfl rfl) yc46_28 rfl rfl) yc46_29 rfl rfl) yc46_30 rfl rfl) yc46_31 rfl rfl) yc46_32 rfl rfl) yc46_33 rfl rfl) yc46_34 rfl rfl) yc46_35 rfl rfl) yc46_36 rfl rfl) yc46_37 rfl rfl) yc46_38 rfl rfl) yc46_39 rfl rfl) yc46_40 rfl rfl) yc46_41 rfl rfl) yc46_42 rfl rfl) yc46_43 rfl rfl) yc46_44 rfl rfl) yc46_45 rfl rfl) yc46_46 rfl rfl) yc46_47 rfl rfl) yc46_48 rfl rfl) yc46_49 rfl rfl) yc46_50 rfl rfl) yc46_51 rfl rfl) yc46_52 rfl rfl) yc46_53 rfl rfl) yc46_54 rfl rfl) yc46_55 rfl rfl) yc46_56 rfl rfl) yc46_57 rfl rfl) yc46_58 rfl rfl) yc46_59 rfl rfl) yc46_60 rfl rfl)
theorem yl46 : link 1026 true (flip 46) (read b46) yv46 ws angular46 = true :=
  linkFull yt46 yc46 (by decide +kernel)
theorem mid46 : intermediateOK angular46 = true := by decide +kernel
theorem yc143_0 : block (columnOK true (flip 143) yv46 ws angular143) 0 1 = true := by decide +kernel
theorem yc143_1 : block (columnOK true (flip 143) yv46 ws angular143) 1 1 = true := by decide +kernel
theorem yc143_2 : block (columnOK true (flip 143) yv46 ws angular143) 2 1 = true := by decide +kernel
theorem yc143_3 : block (columnOK true (flip 143) yv46 ws angular143) 3 1 = true := by decide +kernel
theorem yc143_4 : block (columnOK true (flip 143) yv46 ws angular143) 4 1 = true := by decide +kernel
theorem yc143_5 : block (columnOK true (flip 143) yv46 ws angular143) 5 1 = true := by decide +kernel
theorem yc143_6 : block (columnOK true (flip 143) yv46 ws angular143) 6 1 = true := by decide +kernel
theorem yc143_7 : block (columnOK true (flip 143) yv46 ws angular143) 7 1 = true := by decide +kernel
theorem yc143_8 : block (columnOK true (flip 143) yv46 ws angular143) 8 1 = true := by decide +kernel
theorem yc143_9 : block (columnOK true (flip 143) yv46 ws angular143) 9 1 = true := by decide +kernel
theorem yc143_10 : block (columnOK true (flip 143) yv46 ws angular143) 10 1 = true := by decide +kernel
theorem yc143_11 : block (columnOK true (flip 143) yv46 ws angular143) 11 1 = true := by decide +kernel
theorem yc143_12 : block (columnOK true (flip 143) yv46 ws angular143) 12 1 = true := by decide +kernel
theorem yc143_13 : block (columnOK true (flip 143) yv46 ws angular143) 13 1 = true := by decide +kernel
theorem yc143_14 : block (columnOK true (flip 143) yv46 ws angular143) 14 1 = true := by decide +kernel
theorem yc143_15 : block (columnOK true (flip 143) yv46 ws angular143) 15 1 = true := by decide +kernel
theorem yc143_16 : block (columnOK true (flip 143) yv46 ws angular143) 16 1 = true := by decide +kernel
theorem yc143_17 : block (columnOK true (flip 143) yv46 ws angular143) 17 1 = true := by decide +kernel
theorem yc143_18 : block (columnOK true (flip 143) yv46 ws angular143) 18 1 = true := by decide +kernel
theorem yc143_19 : block (columnOK true (flip 143) yv46 ws angular143) 19 1 = true := by decide +kernel
theorem yc143_20 : block (columnOK true (flip 143) yv46 ws angular143) 20 1 = true := by decide +kernel
theorem yc143_21 : block (columnOK true (flip 143) yv46 ws angular143) 21 1 = true := by decide +kernel
theorem yc143_22 : block (columnOK true (flip 143) yv46 ws angular143) 22 1 = true := by decide +kernel
theorem yc143_23 : block (columnOK true (flip 143) yv46 ws angular143) 23 1 = true := by decide +kernel
theorem yc143_24 : block (columnOK true (flip 143) yv46 ws angular143) 24 1 = true := by decide +kernel
theorem yc143_25 : block (columnOK true (flip 143) yv46 ws angular143) 25 1 = true := by decide +kernel
theorem yc143_26 : block (columnOK true (flip 143) yv46 ws angular143) 26 1 = true := by decide +kernel
theorem yc143_27 : block (columnOK true (flip 143) yv46 ws angular143) 27 1 = true := by decide +kernel
theorem yc143_28 : block (columnOK true (flip 143) yv46 ws angular143) 28 1 = true := by decide +kernel
theorem yc143_29 : block (columnOK true (flip 143) yv46 ws angular143) 29 1 = true := by decide +kernel
theorem yc143_30 : block (columnOK true (flip 143) yv46 ws angular143) 30 1 = true := by decide +kernel
theorem yc143_31 : block (columnOK true (flip 143) yv46 ws angular143) 31 1 = true := by decide +kernel
theorem yc143_32 : block (columnOK true (flip 143) yv46 ws angular143) 32 1 = true := by decide +kernel
theorem yc143_33 : block (columnOK true (flip 143) yv46 ws angular143) 33 1 = true := by decide +kernel
theorem yc143_34 : block (columnOK true (flip 143) yv46 ws angular143) 34 1 = true := by decide +kernel
theorem yc143_35 : block (columnOK true (flip 143) yv46 ws angular143) 35 1 = true := by decide +kernel
theorem yc143_36 : block (columnOK true (flip 143) yv46 ws angular143) 36 1 = true := by decide +kernel
theorem yc143_37 : block (columnOK true (flip 143) yv46 ws angular143) 37 1 = true := by decide +kernel
theorem yc143_38 : block (columnOK true (flip 143) yv46 ws angular143) 38 1 = true := by decide +kernel
theorem yc143_39 : block (columnOK true (flip 143) yv46 ws angular143) 39 1 = true := by decide +kernel
theorem yc143_40 : block (columnOK true (flip 143) yv46 ws angular143) 40 1 = true := by decide +kernel
theorem yc143_41 : block (columnOK true (flip 143) yv46 ws angular143) 41 1 = true := by decide +kernel
theorem yc143_42 : block (columnOK true (flip 143) yv46 ws angular143) 42 1 = true := by decide +kernel
theorem yc143_43 : block (columnOK true (flip 143) yv46 ws angular143) 43 1 = true := by decide +kernel
theorem yc143_44 : block (columnOK true (flip 143) yv46 ws angular143) 44 1 = true := by decide +kernel
theorem yc143_45 : block (columnOK true (flip 143) yv46 ws angular143) 45 1 = true := by decide +kernel
theorem yc143_46 : block (columnOK true (flip 143) yv46 ws angular143) 46 1 = true := by decide +kernel
theorem yc143_47 : block (columnOK true (flip 143) yv46 ws angular143) 47 1 = true := by decide +kernel
theorem yc143_48 : block (columnOK true (flip 143) yv46 ws angular143) 48 1 = true := by decide +kernel
theorem yc143_49 : block (columnOK true (flip 143) yv46 ws angular143) 49 1 = true := by decide +kernel
theorem yc143_50 : block (columnOK true (flip 143) yv46 ws angular143) 50 1 = true := by decide +kernel
theorem yc143_51 : block (columnOK true (flip 143) yv46 ws angular143) 51 1 = true := by decide +kernel
theorem yc143_52 : block (columnOK true (flip 143) yv46 ws angular143) 52 1 = true := by decide +kernel
theorem yc143_53 : block (columnOK true (flip 143) yv46 ws angular143) 53 1 = true := by decide +kernel
theorem yc143_54 : block (columnOK true (flip 143) yv46 ws angular143) 54 1 = true := by decide +kernel
theorem yc143_55 : block (columnOK true (flip 143) yv46 ws angular143) 55 1 = true := by decide +kernel
theorem yc143_56 : block (columnOK true (flip 143) yv46 ws angular143) 56 1 = true := by decide +kernel
theorem yc143_57 : block (columnOK true (flip 143) yv46 ws angular143) 57 1 = true := by decide +kernel
theorem yc143_58 : block (columnOK true (flip 143) yv46 ws angular143) 58 1 = true := by decide +kernel
theorem yc143_59 : block (columnOK true (flip 143) yv46 ws angular143) 59 1 = true := by decide +kernel
theorem yc143_60 : block (columnOK true (flip 143) yv46 ws angular143) 60 1 = true := by decide +kernel
theorem yc143 : every (columnOK true (flip 143) yv46 ws angular143) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc143_0 yc143_1 rfl rfl) yc143_2 rfl rfl) yc143_3 rfl rfl) yc143_4 rfl rfl) yc143_5 rfl rfl) yc143_6 rfl rfl) yc143_7 rfl rfl) yc143_8 rfl rfl) yc143_9 rfl rfl) yc143_10 rfl rfl) yc143_11 rfl rfl) yc143_12 rfl rfl) yc143_13 rfl rfl) yc143_14 rfl rfl) yc143_15 rfl rfl) yc143_16 rfl rfl) yc143_17 rfl rfl) yc143_18 rfl rfl) yc143_19 rfl rfl) yc143_20 rfl rfl) yc143_21 rfl rfl) yc143_22 rfl rfl) yc143_23 rfl rfl) yc143_24 rfl rfl) yc143_25 rfl rfl) yc143_26 rfl rfl) yc143_27 rfl rfl) yc143_28 rfl rfl) yc143_29 rfl rfl) yc143_30 rfl rfl) yc143_31 rfl rfl) yc143_32 rfl rfl) yc143_33 rfl rfl) yc143_34 rfl rfl) yc143_35 rfl rfl) yc143_36 rfl rfl) yc143_37 rfl rfl) yc143_38 rfl rfl) yc143_39 rfl rfl) yc143_40 rfl rfl) yc143_41 rfl rfl) yc143_42 rfl rfl) yc143_43 rfl rfl) yc143_44 rfl rfl) yc143_45 rfl rfl) yc143_46 rfl rfl) yc143_47 rfl rfl) yc143_48 rfl rfl) yc143_49 rfl rfl) yc143_50 rfl rfl) yc143_51 rfl rfl) yc143_52 rfl rfl) yc143_53 rfl rfl) yc143_54 rfl rfl) yc143_55 rfl rfl) yc143_56 rfl rfl) yc143_57 rfl rfl) yc143_58 rfl rfl) yc143_59 rfl rfl) yc143_60 rfl rfl)
theorem yl143 : link 1026 true (flip 143) (read b46) yv46 ws angular143 = true :=
  linkFull yt46 yc143 (by decide +kernel)
theorem mid143 : intermediateOK angular143 = true := by decide +kernel
