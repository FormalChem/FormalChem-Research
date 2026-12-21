import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a41 : Data := yReal 41
def b41 : Data := yImag 41
theorem yr41_0 : block (angChecks 41 a41 b41) 0 34 = true := angBlock_to_block 41 a41 b41 0 34 (by decide +kernel)
theorem yr41_1 : block (angChecks 41 a41 b41) 34 34 = true := angBlock_to_block 41 a41 b41 34 34 (by decide +kernel)
theorem yr41_2 : block (angChecks 41 a41 b41) 68 34 = true := angBlock_to_block 41 a41 b41 68 34 (by decide +kernel)
theorem yr41_3 : block (angChecks 41 a41 b41) 102 34 = true := angBlock_to_block 41 a41 b41 102 34 (by decide +kernel)
theorem yr41_4 : block (angChecks 41 a41 b41) 136 34 = true := angBlock_to_block 41 a41 b41 136 34 (by decide +kernel)
theorem yr41_5 : block (angChecks 41 a41 b41) 170 34 = true := angBlock_to_block 41 a41 b41 170 34 (by decide +kernel)
theorem yr41_6 : block (angChecks 41 a41 b41) 204 34 = true := angBlock_to_block 41 a41 b41 204 34 (by decide +kernel)
theorem yr41_7 : block (angChecks 41 a41 b41) 238 34 = true := angBlock_to_block 41 a41 b41 238 34 (by decide +kernel)
theorem yr41_8 : block (angChecks 41 a41 b41) 272 34 = true := angBlock_to_block 41 a41 b41 272 34 (by decide +kernel)
theorem yr41_9 : block (angChecks 41 a41 b41) 306 34 = true := angBlock_to_block 41 a41 b41 306 34 (by decide +kernel)
theorem yr41_10 : block (angChecks 41 a41 b41) 340 34 = true := angBlock_to_block 41 a41 b41 340 34 (by decide +kernel)
theorem yr41_11 : block (angChecks 41 a41 b41) 374 34 = true := angBlock_to_block 41 a41 b41 374 34 (by decide +kernel)
theorem yr41_12 : block (angChecks 41 a41 b41) 408 34 = true := angBlock_to_block 41 a41 b41 408 34 (by decide +kernel)
theorem yr41_13 : block (angChecks 41 a41 b41) 442 34 = true := angBlock_to_block 41 a41 b41 442 34 (by decide +kernel)
theorem yr41_14 : block (angChecks 41 a41 b41) 476 34 = true := angBlock_to_block 41 a41 b41 476 34 (by decide +kernel)
theorem yr41_15 : block (angChecks 41 a41 b41) 510 34 = true := angBlock_to_block 41 a41 b41 510 34 (by decide +kernel)
theorem yr41_16 : block (angChecks 41 a41 b41) 544 34 = true := angBlock_to_block 41 a41 b41 544 34 (by decide +kernel)
theorem yr41_17 : block (angChecks 41 a41 b41) 578 34 = true := angBlock_to_block 41 a41 b41 578 34 (by decide +kernel)
theorem yr41_18 : block (angChecks 41 a41 b41) 612 34 = true := angBlock_to_block 41 a41 b41 612 34 (by decide +kernel)
theorem yr41_19 : block (angChecks 41 a41 b41) 646 34 = true := angBlock_to_block 41 a41 b41 646 34 (by decide +kernel)
theorem yr41_20 : block (angChecks 41 a41 b41) 680 34 = true := angBlock_to_block 41 a41 b41 680 34 (by decide +kernel)
theorem yr41_21 : block (angChecks 41 a41 b41) 714 34 = true := angBlock_to_block 41 a41 b41 714 34 (by decide +kernel)
theorem yr41_22 : block (angChecks 41 a41 b41) 748 34 = true := angBlock_to_block 41 a41 b41 748 34 (by decide +kernel)
theorem yr41_23 : block (angChecks 41 a41 b41) 782 34 = true := angBlock_to_block 41 a41 b41 782 34 (by decide +kernel)
theorem yr41_24 : block (angChecks 41 a41 b41) 816 34 = true := angBlock_to_block 41 a41 b41 816 34 (by decide +kernel)
theorem yr41_25 : block (angChecks 41 a41 b41) 850 34 = true := angBlock_to_block 41 a41 b41 850 34 (by decide +kernel)
theorem yr41_26 : block (angChecks 41 a41 b41) 884 34 = true := angBlock_to_block 41 a41 b41 884 34 (by decide +kernel)
theorem yr41_27 : block (angChecks 41 a41 b41) 918 34 = true := angBlock_to_block 41 a41 b41 918 34 (by decide +kernel)
theorem yr41_28 : block (angChecks 41 a41 b41) 952 34 = true := angBlock_to_block 41 a41 b41 952 34 (by decide +kernel)
theorem yr41_29 : block (angChecks 41 a41 b41) 986 34 = true := angBlock_to_block 41 a41 b41 986 34 (by decide +kernel)
theorem yr41_30 : block (angChecks 41 a41 b41) 1020 6 = true := angBlock_to_block 41 a41 b41 1020 6 (by decide +kernel)
theorem yr41 : angularOK (ycell 41) (read a41) (read b41) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr41_0 yr41_1 rfl rfl) yr41_2 rfl rfl) yr41_3 rfl rfl) yr41_4 rfl rfl) yr41_5 rfl rfl) yr41_6 rfl rfl) yr41_7 rfl rfl) yr41_8 rfl rfl) yr41_9 rfl rfl) yr41_10 rfl rfl) yr41_11 rfl rfl) yr41_12 rfl rfl) yr41_13 rfl rfl) yr41_14 rfl rfl) yr41_15 rfl rfl) yr41_16 rfl rfl) yr41_17 rfl rfl) yr41_18 rfl rfl) yr41_19 rfl rfl) yr41_20 rfl rfl) yr41_21 rfl rfl) yr41_22 rfl rfl) yr41_23 rfl rfl) yr41_24 rfl rfl) yr41_25 rfl rfl) yr41_26 rfl rfl) yr41_27 rfl rfl) yr41_28 rfl rfl) yr41_29 rfl rfl) yr41_30 rfl rfl) (by decide +kernel)

def yv41 : PackedRows := yPacked 41
theorem yt41_0 : block (taylorOK (read b41) yv41) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 0 65 (by decide +kernel)
theorem yt41_1 : block (taylorOK (read b41) yv41) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 65 65 (by decide +kernel)
theorem yt41_2 : block (taylorOK (read b41) yv41) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 130 65 (by decide +kernel)
theorem yt41_3 : block (taylorOK (read b41) yv41) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 195 65 (by decide +kernel)
theorem yt41_4 : block (taylorOK (read b41) yv41) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 260 65 (by decide +kernel)
theorem yt41_5 : block (taylorOK (read b41) yv41) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 325 65 (by decide +kernel)
theorem yt41_6 : block (taylorOK (read b41) yv41) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 390 65 (by decide +kernel)
theorem yt41_7 : block (taylorOK (read b41) yv41) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 455 65 (by decide +kernel)
theorem yt41_8 : block (taylorOK (read b41) yv41) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 520 65 (by decide +kernel)
theorem yt41_9 : block (taylorOK (read b41) yv41) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 585 65 (by decide +kernel)
theorem yt41_10 : block (taylorOK (read b41) yv41) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 650 65 (by decide +kernel)
theorem yt41_11 : block (taylorOK (read b41) yv41) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 715 65 (by decide +kernel)
theorem yt41_12 : block (taylorOK (read b41) yv41) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 780 65 (by decide +kernel)
theorem yt41_13 : block (taylorOK (read b41) yv41) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 845 65 (by decide +kernel)
theorem yt41_14 : block (taylorOK (read b41) yv41) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 910 65 (by decide +kernel)
theorem yt41_15 : block (taylorOK (read b41) yv41) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b41 yv41 975 51 (by decide +kernel)
theorem yt41 : every (taylorOK (read b41) yv41) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt41_0 yt41_1 rfl rfl) yt41_2 rfl rfl) yt41_3 rfl rfl) yt41_4 rfl rfl) yt41_5 rfl rfl) yt41_6 rfl rfl) yt41_7 rfl rfl) yt41_8 rfl rfl) yt41_9 rfl rfl) yt41_10 rfl rfl) yt41_11 rfl rfl) yt41_12 rfl rfl) yt41_13 rfl rfl) yt41_14 rfl rfl) yt41_15 rfl rfl)
theorem yc41_0 : block (columnOK true (flip 41) yv41 ws angular41) 0 1 = true := by decide +kernel
theorem yc41_1 : block (columnOK true (flip 41) yv41 ws angular41) 1 1 = true := by decide +kernel
theorem yc41_2 : block (columnOK true (flip 41) yv41 ws angular41) 2 1 = true := by decide +kernel
theorem yc41_3 : block (columnOK true (flip 41) yv41 ws angular41) 3 1 = true := by decide +kernel
theorem yc41_4 : block (columnOK true (flip 41) yv41 ws angular41) 4 1 = true := by decide +kernel
theorem yc41_5 : block (columnOK true (flip 41) yv41 ws angular41) 5 1 = true := by decide +kernel
theorem yc41_6 : block (columnOK true (flip 41) yv41 ws angular41) 6 1 = true := by decide +kernel
theorem yc41_7 : block (columnOK true (flip 41) yv41 ws angular41) 7 1 = true := by decide +kernel
theorem yc41_8 : block (columnOK true (flip 41) yv41 ws angular41) 8 1 = true := by decide +kernel
theorem yc41_9 : block (columnOK true (flip 41) yv41 ws angular41) 9 1 = true := by decide +kernel
theorem yc41_10 : block (columnOK true (flip 41) yv41 ws angular41) 10 1 = true := by decide +kernel
theorem yc41_11 : block (columnOK true (flip 41) yv41 ws angular41) 11 1 = true := by decide +kernel
theorem yc41_12 : block (columnOK true (flip 41) yv41 ws angular41) 12 1 = true := by decide +kernel
theorem yc41_13 : block (columnOK true (flip 41) yv41 ws angular41) 13 1 = true := by decide +kernel
theorem yc41_14 : block (columnOK true (flip 41) yv41 ws angular41) 14 1 = true := by decide +kernel
theorem yc41_15 : block (columnOK true (flip 41) yv41 ws angular41) 15 1 = true := by decide +kernel
theorem yc41_16 : block (columnOK true (flip 41) yv41 ws angular41) 16 1 = true := by decide +kernel
theorem yc41_17 : block (columnOK true (flip 41) yv41 ws angular41) 17 1 = true := by decide +kernel
theorem yc41_18 : block (columnOK true (flip 41) yv41 ws angular41) 18 1 = true := by decide +kernel
theorem yc41_19 : block (columnOK true (flip 41) yv41 ws angular41) 19 1 = true := by decide +kernel
theorem yc41_20 : block (columnOK true (flip 41) yv41 ws angular41) 20 1 = true := by decide +kernel
theorem yc41_21 : block (columnOK true (flip 41) yv41 ws angular41) 21 1 = true := by decide +kernel
theorem yc41_22 : block (columnOK true (flip 41) yv41 ws angular41) 22 1 = true := by decide +kernel
theorem yc41_23 : block (columnOK true (flip 41) yv41 ws angular41) 23 1 = true := by decide +kernel
theorem yc41_24 : block (columnOK true (flip 41) yv41 ws angular41) 24 1 = true := by decide +kernel
theorem yc41_25 : block (columnOK true (flip 41) yv41 ws angular41) 25 1 = true := by decide +kernel
theorem yc41_26 : block (columnOK true (flip 41) yv41 ws angular41) 26 1 = true := by decide +kernel
theorem yc41_27 : block (columnOK true (flip 41) yv41 ws angular41) 27 1 = true := by decide +kernel
theorem yc41_28 : block (columnOK true (flip 41) yv41 ws angular41) 28 1 = true := by decide +kernel
theorem yc41_29 : block (columnOK true (flip 41) yv41 ws angular41) 29 1 = true := by decide +kernel
theorem yc41_30 : block (columnOK true (flip 41) yv41 ws angular41) 30 1 = true := by decide +kernel
theorem yc41_31 : block (columnOK true (flip 41) yv41 ws angular41) 31 1 = true := by decide +kernel
theorem yc41_32 : block (columnOK true (flip 41) yv41 ws angular41) 32 1 = true := by decide +kernel
theorem yc41_33 : block (columnOK true (flip 41) yv41 ws angular41) 33 1 = true := by decide +kernel
theorem yc41_34 : block (columnOK true (flip 41) yv41 ws angular41) 34 1 = true := by decide +kernel
theorem yc41_35 : block (columnOK true (flip 41) yv41 ws angular41) 35 1 = true := by decide +kernel
theorem yc41_36 : block (columnOK true (flip 41) yv41 ws angular41) 36 1 = true := by decide +kernel
theorem yc41_37 : block (columnOK true (flip 41) yv41 ws angular41) 37 1 = true := by decide +kernel
theorem yc41_38 : block (columnOK true (flip 41) yv41 ws angular41) 38 1 = true := by decide +kernel
theorem yc41_39 : block (columnOK true (flip 41) yv41 ws angular41) 39 1 = true := by decide +kernel
theorem yc41_40 : block (columnOK true (flip 41) yv41 ws angular41) 40 1 = true := by decide +kernel
theorem yc41_41 : block (columnOK true (flip 41) yv41 ws angular41) 41 1 = true := by decide +kernel
theorem yc41_42 : block (columnOK true (flip 41) yv41 ws angular41) 42 1 = true := by decide +kernel
theorem yc41_43 : block (columnOK true (flip 41) yv41 ws angular41) 43 1 = true := by decide +kernel
theorem yc41_44 : block (columnOK true (flip 41) yv41 ws angular41) 44 1 = true := by decide +kernel
theorem yc41_45 : block (columnOK true (flip 41) yv41 ws angular41) 45 1 = true := by decide +kernel
theorem yc41_46 : block (columnOK true (flip 41) yv41 ws angular41) 46 1 = true := by decide +kernel
theorem yc41_47 : block (columnOK true (flip 41) yv41 ws angular41) 47 1 = true := by decide +kernel
theorem yc41_48 : block (columnOK true (flip 41) yv41 ws angular41) 48 1 = true := by decide +kernel
theorem yc41_49 : block (columnOK true (flip 41) yv41 ws angular41) 49 1 = true := by decide +kernel
theorem yc41_50 : block (columnOK true (flip 41) yv41 ws angular41) 50 1 = true := by decide +kernel
theorem yc41_51 : block (columnOK true (flip 41) yv41 ws angular41) 51 1 = true := by decide +kernel
theorem yc41_52 : block (columnOK true (flip 41) yv41 ws angular41) 52 1 = true := by decide +kernel
theorem yc41_53 : block (columnOK true (flip 41) yv41 ws angular41) 53 1 = true := by decide +kernel
theorem yc41_54 : block (columnOK true (flip 41) yv41 ws angular41) 54 1 = true := by decide +kernel
theorem yc41_55 : block (columnOK true (flip 41) yv41 ws angular41) 55 1 = true := by decide +kernel
theorem yc41_56 : block (columnOK true (flip 41) yv41 ws angular41) 56 1 = true := by decide +kernel
theorem yc41_57 : block (columnOK true (flip 41) yv41 ws angular41) 57 1 = true := by decide +kernel
theorem yc41_58 : block (columnOK true (flip 41) yv41 ws angular41) 58 1 = true := by decide +kernel
theorem yc41_59 : block (columnOK true (flip 41) yv41 ws angular41) 59 1 = true := by decide +kernel
theorem yc41_60 : block (columnOK true (flip 41) yv41 ws angular41) 60 1 = true := by decide +kernel
theorem yc41 : every (columnOK true (flip 41) yv41 ws angular41) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc41_0 yc41_1 rfl rfl) yc41_2 rfl rfl) yc41_3 rfl rfl) yc41_4 rfl rfl) yc41_5 rfl rfl) yc41_6 rfl rfl) yc41_7 rfl rfl) yc41_8 rfl rfl) yc41_9 rfl rfl) yc41_10 rfl rfl) yc41_11 rfl rfl) yc41_12 rfl rfl) yc41_13 rfl rfl) yc41_14 rfl rfl) yc41_15 rfl rfl) yc41_16 rfl rfl) yc41_17 rfl rfl) yc41_18 rfl rfl) yc41_19 rfl rfl) yc41_20 rfl rfl) yc41_21 rfl rfl) yc41_22 rfl rfl) yc41_23 rfl rfl) yc41_24 rfl rfl) yc41_25 rfl rfl) yc41_26 rfl rfl) yc41_27 rfl rfl) yc41_28 rfl rfl) yc41_29 rfl rfl) yc41_30 rfl rfl) yc41_31 rfl rfl) yc41_32 rfl rfl) yc41_33 rfl rfl) yc41_34 rfl rfl) yc41_35 rfl rfl) yc41_36 rfl rfl) yc41_37 rfl rfl) yc41_38 rfl rfl) yc41_39 rfl rfl) yc41_40 rfl rfl) yc41_41 rfl rfl) yc41_42 rfl rfl) yc41_43 rfl rfl) yc41_44 rfl rfl) yc41_45 rfl rfl) yc41_46 rfl rfl) yc41_47 rfl rfl) yc41_48 rfl rfl) yc41_49 rfl rfl) yc41_50 rfl rfl) yc41_51 rfl rfl) yc41_52 rfl rfl) yc41_53 rfl rfl) yc41_54 rfl rfl) yc41_55 rfl rfl) yc41_56 rfl rfl) yc41_57 rfl rfl) yc41_58 rfl rfl) yc41_59 rfl rfl) yc41_60 rfl rfl)
theorem yl41 : link 1026 true (flip 41) (read b41) yv41 ws angular41 = true :=
  linkFull yt41 yc41 (by decide +kernel)
theorem mid41 : intermediateOK angular41 = true := by decide +kernel
theorem yc138_0 : block (columnOK true (flip 138) yv41 ws angular138) 0 1 = true := by decide +kernel
theorem yc138_1 : block (columnOK true (flip 138) yv41 ws angular138) 1 1 = true := by decide +kernel
theorem yc138_2 : block (columnOK true (flip 138) yv41 ws angular138) 2 1 = true := by decide +kernel
theorem yc138_3 : block (columnOK true (flip 138) yv41 ws angular138) 3 1 = true := by decide +kernel
theorem yc138_4 : block (columnOK true (flip 138) yv41 ws angular138) 4 1 = true := by decide +kernel
theorem yc138_5 : block (columnOK true (flip 138) yv41 ws angular138) 5 1 = true := by decide +kernel
theorem yc138_6 : block (columnOK true (flip 138) yv41 ws angular138) 6 1 = true := by decide +kernel
theorem yc138_7 : block (columnOK true (flip 138) yv41 ws angular138) 7 1 = true := by decide +kernel
theorem yc138_8 : block (columnOK true (flip 138) yv41 ws angular138) 8 1 = true := by decide +kernel
theorem yc138_9 : block (columnOK true (flip 138) yv41 ws angular138) 9 1 = true := by decide +kernel
theorem yc138_10 : block (columnOK true (flip 138) yv41 ws angular138) 10 1 = true := by decide +kernel
theorem yc138_11 : block (columnOK true (flip 138) yv41 ws angular138) 11 1 = true := by decide +kernel
theorem yc138_12 : block (columnOK true (flip 138) yv41 ws angular138) 12 1 = true := by decide +kernel
theorem yc138_13 : block (columnOK true (flip 138) yv41 ws angular138) 13 1 = true := by decide +kernel
theorem yc138_14 : block (columnOK true (flip 138) yv41 ws angular138) 14 1 = true := by decide +kernel
theorem yc138_15 : block (columnOK true (flip 138) yv41 ws angular138) 15 1 = true := by decide +kernel
theorem yc138_16 : block (columnOK true (flip 138) yv41 ws angular138) 16 1 = true := by decide +kernel
theorem yc138_17 : block (columnOK true (flip 138) yv41 ws angular138) 17 1 = true := by decide +kernel
theorem yc138_18 : block (columnOK true (flip 138) yv41 ws angular138) 18 1 = true := by decide +kernel
theorem yc138_19 : block (columnOK true (flip 138) yv41 ws angular138) 19 1 = true := by decide +kernel
theorem yc138_20 : block (columnOK true (flip 138) yv41 ws angular138) 20 1 = true := by decide +kernel
theorem yc138_21 : block (columnOK true (flip 138) yv41 ws angular138) 21 1 = true := by decide +kernel
theorem yc138_22 : block (columnOK true (flip 138) yv41 ws angular138) 22 1 = true := by decide +kernel
theorem yc138_23 : block (columnOK true (flip 138) yv41 ws angular138) 23 1 = true := by decide +kernel
theorem yc138_24 : block (columnOK true (flip 138) yv41 ws angular138) 24 1 = true := by decide +kernel
theorem yc138_25 : block (columnOK true (flip 138) yv41 ws angular138) 25 1 = true := by decide +kernel
theorem yc138_26 : block (columnOK true (flip 138) yv41 ws angular138) 26 1 = true := by decide +kernel
theorem yc138_27 : block (columnOK true (flip 138) yv41 ws angular138) 27 1 = true := by decide +kernel
theorem yc138_28 : block (columnOK true (flip 138) yv41 ws angular138) 28 1 = true := by decide +kernel
theorem yc138_29 : block (columnOK true (flip 138) yv41 ws angular138) 29 1 = true := by decide +kernel
theorem yc138_30 : block (columnOK true (flip 138) yv41 ws angular138) 30 1 = true := by decide +kernel
theorem yc138_31 : block (columnOK true (flip 138) yv41 ws angular138) 31 1 = true := by decide +kernel
theorem yc138_32 : block (columnOK true (flip 138) yv41 ws angular138) 32 1 = true := by decide +kernel
theorem yc138_33 : block (columnOK true (flip 138) yv41 ws angular138) 33 1 = true := by decide +kernel
theorem yc138_34 : block (columnOK true (flip 138) yv41 ws angular138) 34 1 = true := by decide +kernel
theorem yc138_35 : block (columnOK true (flip 138) yv41 ws angular138) 35 1 = true := by decide +kernel
theorem yc138_36 : block (columnOK true (flip 138) yv41 ws angular138) 36 1 = true := by decide +kernel
theorem yc138_37 : block (columnOK true (flip 138) yv41 ws angular138) 37 1 = true := by decide +kernel
theorem yc138_38 : block (columnOK true (flip 138) yv41 ws angular138) 38 1 = true := by decide +kernel
theorem yc138_39 : block (columnOK true (flip 138) yv41 ws angular138) 39 1 = true := by decide +kernel
theorem yc138_40 : block (columnOK true (flip 138) yv41 ws angular138) 40 1 = true := by decide +kernel
theorem yc138_41 : block (columnOK true (flip 138) yv41 ws angular138) 41 1 = true := by decide +kernel
theorem yc138_42 : block (columnOK true (flip 138) yv41 ws angular138) 42 1 = true := by decide +kernel
theorem yc138_43 : block (columnOK true (flip 138) yv41 ws angular138) 43 1 = true := by decide +kernel
theorem yc138_44 : block (columnOK true (flip 138) yv41 ws angular138) 44 1 = true := by decide +kernel
theorem yc138_45 : block (columnOK true (flip 138) yv41 ws angular138) 45 1 = true := by decide +kernel
theorem yc138_46 : block (columnOK true (flip 138) yv41 ws angular138) 46 1 = true := by decide +kernel
theorem yc138_47 : block (columnOK true (flip 138) yv41 ws angular138) 47 1 = true := by decide +kernel
theorem yc138_48 : block (columnOK true (flip 138) yv41 ws angular138) 48 1 = true := by decide +kernel
theorem yc138_49 : block (columnOK true (flip 138) yv41 ws angular138) 49 1 = true := by decide +kernel
theorem yc138_50 : block (columnOK true (flip 138) yv41 ws angular138) 50 1 = true := by decide +kernel
theorem yc138_51 : block (columnOK true (flip 138) yv41 ws angular138) 51 1 = true := by decide +kernel
theorem yc138_52 : block (columnOK true (flip 138) yv41 ws angular138) 52 1 = true := by decide +kernel
theorem yc138_53 : block (columnOK true (flip 138) yv41 ws angular138) 53 1 = true := by decide +kernel
theorem yc138_54 : block (columnOK true (flip 138) yv41 ws angular138) 54 1 = true := by decide +kernel
theorem yc138_55 : block (columnOK true (flip 138) yv41 ws angular138) 55 1 = true := by decide +kernel
theorem yc138_56 : block (columnOK true (flip 138) yv41 ws angular138) 56 1 = true := by decide +kernel
theorem yc138_57 : block (columnOK true (flip 138) yv41 ws angular138) 57 1 = true := by decide +kernel
theorem yc138_58 : block (columnOK true (flip 138) yv41 ws angular138) 58 1 = true := by decide +kernel
theorem yc138_59 : block (columnOK true (flip 138) yv41 ws angular138) 59 1 = true := by decide +kernel
theorem yc138_60 : block (columnOK true (flip 138) yv41 ws angular138) 60 1 = true := by decide +kernel
theorem yc138 : every (columnOK true (flip 138) yv41 ws angular138) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc138_0 yc138_1 rfl rfl) yc138_2 rfl rfl) yc138_3 rfl rfl) yc138_4 rfl rfl) yc138_5 rfl rfl) yc138_6 rfl rfl) yc138_7 rfl rfl) yc138_8 rfl rfl) yc138_9 rfl rfl) yc138_10 rfl rfl) yc138_11 rfl rfl) yc138_12 rfl rfl) yc138_13 rfl rfl) yc138_14 rfl rfl) yc138_15 rfl rfl) yc138_16 rfl rfl) yc138_17 rfl rfl) yc138_18 rfl rfl) yc138_19 rfl rfl) yc138_20 rfl rfl) yc138_21 rfl rfl) yc138_22 rfl rfl) yc138_23 rfl rfl) yc138_24 rfl rfl) yc138_25 rfl rfl) yc138_26 rfl rfl) yc138_27 rfl rfl) yc138_28 rfl rfl) yc138_29 rfl rfl) yc138_30 rfl rfl) yc138_31 rfl rfl) yc138_32 rfl rfl) yc138_33 rfl rfl) yc138_34 rfl rfl) yc138_35 rfl rfl) yc138_36 rfl rfl) yc138_37 rfl rfl) yc138_38 rfl rfl) yc138_39 rfl rfl) yc138_40 rfl rfl) yc138_41 rfl rfl) yc138_42 rfl rfl) yc138_43 rfl rfl) yc138_44 rfl rfl) yc138_45 rfl rfl) yc138_46 rfl rfl) yc138_47 rfl rfl) yc138_48 rfl rfl) yc138_49 rfl rfl) yc138_50 rfl rfl) yc138_51 rfl rfl) yc138_52 rfl rfl) yc138_53 rfl rfl) yc138_54 rfl rfl) yc138_55 rfl rfl) yc138_56 rfl rfl) yc138_57 rfl rfl) yc138_58 rfl rfl) yc138_59 rfl rfl) yc138_60 rfl rfl)
theorem yl138 : link 1026 true (flip 138) (read b41) yv41 ws angular138 = true :=
  linkFull yt41 yc138 (by decide +kernel)
theorem mid138 : intermediateOK angular138 = true := by decide +kernel
