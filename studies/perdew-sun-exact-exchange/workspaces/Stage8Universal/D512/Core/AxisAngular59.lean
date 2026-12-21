import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a59 : Data := yReal 59
def b59 : Data := yImag 59
theorem yr59_0 : block (angChecks 59 a59 b59) 0 34 = true := angBlock_to_block 59 a59 b59 0 34 (by decide +kernel)
theorem yr59_1 : block (angChecks 59 a59 b59) 34 34 = true := angBlock_to_block 59 a59 b59 34 34 (by decide +kernel)
theorem yr59_2 : block (angChecks 59 a59 b59) 68 34 = true := angBlock_to_block 59 a59 b59 68 34 (by decide +kernel)
theorem yr59_3 : block (angChecks 59 a59 b59) 102 34 = true := angBlock_to_block 59 a59 b59 102 34 (by decide +kernel)
theorem yr59_4 : block (angChecks 59 a59 b59) 136 34 = true := angBlock_to_block 59 a59 b59 136 34 (by decide +kernel)
theorem yr59_5 : block (angChecks 59 a59 b59) 170 34 = true := angBlock_to_block 59 a59 b59 170 34 (by decide +kernel)
theorem yr59_6 : block (angChecks 59 a59 b59) 204 34 = true := angBlock_to_block 59 a59 b59 204 34 (by decide +kernel)
theorem yr59_7 : block (angChecks 59 a59 b59) 238 34 = true := angBlock_to_block 59 a59 b59 238 34 (by decide +kernel)
theorem yr59_8 : block (angChecks 59 a59 b59) 272 34 = true := angBlock_to_block 59 a59 b59 272 34 (by decide +kernel)
theorem yr59_9 : block (angChecks 59 a59 b59) 306 34 = true := angBlock_to_block 59 a59 b59 306 34 (by decide +kernel)
theorem yr59_10 : block (angChecks 59 a59 b59) 340 34 = true := angBlock_to_block 59 a59 b59 340 34 (by decide +kernel)
theorem yr59_11 : block (angChecks 59 a59 b59) 374 34 = true := angBlock_to_block 59 a59 b59 374 34 (by decide +kernel)
theorem yr59_12 : block (angChecks 59 a59 b59) 408 34 = true := angBlock_to_block 59 a59 b59 408 34 (by decide +kernel)
theorem yr59_13 : block (angChecks 59 a59 b59) 442 34 = true := angBlock_to_block 59 a59 b59 442 34 (by decide +kernel)
theorem yr59_14 : block (angChecks 59 a59 b59) 476 34 = true := angBlock_to_block 59 a59 b59 476 34 (by decide +kernel)
theorem yr59_15 : block (angChecks 59 a59 b59) 510 34 = true := angBlock_to_block 59 a59 b59 510 34 (by decide +kernel)
theorem yr59_16 : block (angChecks 59 a59 b59) 544 34 = true := angBlock_to_block 59 a59 b59 544 34 (by decide +kernel)
theorem yr59_17 : block (angChecks 59 a59 b59) 578 34 = true := angBlock_to_block 59 a59 b59 578 34 (by decide +kernel)
theorem yr59_18 : block (angChecks 59 a59 b59) 612 34 = true := angBlock_to_block 59 a59 b59 612 34 (by decide +kernel)
theorem yr59_19 : block (angChecks 59 a59 b59) 646 34 = true := angBlock_to_block 59 a59 b59 646 34 (by decide +kernel)
theorem yr59_20 : block (angChecks 59 a59 b59) 680 34 = true := angBlock_to_block 59 a59 b59 680 34 (by decide +kernel)
theorem yr59_21 : block (angChecks 59 a59 b59) 714 34 = true := angBlock_to_block 59 a59 b59 714 34 (by decide +kernel)
theorem yr59_22 : block (angChecks 59 a59 b59) 748 34 = true := angBlock_to_block 59 a59 b59 748 34 (by decide +kernel)
theorem yr59_23 : block (angChecks 59 a59 b59) 782 34 = true := angBlock_to_block 59 a59 b59 782 34 (by decide +kernel)
theorem yr59_24 : block (angChecks 59 a59 b59) 816 34 = true := angBlock_to_block 59 a59 b59 816 34 (by decide +kernel)
theorem yr59_25 : block (angChecks 59 a59 b59) 850 34 = true := angBlock_to_block 59 a59 b59 850 34 (by decide +kernel)
theorem yr59_26 : block (angChecks 59 a59 b59) 884 34 = true := angBlock_to_block 59 a59 b59 884 34 (by decide +kernel)
theorem yr59_27 : block (angChecks 59 a59 b59) 918 34 = true := angBlock_to_block 59 a59 b59 918 34 (by decide +kernel)
theorem yr59_28 : block (angChecks 59 a59 b59) 952 34 = true := angBlock_to_block 59 a59 b59 952 34 (by decide +kernel)
theorem yr59_29 : block (angChecks 59 a59 b59) 986 34 = true := angBlock_to_block 59 a59 b59 986 34 (by decide +kernel)
theorem yr59_30 : block (angChecks 59 a59 b59) 1020 6 = true := angBlock_to_block 59 a59 b59 1020 6 (by decide +kernel)
theorem yr59 : angularOK (ycell 59) (read a59) (read b59) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr59_0 yr59_1 rfl rfl) yr59_2 rfl rfl) yr59_3 rfl rfl) yr59_4 rfl rfl) yr59_5 rfl rfl) yr59_6 rfl rfl) yr59_7 rfl rfl) yr59_8 rfl rfl) yr59_9 rfl rfl) yr59_10 rfl rfl) yr59_11 rfl rfl) yr59_12 rfl rfl) yr59_13 rfl rfl) yr59_14 rfl rfl) yr59_15 rfl rfl) yr59_16 rfl rfl) yr59_17 rfl rfl) yr59_18 rfl rfl) yr59_19 rfl rfl) yr59_20 rfl rfl) yr59_21 rfl rfl) yr59_22 rfl rfl) yr59_23 rfl rfl) yr59_24 rfl rfl) yr59_25 rfl rfl) yr59_26 rfl rfl) yr59_27 rfl rfl) yr59_28 rfl rfl) yr59_29 rfl rfl) yr59_30 rfl rfl) (by decide +kernel)

def yv59 : PackedRows := yPacked 59
theorem yt59_0 : block (taylorOK (read b59) yv59) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 0 65 (by decide +kernel)
theorem yt59_1 : block (taylorOK (read b59) yv59) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 65 65 (by decide +kernel)
theorem yt59_2 : block (taylorOK (read b59) yv59) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 130 65 (by decide +kernel)
theorem yt59_3 : block (taylorOK (read b59) yv59) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 195 65 (by decide +kernel)
theorem yt59_4 : block (taylorOK (read b59) yv59) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 260 65 (by decide +kernel)
theorem yt59_5 : block (taylorOK (read b59) yv59) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 325 65 (by decide +kernel)
theorem yt59_6 : block (taylorOK (read b59) yv59) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 390 65 (by decide +kernel)
theorem yt59_7 : block (taylorOK (read b59) yv59) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 455 65 (by decide +kernel)
theorem yt59_8 : block (taylorOK (read b59) yv59) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 520 65 (by decide +kernel)
theorem yt59_9 : block (taylorOK (read b59) yv59) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 585 65 (by decide +kernel)
theorem yt59_10 : block (taylorOK (read b59) yv59) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 650 65 (by decide +kernel)
theorem yt59_11 : block (taylorOK (read b59) yv59) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 715 65 (by decide +kernel)
theorem yt59_12 : block (taylorOK (read b59) yv59) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 780 65 (by decide +kernel)
theorem yt59_13 : block (taylorOK (read b59) yv59) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 845 65 (by decide +kernel)
theorem yt59_14 : block (taylorOK (read b59) yv59) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 910 65 (by decide +kernel)
theorem yt59_15 : block (taylorOK (read b59) yv59) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b59 yv59 975 51 (by decide +kernel)
theorem yt59 : every (taylorOK (read b59) yv59) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt59_0 yt59_1 rfl rfl) yt59_2 rfl rfl) yt59_3 rfl rfl) yt59_4 rfl rfl) yt59_5 rfl rfl) yt59_6 rfl rfl) yt59_7 rfl rfl) yt59_8 rfl rfl) yt59_9 rfl rfl) yt59_10 rfl rfl) yt59_11 rfl rfl) yt59_12 rfl rfl) yt59_13 rfl rfl) yt59_14 rfl rfl) yt59_15 rfl rfl)
theorem yc59_0 : block (columnOK true (flip 59) yv59 ws angular59) 0 1 = true := by decide +kernel
theorem yc59_1 : block (columnOK true (flip 59) yv59 ws angular59) 1 1 = true := by decide +kernel
theorem yc59_2 : block (columnOK true (flip 59) yv59 ws angular59) 2 1 = true := by decide +kernel
theorem yc59_3 : block (columnOK true (flip 59) yv59 ws angular59) 3 1 = true := by decide +kernel
theorem yc59_4 : block (columnOK true (flip 59) yv59 ws angular59) 4 1 = true := by decide +kernel
theorem yc59_5 : block (columnOK true (flip 59) yv59 ws angular59) 5 1 = true := by decide +kernel
theorem yc59_6 : block (columnOK true (flip 59) yv59 ws angular59) 6 1 = true := by decide +kernel
theorem yc59_7 : block (columnOK true (flip 59) yv59 ws angular59) 7 1 = true := by decide +kernel
theorem yc59_8 : block (columnOK true (flip 59) yv59 ws angular59) 8 1 = true := by decide +kernel
theorem yc59_9 : block (columnOK true (flip 59) yv59 ws angular59) 9 1 = true := by decide +kernel
theorem yc59_10 : block (columnOK true (flip 59) yv59 ws angular59) 10 1 = true := by decide +kernel
theorem yc59_11 : block (columnOK true (flip 59) yv59 ws angular59) 11 1 = true := by decide +kernel
theorem yc59_12 : block (columnOK true (flip 59) yv59 ws angular59) 12 1 = true := by decide +kernel
theorem yc59_13 : block (columnOK true (flip 59) yv59 ws angular59) 13 1 = true := by decide +kernel
theorem yc59_14 : block (columnOK true (flip 59) yv59 ws angular59) 14 1 = true := by decide +kernel
theorem yc59_15 : block (columnOK true (flip 59) yv59 ws angular59) 15 1 = true := by decide +kernel
theorem yc59_16 : block (columnOK true (flip 59) yv59 ws angular59) 16 1 = true := by decide +kernel
theorem yc59_17 : block (columnOK true (flip 59) yv59 ws angular59) 17 1 = true := by decide +kernel
theorem yc59_18 : block (columnOK true (flip 59) yv59 ws angular59) 18 1 = true := by decide +kernel
theorem yc59_19 : block (columnOK true (flip 59) yv59 ws angular59) 19 1 = true := by decide +kernel
theorem yc59_20 : block (columnOK true (flip 59) yv59 ws angular59) 20 1 = true := by decide +kernel
theorem yc59_21 : block (columnOK true (flip 59) yv59 ws angular59) 21 1 = true := by decide +kernel
theorem yc59_22 : block (columnOK true (flip 59) yv59 ws angular59) 22 1 = true := by decide +kernel
theorem yc59_23 : block (columnOK true (flip 59) yv59 ws angular59) 23 1 = true := by decide +kernel
theorem yc59_24 : block (columnOK true (flip 59) yv59 ws angular59) 24 1 = true := by decide +kernel
theorem yc59_25 : block (columnOK true (flip 59) yv59 ws angular59) 25 1 = true := by decide +kernel
theorem yc59_26 : block (columnOK true (flip 59) yv59 ws angular59) 26 1 = true := by decide +kernel
theorem yc59_27 : block (columnOK true (flip 59) yv59 ws angular59) 27 1 = true := by decide +kernel
theorem yc59_28 : block (columnOK true (flip 59) yv59 ws angular59) 28 1 = true := by decide +kernel
theorem yc59_29 : block (columnOK true (flip 59) yv59 ws angular59) 29 1 = true := by decide +kernel
theorem yc59_30 : block (columnOK true (flip 59) yv59 ws angular59) 30 1 = true := by decide +kernel
theorem yc59_31 : block (columnOK true (flip 59) yv59 ws angular59) 31 1 = true := by decide +kernel
theorem yc59_32 : block (columnOK true (flip 59) yv59 ws angular59) 32 1 = true := by decide +kernel
theorem yc59_33 : block (columnOK true (flip 59) yv59 ws angular59) 33 1 = true := by decide +kernel
theorem yc59_34 : block (columnOK true (flip 59) yv59 ws angular59) 34 1 = true := by decide +kernel
theorem yc59_35 : block (columnOK true (flip 59) yv59 ws angular59) 35 1 = true := by decide +kernel
theorem yc59_36 : block (columnOK true (flip 59) yv59 ws angular59) 36 1 = true := by decide +kernel
theorem yc59_37 : block (columnOK true (flip 59) yv59 ws angular59) 37 1 = true := by decide +kernel
theorem yc59_38 : block (columnOK true (flip 59) yv59 ws angular59) 38 1 = true := by decide +kernel
theorem yc59_39 : block (columnOK true (flip 59) yv59 ws angular59) 39 1 = true := by decide +kernel
theorem yc59_40 : block (columnOK true (flip 59) yv59 ws angular59) 40 1 = true := by decide +kernel
theorem yc59_41 : block (columnOK true (flip 59) yv59 ws angular59) 41 1 = true := by decide +kernel
theorem yc59_42 : block (columnOK true (flip 59) yv59 ws angular59) 42 1 = true := by decide +kernel
theorem yc59_43 : block (columnOK true (flip 59) yv59 ws angular59) 43 1 = true := by decide +kernel
theorem yc59_44 : block (columnOK true (flip 59) yv59 ws angular59) 44 1 = true := by decide +kernel
theorem yc59_45 : block (columnOK true (flip 59) yv59 ws angular59) 45 1 = true := by decide +kernel
theorem yc59_46 : block (columnOK true (flip 59) yv59 ws angular59) 46 1 = true := by decide +kernel
theorem yc59_47 : block (columnOK true (flip 59) yv59 ws angular59) 47 1 = true := by decide +kernel
theorem yc59_48 : block (columnOK true (flip 59) yv59 ws angular59) 48 1 = true := by decide +kernel
theorem yc59_49 : block (columnOK true (flip 59) yv59 ws angular59) 49 1 = true := by decide +kernel
theorem yc59_50 : block (columnOK true (flip 59) yv59 ws angular59) 50 1 = true := by decide +kernel
theorem yc59_51 : block (columnOK true (flip 59) yv59 ws angular59) 51 1 = true := by decide +kernel
theorem yc59_52 : block (columnOK true (flip 59) yv59 ws angular59) 52 1 = true := by decide +kernel
theorem yc59_53 : block (columnOK true (flip 59) yv59 ws angular59) 53 1 = true := by decide +kernel
theorem yc59_54 : block (columnOK true (flip 59) yv59 ws angular59) 54 1 = true := by decide +kernel
theorem yc59_55 : block (columnOK true (flip 59) yv59 ws angular59) 55 1 = true := by decide +kernel
theorem yc59_56 : block (columnOK true (flip 59) yv59 ws angular59) 56 1 = true := by decide +kernel
theorem yc59_57 : block (columnOK true (flip 59) yv59 ws angular59) 57 1 = true := by decide +kernel
theorem yc59_58 : block (columnOK true (flip 59) yv59 ws angular59) 58 1 = true := by decide +kernel
theorem yc59_59 : block (columnOK true (flip 59) yv59 ws angular59) 59 1 = true := by decide +kernel
theorem yc59_60 : block (columnOK true (flip 59) yv59 ws angular59) 60 1 = true := by decide +kernel
theorem yc59 : every (columnOK true (flip 59) yv59 ws angular59) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc59_0 yc59_1 rfl rfl) yc59_2 rfl rfl) yc59_3 rfl rfl) yc59_4 rfl rfl) yc59_5 rfl rfl) yc59_6 rfl rfl) yc59_7 rfl rfl) yc59_8 rfl rfl) yc59_9 rfl rfl) yc59_10 rfl rfl) yc59_11 rfl rfl) yc59_12 rfl rfl) yc59_13 rfl rfl) yc59_14 rfl rfl) yc59_15 rfl rfl) yc59_16 rfl rfl) yc59_17 rfl rfl) yc59_18 rfl rfl) yc59_19 rfl rfl) yc59_20 rfl rfl) yc59_21 rfl rfl) yc59_22 rfl rfl) yc59_23 rfl rfl) yc59_24 rfl rfl) yc59_25 rfl rfl) yc59_26 rfl rfl) yc59_27 rfl rfl) yc59_28 rfl rfl) yc59_29 rfl rfl) yc59_30 rfl rfl) yc59_31 rfl rfl) yc59_32 rfl rfl) yc59_33 rfl rfl) yc59_34 rfl rfl) yc59_35 rfl rfl) yc59_36 rfl rfl) yc59_37 rfl rfl) yc59_38 rfl rfl) yc59_39 rfl rfl) yc59_40 rfl rfl) yc59_41 rfl rfl) yc59_42 rfl rfl) yc59_43 rfl rfl) yc59_44 rfl rfl) yc59_45 rfl rfl) yc59_46 rfl rfl) yc59_47 rfl rfl) yc59_48 rfl rfl) yc59_49 rfl rfl) yc59_50 rfl rfl) yc59_51 rfl rfl) yc59_52 rfl rfl) yc59_53 rfl rfl) yc59_54 rfl rfl) yc59_55 rfl rfl) yc59_56 rfl rfl) yc59_57 rfl rfl) yc59_58 rfl rfl) yc59_59 rfl rfl) yc59_60 rfl rfl)
theorem yl59 : link 1026 true (flip 59) (read b59) yv59 ws angular59 = true :=
  linkFull yt59 yc59 (by decide +kernel)
theorem mid59 : intermediateOK angular59 = true := by decide +kernel
theorem yc156_0 : block (columnOK true (flip 156) yv59 ws angular156) 0 1 = true := by decide +kernel
theorem yc156_1 : block (columnOK true (flip 156) yv59 ws angular156) 1 1 = true := by decide +kernel
theorem yc156_2 : block (columnOK true (flip 156) yv59 ws angular156) 2 1 = true := by decide +kernel
theorem yc156_3 : block (columnOK true (flip 156) yv59 ws angular156) 3 1 = true := by decide +kernel
theorem yc156_4 : block (columnOK true (flip 156) yv59 ws angular156) 4 1 = true := by decide +kernel
theorem yc156_5 : block (columnOK true (flip 156) yv59 ws angular156) 5 1 = true := by decide +kernel
theorem yc156_6 : block (columnOK true (flip 156) yv59 ws angular156) 6 1 = true := by decide +kernel
theorem yc156_7 : block (columnOK true (flip 156) yv59 ws angular156) 7 1 = true := by decide +kernel
theorem yc156_8 : block (columnOK true (flip 156) yv59 ws angular156) 8 1 = true := by decide +kernel
theorem yc156_9 : block (columnOK true (flip 156) yv59 ws angular156) 9 1 = true := by decide +kernel
theorem yc156_10 : block (columnOK true (flip 156) yv59 ws angular156) 10 1 = true := by decide +kernel
theorem yc156_11 : block (columnOK true (flip 156) yv59 ws angular156) 11 1 = true := by decide +kernel
theorem yc156_12 : block (columnOK true (flip 156) yv59 ws angular156) 12 1 = true := by decide +kernel
theorem yc156_13 : block (columnOK true (flip 156) yv59 ws angular156) 13 1 = true := by decide +kernel
theorem yc156_14 : block (columnOK true (flip 156) yv59 ws angular156) 14 1 = true := by decide +kernel
theorem yc156_15 : block (columnOK true (flip 156) yv59 ws angular156) 15 1 = true := by decide +kernel
theorem yc156_16 : block (columnOK true (flip 156) yv59 ws angular156) 16 1 = true := by decide +kernel
theorem yc156_17 : block (columnOK true (flip 156) yv59 ws angular156) 17 1 = true := by decide +kernel
theorem yc156_18 : block (columnOK true (flip 156) yv59 ws angular156) 18 1 = true := by decide +kernel
theorem yc156_19 : block (columnOK true (flip 156) yv59 ws angular156) 19 1 = true := by decide +kernel
theorem yc156_20 : block (columnOK true (flip 156) yv59 ws angular156) 20 1 = true := by decide +kernel
theorem yc156_21 : block (columnOK true (flip 156) yv59 ws angular156) 21 1 = true := by decide +kernel
theorem yc156_22 : block (columnOK true (flip 156) yv59 ws angular156) 22 1 = true := by decide +kernel
theorem yc156_23 : block (columnOK true (flip 156) yv59 ws angular156) 23 1 = true := by decide +kernel
theorem yc156_24 : block (columnOK true (flip 156) yv59 ws angular156) 24 1 = true := by decide +kernel
theorem yc156_25 : block (columnOK true (flip 156) yv59 ws angular156) 25 1 = true := by decide +kernel
theorem yc156_26 : block (columnOK true (flip 156) yv59 ws angular156) 26 1 = true := by decide +kernel
theorem yc156_27 : block (columnOK true (flip 156) yv59 ws angular156) 27 1 = true := by decide +kernel
theorem yc156_28 : block (columnOK true (flip 156) yv59 ws angular156) 28 1 = true := by decide +kernel
theorem yc156_29 : block (columnOK true (flip 156) yv59 ws angular156) 29 1 = true := by decide +kernel
theorem yc156_30 : block (columnOK true (flip 156) yv59 ws angular156) 30 1 = true := by decide +kernel
theorem yc156_31 : block (columnOK true (flip 156) yv59 ws angular156) 31 1 = true := by decide +kernel
theorem yc156_32 : block (columnOK true (flip 156) yv59 ws angular156) 32 1 = true := by decide +kernel
theorem yc156_33 : block (columnOK true (flip 156) yv59 ws angular156) 33 1 = true := by decide +kernel
theorem yc156_34 : block (columnOK true (flip 156) yv59 ws angular156) 34 1 = true := by decide +kernel
theorem yc156_35 : block (columnOK true (flip 156) yv59 ws angular156) 35 1 = true := by decide +kernel
theorem yc156_36 : block (columnOK true (flip 156) yv59 ws angular156) 36 1 = true := by decide +kernel
theorem yc156_37 : block (columnOK true (flip 156) yv59 ws angular156) 37 1 = true := by decide +kernel
theorem yc156_38 : block (columnOK true (flip 156) yv59 ws angular156) 38 1 = true := by decide +kernel
theorem yc156_39 : block (columnOK true (flip 156) yv59 ws angular156) 39 1 = true := by decide +kernel
theorem yc156_40 : block (columnOK true (flip 156) yv59 ws angular156) 40 1 = true := by decide +kernel
theorem yc156_41 : block (columnOK true (flip 156) yv59 ws angular156) 41 1 = true := by decide +kernel
theorem yc156_42 : block (columnOK true (flip 156) yv59 ws angular156) 42 1 = true := by decide +kernel
theorem yc156_43 : block (columnOK true (flip 156) yv59 ws angular156) 43 1 = true := by decide +kernel
theorem yc156_44 : block (columnOK true (flip 156) yv59 ws angular156) 44 1 = true := by decide +kernel
theorem yc156_45 : block (columnOK true (flip 156) yv59 ws angular156) 45 1 = true := by decide +kernel
theorem yc156_46 : block (columnOK true (flip 156) yv59 ws angular156) 46 1 = true := by decide +kernel
theorem yc156_47 : block (columnOK true (flip 156) yv59 ws angular156) 47 1 = true := by decide +kernel
theorem yc156_48 : block (columnOK true (flip 156) yv59 ws angular156) 48 1 = true := by decide +kernel
theorem yc156_49 : block (columnOK true (flip 156) yv59 ws angular156) 49 1 = true := by decide +kernel
theorem yc156_50 : block (columnOK true (flip 156) yv59 ws angular156) 50 1 = true := by decide +kernel
theorem yc156_51 : block (columnOK true (flip 156) yv59 ws angular156) 51 1 = true := by decide +kernel
theorem yc156_52 : block (columnOK true (flip 156) yv59 ws angular156) 52 1 = true := by decide +kernel
theorem yc156_53 : block (columnOK true (flip 156) yv59 ws angular156) 53 1 = true := by decide +kernel
theorem yc156_54 : block (columnOK true (flip 156) yv59 ws angular156) 54 1 = true := by decide +kernel
theorem yc156_55 : block (columnOK true (flip 156) yv59 ws angular156) 55 1 = true := by decide +kernel
theorem yc156_56 : block (columnOK true (flip 156) yv59 ws angular156) 56 1 = true := by decide +kernel
theorem yc156_57 : block (columnOK true (flip 156) yv59 ws angular156) 57 1 = true := by decide +kernel
theorem yc156_58 : block (columnOK true (flip 156) yv59 ws angular156) 58 1 = true := by decide +kernel
theorem yc156_59 : block (columnOK true (flip 156) yv59 ws angular156) 59 1 = true := by decide +kernel
theorem yc156_60 : block (columnOK true (flip 156) yv59 ws angular156) 60 1 = true := by decide +kernel
theorem yc156 : every (columnOK true (flip 156) yv59 ws angular156) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc156_0 yc156_1 rfl rfl) yc156_2 rfl rfl) yc156_3 rfl rfl) yc156_4 rfl rfl) yc156_5 rfl rfl) yc156_6 rfl rfl) yc156_7 rfl rfl) yc156_8 rfl rfl) yc156_9 rfl rfl) yc156_10 rfl rfl) yc156_11 rfl rfl) yc156_12 rfl rfl) yc156_13 rfl rfl) yc156_14 rfl rfl) yc156_15 rfl rfl) yc156_16 rfl rfl) yc156_17 rfl rfl) yc156_18 rfl rfl) yc156_19 rfl rfl) yc156_20 rfl rfl) yc156_21 rfl rfl) yc156_22 rfl rfl) yc156_23 rfl rfl) yc156_24 rfl rfl) yc156_25 rfl rfl) yc156_26 rfl rfl) yc156_27 rfl rfl) yc156_28 rfl rfl) yc156_29 rfl rfl) yc156_30 rfl rfl) yc156_31 rfl rfl) yc156_32 rfl rfl) yc156_33 rfl rfl) yc156_34 rfl rfl) yc156_35 rfl rfl) yc156_36 rfl rfl) yc156_37 rfl rfl) yc156_38 rfl rfl) yc156_39 rfl rfl) yc156_40 rfl rfl) yc156_41 rfl rfl) yc156_42 rfl rfl) yc156_43 rfl rfl) yc156_44 rfl rfl) yc156_45 rfl rfl) yc156_46 rfl rfl) yc156_47 rfl rfl) yc156_48 rfl rfl) yc156_49 rfl rfl) yc156_50 rfl rfl) yc156_51 rfl rfl) yc156_52 rfl rfl) yc156_53 rfl rfl) yc156_54 rfl rfl) yc156_55 rfl rfl) yc156_56 rfl rfl) yc156_57 rfl rfl) yc156_58 rfl rfl) yc156_59 rfl rfl) yc156_60 rfl rfl)
theorem yl156 : link 1026 true (flip 156) (read b59) yv59 ws angular156 = true :=
  linkFull yt59 yc156 (by decide +kernel)
theorem mid156 : intermediateOK angular156 = true := by decide +kernel
