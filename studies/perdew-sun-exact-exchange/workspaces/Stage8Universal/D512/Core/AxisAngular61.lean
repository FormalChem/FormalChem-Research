import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a61 : Data := yReal 61
def b61 : Data := yImag 61
theorem yr61_0 : block (angChecks 61 a61 b61) 0 34 = true := angBlock_to_block 61 a61 b61 0 34 (by decide +kernel)
theorem yr61_1 : block (angChecks 61 a61 b61) 34 34 = true := angBlock_to_block 61 a61 b61 34 34 (by decide +kernel)
theorem yr61_2 : block (angChecks 61 a61 b61) 68 34 = true := angBlock_to_block 61 a61 b61 68 34 (by decide +kernel)
theorem yr61_3 : block (angChecks 61 a61 b61) 102 34 = true := angBlock_to_block 61 a61 b61 102 34 (by decide +kernel)
theorem yr61_4 : block (angChecks 61 a61 b61) 136 34 = true := angBlock_to_block 61 a61 b61 136 34 (by decide +kernel)
theorem yr61_5 : block (angChecks 61 a61 b61) 170 34 = true := angBlock_to_block 61 a61 b61 170 34 (by decide +kernel)
theorem yr61_6 : block (angChecks 61 a61 b61) 204 34 = true := angBlock_to_block 61 a61 b61 204 34 (by decide +kernel)
theorem yr61_7 : block (angChecks 61 a61 b61) 238 34 = true := angBlock_to_block 61 a61 b61 238 34 (by decide +kernel)
theorem yr61_8 : block (angChecks 61 a61 b61) 272 34 = true := angBlock_to_block 61 a61 b61 272 34 (by decide +kernel)
theorem yr61_9 : block (angChecks 61 a61 b61) 306 34 = true := angBlock_to_block 61 a61 b61 306 34 (by decide +kernel)
theorem yr61_10 : block (angChecks 61 a61 b61) 340 34 = true := angBlock_to_block 61 a61 b61 340 34 (by decide +kernel)
theorem yr61_11 : block (angChecks 61 a61 b61) 374 34 = true := angBlock_to_block 61 a61 b61 374 34 (by decide +kernel)
theorem yr61_12 : block (angChecks 61 a61 b61) 408 34 = true := angBlock_to_block 61 a61 b61 408 34 (by decide +kernel)
theorem yr61_13 : block (angChecks 61 a61 b61) 442 34 = true := angBlock_to_block 61 a61 b61 442 34 (by decide +kernel)
theorem yr61_14 : block (angChecks 61 a61 b61) 476 34 = true := angBlock_to_block 61 a61 b61 476 34 (by decide +kernel)
theorem yr61_15 : block (angChecks 61 a61 b61) 510 34 = true := angBlock_to_block 61 a61 b61 510 34 (by decide +kernel)
theorem yr61_16 : block (angChecks 61 a61 b61) 544 34 = true := angBlock_to_block 61 a61 b61 544 34 (by decide +kernel)
theorem yr61_17 : block (angChecks 61 a61 b61) 578 34 = true := angBlock_to_block 61 a61 b61 578 34 (by decide +kernel)
theorem yr61_18 : block (angChecks 61 a61 b61) 612 34 = true := angBlock_to_block 61 a61 b61 612 34 (by decide +kernel)
theorem yr61_19 : block (angChecks 61 a61 b61) 646 34 = true := angBlock_to_block 61 a61 b61 646 34 (by decide +kernel)
theorem yr61_20 : block (angChecks 61 a61 b61) 680 34 = true := angBlock_to_block 61 a61 b61 680 34 (by decide +kernel)
theorem yr61_21 : block (angChecks 61 a61 b61) 714 34 = true := angBlock_to_block 61 a61 b61 714 34 (by decide +kernel)
theorem yr61_22 : block (angChecks 61 a61 b61) 748 34 = true := angBlock_to_block 61 a61 b61 748 34 (by decide +kernel)
theorem yr61_23 : block (angChecks 61 a61 b61) 782 34 = true := angBlock_to_block 61 a61 b61 782 34 (by decide +kernel)
theorem yr61_24 : block (angChecks 61 a61 b61) 816 34 = true := angBlock_to_block 61 a61 b61 816 34 (by decide +kernel)
theorem yr61_25 : block (angChecks 61 a61 b61) 850 34 = true := angBlock_to_block 61 a61 b61 850 34 (by decide +kernel)
theorem yr61_26 : block (angChecks 61 a61 b61) 884 34 = true := angBlock_to_block 61 a61 b61 884 34 (by decide +kernel)
theorem yr61_27 : block (angChecks 61 a61 b61) 918 34 = true := angBlock_to_block 61 a61 b61 918 34 (by decide +kernel)
theorem yr61_28 : block (angChecks 61 a61 b61) 952 34 = true := angBlock_to_block 61 a61 b61 952 34 (by decide +kernel)
theorem yr61_29 : block (angChecks 61 a61 b61) 986 34 = true := angBlock_to_block 61 a61 b61 986 34 (by decide +kernel)
theorem yr61_30 : block (angChecks 61 a61 b61) 1020 6 = true := angBlock_to_block 61 a61 b61 1020 6 (by decide +kernel)
theorem yr61 : angularOK (ycell 61) (read a61) (read b61) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr61_0 yr61_1 rfl rfl) yr61_2 rfl rfl) yr61_3 rfl rfl) yr61_4 rfl rfl) yr61_5 rfl rfl) yr61_6 rfl rfl) yr61_7 rfl rfl) yr61_8 rfl rfl) yr61_9 rfl rfl) yr61_10 rfl rfl) yr61_11 rfl rfl) yr61_12 rfl rfl) yr61_13 rfl rfl) yr61_14 rfl rfl) yr61_15 rfl rfl) yr61_16 rfl rfl) yr61_17 rfl rfl) yr61_18 rfl rfl) yr61_19 rfl rfl) yr61_20 rfl rfl) yr61_21 rfl rfl) yr61_22 rfl rfl) yr61_23 rfl rfl) yr61_24 rfl rfl) yr61_25 rfl rfl) yr61_26 rfl rfl) yr61_27 rfl rfl) yr61_28 rfl rfl) yr61_29 rfl rfl) yr61_30 rfl rfl) (by decide +kernel)

def yv61 : PackedRows := yPacked 61
theorem yt61_0 : block (taylorOK (read b61) yv61) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 0 65 (by decide +kernel)
theorem yt61_1 : block (taylorOK (read b61) yv61) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 65 65 (by decide +kernel)
theorem yt61_2 : block (taylorOK (read b61) yv61) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 130 65 (by decide +kernel)
theorem yt61_3 : block (taylorOK (read b61) yv61) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 195 65 (by decide +kernel)
theorem yt61_4 : block (taylorOK (read b61) yv61) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 260 65 (by decide +kernel)
theorem yt61_5 : block (taylorOK (read b61) yv61) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 325 65 (by decide +kernel)
theorem yt61_6 : block (taylorOK (read b61) yv61) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 390 65 (by decide +kernel)
theorem yt61_7 : block (taylorOK (read b61) yv61) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 455 65 (by decide +kernel)
theorem yt61_8 : block (taylorOK (read b61) yv61) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 520 65 (by decide +kernel)
theorem yt61_9 : block (taylorOK (read b61) yv61) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 585 65 (by decide +kernel)
theorem yt61_10 : block (taylorOK (read b61) yv61) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 650 65 (by decide +kernel)
theorem yt61_11 : block (taylorOK (read b61) yv61) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 715 65 (by decide +kernel)
theorem yt61_12 : block (taylorOK (read b61) yv61) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 780 65 (by decide +kernel)
theorem yt61_13 : block (taylorOK (read b61) yv61) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 845 65 (by decide +kernel)
theorem yt61_14 : block (taylorOK (read b61) yv61) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 910 65 (by decide +kernel)
theorem yt61_15 : block (taylorOK (read b61) yv61) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b61 yv61 975 51 (by decide +kernel)
theorem yt61 : every (taylorOK (read b61) yv61) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt61_0 yt61_1 rfl rfl) yt61_2 rfl rfl) yt61_3 rfl rfl) yt61_4 rfl rfl) yt61_5 rfl rfl) yt61_6 rfl rfl) yt61_7 rfl rfl) yt61_8 rfl rfl) yt61_9 rfl rfl) yt61_10 rfl rfl) yt61_11 rfl rfl) yt61_12 rfl rfl) yt61_13 rfl rfl) yt61_14 rfl rfl) yt61_15 rfl rfl)
theorem yc61_0 : block (columnOK true (flip 61) yv61 ws angular61) 0 1 = true := by decide +kernel
theorem yc61_1 : block (columnOK true (flip 61) yv61 ws angular61) 1 1 = true := by decide +kernel
theorem yc61_2 : block (columnOK true (flip 61) yv61 ws angular61) 2 1 = true := by decide +kernel
theorem yc61_3 : block (columnOK true (flip 61) yv61 ws angular61) 3 1 = true := by decide +kernel
theorem yc61_4 : block (columnOK true (flip 61) yv61 ws angular61) 4 1 = true := by decide +kernel
theorem yc61_5 : block (columnOK true (flip 61) yv61 ws angular61) 5 1 = true := by decide +kernel
theorem yc61_6 : block (columnOK true (flip 61) yv61 ws angular61) 6 1 = true := by decide +kernel
theorem yc61_7 : block (columnOK true (flip 61) yv61 ws angular61) 7 1 = true := by decide +kernel
theorem yc61_8 : block (columnOK true (flip 61) yv61 ws angular61) 8 1 = true := by decide +kernel
theorem yc61_9 : block (columnOK true (flip 61) yv61 ws angular61) 9 1 = true := by decide +kernel
theorem yc61_10 : block (columnOK true (flip 61) yv61 ws angular61) 10 1 = true := by decide +kernel
theorem yc61_11 : block (columnOK true (flip 61) yv61 ws angular61) 11 1 = true := by decide +kernel
theorem yc61_12 : block (columnOK true (flip 61) yv61 ws angular61) 12 1 = true := by decide +kernel
theorem yc61_13 : block (columnOK true (flip 61) yv61 ws angular61) 13 1 = true := by decide +kernel
theorem yc61_14 : block (columnOK true (flip 61) yv61 ws angular61) 14 1 = true := by decide +kernel
theorem yc61_15 : block (columnOK true (flip 61) yv61 ws angular61) 15 1 = true := by decide +kernel
theorem yc61_16 : block (columnOK true (flip 61) yv61 ws angular61) 16 1 = true := by decide +kernel
theorem yc61_17 : block (columnOK true (flip 61) yv61 ws angular61) 17 1 = true := by decide +kernel
theorem yc61_18 : block (columnOK true (flip 61) yv61 ws angular61) 18 1 = true := by decide +kernel
theorem yc61_19 : block (columnOK true (flip 61) yv61 ws angular61) 19 1 = true := by decide +kernel
theorem yc61_20 : block (columnOK true (flip 61) yv61 ws angular61) 20 1 = true := by decide +kernel
theorem yc61_21 : block (columnOK true (flip 61) yv61 ws angular61) 21 1 = true := by decide +kernel
theorem yc61_22 : block (columnOK true (flip 61) yv61 ws angular61) 22 1 = true := by decide +kernel
theorem yc61_23 : block (columnOK true (flip 61) yv61 ws angular61) 23 1 = true := by decide +kernel
theorem yc61_24 : block (columnOK true (flip 61) yv61 ws angular61) 24 1 = true := by decide +kernel
theorem yc61_25 : block (columnOK true (flip 61) yv61 ws angular61) 25 1 = true := by decide +kernel
theorem yc61_26 : block (columnOK true (flip 61) yv61 ws angular61) 26 1 = true := by decide +kernel
theorem yc61_27 : block (columnOK true (flip 61) yv61 ws angular61) 27 1 = true := by decide +kernel
theorem yc61_28 : block (columnOK true (flip 61) yv61 ws angular61) 28 1 = true := by decide +kernel
theorem yc61_29 : block (columnOK true (flip 61) yv61 ws angular61) 29 1 = true := by decide +kernel
theorem yc61_30 : block (columnOK true (flip 61) yv61 ws angular61) 30 1 = true := by decide +kernel
theorem yc61_31 : block (columnOK true (flip 61) yv61 ws angular61) 31 1 = true := by decide +kernel
theorem yc61_32 : block (columnOK true (flip 61) yv61 ws angular61) 32 1 = true := by decide +kernel
theorem yc61_33 : block (columnOK true (flip 61) yv61 ws angular61) 33 1 = true := by decide +kernel
theorem yc61_34 : block (columnOK true (flip 61) yv61 ws angular61) 34 1 = true := by decide +kernel
theorem yc61_35 : block (columnOK true (flip 61) yv61 ws angular61) 35 1 = true := by decide +kernel
theorem yc61_36 : block (columnOK true (flip 61) yv61 ws angular61) 36 1 = true := by decide +kernel
theorem yc61_37 : block (columnOK true (flip 61) yv61 ws angular61) 37 1 = true := by decide +kernel
theorem yc61_38 : block (columnOK true (flip 61) yv61 ws angular61) 38 1 = true := by decide +kernel
theorem yc61_39 : block (columnOK true (flip 61) yv61 ws angular61) 39 1 = true := by decide +kernel
theorem yc61_40 : block (columnOK true (flip 61) yv61 ws angular61) 40 1 = true := by decide +kernel
theorem yc61_41 : block (columnOK true (flip 61) yv61 ws angular61) 41 1 = true := by decide +kernel
theorem yc61_42 : block (columnOK true (flip 61) yv61 ws angular61) 42 1 = true := by decide +kernel
theorem yc61_43 : block (columnOK true (flip 61) yv61 ws angular61) 43 1 = true := by decide +kernel
theorem yc61_44 : block (columnOK true (flip 61) yv61 ws angular61) 44 1 = true := by decide +kernel
theorem yc61_45 : block (columnOK true (flip 61) yv61 ws angular61) 45 1 = true := by decide +kernel
theorem yc61_46 : block (columnOK true (flip 61) yv61 ws angular61) 46 1 = true := by decide +kernel
theorem yc61_47 : block (columnOK true (flip 61) yv61 ws angular61) 47 1 = true := by decide +kernel
theorem yc61_48 : block (columnOK true (flip 61) yv61 ws angular61) 48 1 = true := by decide +kernel
theorem yc61_49 : block (columnOK true (flip 61) yv61 ws angular61) 49 1 = true := by decide +kernel
theorem yc61_50 : block (columnOK true (flip 61) yv61 ws angular61) 50 1 = true := by decide +kernel
theorem yc61_51 : block (columnOK true (flip 61) yv61 ws angular61) 51 1 = true := by decide +kernel
theorem yc61_52 : block (columnOK true (flip 61) yv61 ws angular61) 52 1 = true := by decide +kernel
theorem yc61_53 : block (columnOK true (flip 61) yv61 ws angular61) 53 1 = true := by decide +kernel
theorem yc61_54 : block (columnOK true (flip 61) yv61 ws angular61) 54 1 = true := by decide +kernel
theorem yc61_55 : block (columnOK true (flip 61) yv61 ws angular61) 55 1 = true := by decide +kernel
theorem yc61_56 : block (columnOK true (flip 61) yv61 ws angular61) 56 1 = true := by decide +kernel
theorem yc61_57 : block (columnOK true (flip 61) yv61 ws angular61) 57 1 = true := by decide +kernel
theorem yc61_58 : block (columnOK true (flip 61) yv61 ws angular61) 58 1 = true := by decide +kernel
theorem yc61_59 : block (columnOK true (flip 61) yv61 ws angular61) 59 1 = true := by decide +kernel
theorem yc61_60 : block (columnOK true (flip 61) yv61 ws angular61) 60 1 = true := by decide +kernel
theorem yc61 : every (columnOK true (flip 61) yv61 ws angular61) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc61_0 yc61_1 rfl rfl) yc61_2 rfl rfl) yc61_3 rfl rfl) yc61_4 rfl rfl) yc61_5 rfl rfl) yc61_6 rfl rfl) yc61_7 rfl rfl) yc61_8 rfl rfl) yc61_9 rfl rfl) yc61_10 rfl rfl) yc61_11 rfl rfl) yc61_12 rfl rfl) yc61_13 rfl rfl) yc61_14 rfl rfl) yc61_15 rfl rfl) yc61_16 rfl rfl) yc61_17 rfl rfl) yc61_18 rfl rfl) yc61_19 rfl rfl) yc61_20 rfl rfl) yc61_21 rfl rfl) yc61_22 rfl rfl) yc61_23 rfl rfl) yc61_24 rfl rfl) yc61_25 rfl rfl) yc61_26 rfl rfl) yc61_27 rfl rfl) yc61_28 rfl rfl) yc61_29 rfl rfl) yc61_30 rfl rfl) yc61_31 rfl rfl) yc61_32 rfl rfl) yc61_33 rfl rfl) yc61_34 rfl rfl) yc61_35 rfl rfl) yc61_36 rfl rfl) yc61_37 rfl rfl) yc61_38 rfl rfl) yc61_39 rfl rfl) yc61_40 rfl rfl) yc61_41 rfl rfl) yc61_42 rfl rfl) yc61_43 rfl rfl) yc61_44 rfl rfl) yc61_45 rfl rfl) yc61_46 rfl rfl) yc61_47 rfl rfl) yc61_48 rfl rfl) yc61_49 rfl rfl) yc61_50 rfl rfl) yc61_51 rfl rfl) yc61_52 rfl rfl) yc61_53 rfl rfl) yc61_54 rfl rfl) yc61_55 rfl rfl) yc61_56 rfl rfl) yc61_57 rfl rfl) yc61_58 rfl rfl) yc61_59 rfl rfl) yc61_60 rfl rfl)
theorem yl61 : link 1026 true (flip 61) (read b61) yv61 ws angular61 = true :=
  linkFull yt61 yc61 (by decide +kernel)
theorem mid61 : intermediateOK angular61 = true := by decide +kernel
theorem yc158_0 : block (columnOK true (flip 158) yv61 ws angular158) 0 1 = true := by decide +kernel
theorem yc158_1 : block (columnOK true (flip 158) yv61 ws angular158) 1 1 = true := by decide +kernel
theorem yc158_2 : block (columnOK true (flip 158) yv61 ws angular158) 2 1 = true := by decide +kernel
theorem yc158_3 : block (columnOK true (flip 158) yv61 ws angular158) 3 1 = true := by decide +kernel
theorem yc158_4 : block (columnOK true (flip 158) yv61 ws angular158) 4 1 = true := by decide +kernel
theorem yc158_5 : block (columnOK true (flip 158) yv61 ws angular158) 5 1 = true := by decide +kernel
theorem yc158_6 : block (columnOK true (flip 158) yv61 ws angular158) 6 1 = true := by decide +kernel
theorem yc158_7 : block (columnOK true (flip 158) yv61 ws angular158) 7 1 = true := by decide +kernel
theorem yc158_8 : block (columnOK true (flip 158) yv61 ws angular158) 8 1 = true := by decide +kernel
theorem yc158_9 : block (columnOK true (flip 158) yv61 ws angular158) 9 1 = true := by decide +kernel
theorem yc158_10 : block (columnOK true (flip 158) yv61 ws angular158) 10 1 = true := by decide +kernel
theorem yc158_11 : block (columnOK true (flip 158) yv61 ws angular158) 11 1 = true := by decide +kernel
theorem yc158_12 : block (columnOK true (flip 158) yv61 ws angular158) 12 1 = true := by decide +kernel
theorem yc158_13 : block (columnOK true (flip 158) yv61 ws angular158) 13 1 = true := by decide +kernel
theorem yc158_14 : block (columnOK true (flip 158) yv61 ws angular158) 14 1 = true := by decide +kernel
theorem yc158_15 : block (columnOK true (flip 158) yv61 ws angular158) 15 1 = true := by decide +kernel
theorem yc158_16 : block (columnOK true (flip 158) yv61 ws angular158) 16 1 = true := by decide +kernel
theorem yc158_17 : block (columnOK true (flip 158) yv61 ws angular158) 17 1 = true := by decide +kernel
theorem yc158_18 : block (columnOK true (flip 158) yv61 ws angular158) 18 1 = true := by decide +kernel
theorem yc158_19 : block (columnOK true (flip 158) yv61 ws angular158) 19 1 = true := by decide +kernel
theorem yc158_20 : block (columnOK true (flip 158) yv61 ws angular158) 20 1 = true := by decide +kernel
theorem yc158_21 : block (columnOK true (flip 158) yv61 ws angular158) 21 1 = true := by decide +kernel
theorem yc158_22 : block (columnOK true (flip 158) yv61 ws angular158) 22 1 = true := by decide +kernel
theorem yc158_23 : block (columnOK true (flip 158) yv61 ws angular158) 23 1 = true := by decide +kernel
theorem yc158_24 : block (columnOK true (flip 158) yv61 ws angular158) 24 1 = true := by decide +kernel
theorem yc158_25 : block (columnOK true (flip 158) yv61 ws angular158) 25 1 = true := by decide +kernel
theorem yc158_26 : block (columnOK true (flip 158) yv61 ws angular158) 26 1 = true := by decide +kernel
theorem yc158_27 : block (columnOK true (flip 158) yv61 ws angular158) 27 1 = true := by decide +kernel
theorem yc158_28 : block (columnOK true (flip 158) yv61 ws angular158) 28 1 = true := by decide +kernel
theorem yc158_29 : block (columnOK true (flip 158) yv61 ws angular158) 29 1 = true := by decide +kernel
theorem yc158_30 : block (columnOK true (flip 158) yv61 ws angular158) 30 1 = true := by decide +kernel
theorem yc158_31 : block (columnOK true (flip 158) yv61 ws angular158) 31 1 = true := by decide +kernel
theorem yc158_32 : block (columnOK true (flip 158) yv61 ws angular158) 32 1 = true := by decide +kernel
theorem yc158_33 : block (columnOK true (flip 158) yv61 ws angular158) 33 1 = true := by decide +kernel
theorem yc158_34 : block (columnOK true (flip 158) yv61 ws angular158) 34 1 = true := by decide +kernel
theorem yc158_35 : block (columnOK true (flip 158) yv61 ws angular158) 35 1 = true := by decide +kernel
theorem yc158_36 : block (columnOK true (flip 158) yv61 ws angular158) 36 1 = true := by decide +kernel
theorem yc158_37 : block (columnOK true (flip 158) yv61 ws angular158) 37 1 = true := by decide +kernel
theorem yc158_38 : block (columnOK true (flip 158) yv61 ws angular158) 38 1 = true := by decide +kernel
theorem yc158_39 : block (columnOK true (flip 158) yv61 ws angular158) 39 1 = true := by decide +kernel
theorem yc158_40 : block (columnOK true (flip 158) yv61 ws angular158) 40 1 = true := by decide +kernel
theorem yc158_41 : block (columnOK true (flip 158) yv61 ws angular158) 41 1 = true := by decide +kernel
theorem yc158_42 : block (columnOK true (flip 158) yv61 ws angular158) 42 1 = true := by decide +kernel
theorem yc158_43 : block (columnOK true (flip 158) yv61 ws angular158) 43 1 = true := by decide +kernel
theorem yc158_44 : block (columnOK true (flip 158) yv61 ws angular158) 44 1 = true := by decide +kernel
theorem yc158_45 : block (columnOK true (flip 158) yv61 ws angular158) 45 1 = true := by decide +kernel
theorem yc158_46 : block (columnOK true (flip 158) yv61 ws angular158) 46 1 = true := by decide +kernel
theorem yc158_47 : block (columnOK true (flip 158) yv61 ws angular158) 47 1 = true := by decide +kernel
theorem yc158_48 : block (columnOK true (flip 158) yv61 ws angular158) 48 1 = true := by decide +kernel
theorem yc158_49 : block (columnOK true (flip 158) yv61 ws angular158) 49 1 = true := by decide +kernel
theorem yc158_50 : block (columnOK true (flip 158) yv61 ws angular158) 50 1 = true := by decide +kernel
theorem yc158_51 : block (columnOK true (flip 158) yv61 ws angular158) 51 1 = true := by decide +kernel
theorem yc158_52 : block (columnOK true (flip 158) yv61 ws angular158) 52 1 = true := by decide +kernel
theorem yc158_53 : block (columnOK true (flip 158) yv61 ws angular158) 53 1 = true := by decide +kernel
theorem yc158_54 : block (columnOK true (flip 158) yv61 ws angular158) 54 1 = true := by decide +kernel
theorem yc158_55 : block (columnOK true (flip 158) yv61 ws angular158) 55 1 = true := by decide +kernel
theorem yc158_56 : block (columnOK true (flip 158) yv61 ws angular158) 56 1 = true := by decide +kernel
theorem yc158_57 : block (columnOK true (flip 158) yv61 ws angular158) 57 1 = true := by decide +kernel
theorem yc158_58 : block (columnOK true (flip 158) yv61 ws angular158) 58 1 = true := by decide +kernel
theorem yc158_59 : block (columnOK true (flip 158) yv61 ws angular158) 59 1 = true := by decide +kernel
theorem yc158_60 : block (columnOK true (flip 158) yv61 ws angular158) 60 1 = true := by decide +kernel
theorem yc158 : every (columnOK true (flip 158) yv61 ws angular158) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc158_0 yc158_1 rfl rfl) yc158_2 rfl rfl) yc158_3 rfl rfl) yc158_4 rfl rfl) yc158_5 rfl rfl) yc158_6 rfl rfl) yc158_7 rfl rfl) yc158_8 rfl rfl) yc158_9 rfl rfl) yc158_10 rfl rfl) yc158_11 rfl rfl) yc158_12 rfl rfl) yc158_13 rfl rfl) yc158_14 rfl rfl) yc158_15 rfl rfl) yc158_16 rfl rfl) yc158_17 rfl rfl) yc158_18 rfl rfl) yc158_19 rfl rfl) yc158_20 rfl rfl) yc158_21 rfl rfl) yc158_22 rfl rfl) yc158_23 rfl rfl) yc158_24 rfl rfl) yc158_25 rfl rfl) yc158_26 rfl rfl) yc158_27 rfl rfl) yc158_28 rfl rfl) yc158_29 rfl rfl) yc158_30 rfl rfl) yc158_31 rfl rfl) yc158_32 rfl rfl) yc158_33 rfl rfl) yc158_34 rfl rfl) yc158_35 rfl rfl) yc158_36 rfl rfl) yc158_37 rfl rfl) yc158_38 rfl rfl) yc158_39 rfl rfl) yc158_40 rfl rfl) yc158_41 rfl rfl) yc158_42 rfl rfl) yc158_43 rfl rfl) yc158_44 rfl rfl) yc158_45 rfl rfl) yc158_46 rfl rfl) yc158_47 rfl rfl) yc158_48 rfl rfl) yc158_49 rfl rfl) yc158_50 rfl rfl) yc158_51 rfl rfl) yc158_52 rfl rfl) yc158_53 rfl rfl) yc158_54 rfl rfl) yc158_55 rfl rfl) yc158_56 rfl rfl) yc158_57 rfl rfl) yc158_58 rfl rfl) yc158_59 rfl rfl) yc158_60 rfl rfl)
theorem yl158 : link 1026 true (flip 158) (read b61) yv61 ws angular158 = true :=
  linkFull yt61 yc158 (by decide +kernel)
theorem mid158 : intermediateOK angular158 = true := by decide +kernel
