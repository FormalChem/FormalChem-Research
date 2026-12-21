import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a8 : Data := yReal 8
def b8 : Data := yImag 8
theorem yr8_0 : block (angChecks 8 a8 b8) 0 34 = true := angBlock_to_block 8 a8 b8 0 34 (by decide +kernel)
theorem yr8_1 : block (angChecks 8 a8 b8) 34 34 = true := angBlock_to_block 8 a8 b8 34 34 (by decide +kernel)
theorem yr8_2 : block (angChecks 8 a8 b8) 68 34 = true := angBlock_to_block 8 a8 b8 68 34 (by decide +kernel)
theorem yr8_3 : block (angChecks 8 a8 b8) 102 34 = true := angBlock_to_block 8 a8 b8 102 34 (by decide +kernel)
theorem yr8_4 : block (angChecks 8 a8 b8) 136 34 = true := angBlock_to_block 8 a8 b8 136 34 (by decide +kernel)
theorem yr8_5 : block (angChecks 8 a8 b8) 170 34 = true := angBlock_to_block 8 a8 b8 170 34 (by decide +kernel)
theorem yr8_6 : block (angChecks 8 a8 b8) 204 34 = true := angBlock_to_block 8 a8 b8 204 34 (by decide +kernel)
theorem yr8_7 : block (angChecks 8 a8 b8) 238 34 = true := angBlock_to_block 8 a8 b8 238 34 (by decide +kernel)
theorem yr8_8 : block (angChecks 8 a8 b8) 272 34 = true := angBlock_to_block 8 a8 b8 272 34 (by decide +kernel)
theorem yr8_9 : block (angChecks 8 a8 b8) 306 34 = true := angBlock_to_block 8 a8 b8 306 34 (by decide +kernel)
theorem yr8_10 : block (angChecks 8 a8 b8) 340 34 = true := angBlock_to_block 8 a8 b8 340 34 (by decide +kernel)
theorem yr8_11 : block (angChecks 8 a8 b8) 374 34 = true := angBlock_to_block 8 a8 b8 374 34 (by decide +kernel)
theorem yr8_12 : block (angChecks 8 a8 b8) 408 34 = true := angBlock_to_block 8 a8 b8 408 34 (by decide +kernel)
theorem yr8_13 : block (angChecks 8 a8 b8) 442 34 = true := angBlock_to_block 8 a8 b8 442 34 (by decide +kernel)
theorem yr8_14 : block (angChecks 8 a8 b8) 476 34 = true := angBlock_to_block 8 a8 b8 476 34 (by decide +kernel)
theorem yr8_15 : block (angChecks 8 a8 b8) 510 34 = true := angBlock_to_block 8 a8 b8 510 34 (by decide +kernel)
theorem yr8_16 : block (angChecks 8 a8 b8) 544 34 = true := angBlock_to_block 8 a8 b8 544 34 (by decide +kernel)
theorem yr8_17 : block (angChecks 8 a8 b8) 578 34 = true := angBlock_to_block 8 a8 b8 578 34 (by decide +kernel)
theorem yr8_18 : block (angChecks 8 a8 b8) 612 34 = true := angBlock_to_block 8 a8 b8 612 34 (by decide +kernel)
theorem yr8_19 : block (angChecks 8 a8 b8) 646 34 = true := angBlock_to_block 8 a8 b8 646 34 (by decide +kernel)
theorem yr8_20 : block (angChecks 8 a8 b8) 680 34 = true := angBlock_to_block 8 a8 b8 680 34 (by decide +kernel)
theorem yr8_21 : block (angChecks 8 a8 b8) 714 34 = true := angBlock_to_block 8 a8 b8 714 34 (by decide +kernel)
theorem yr8_22 : block (angChecks 8 a8 b8) 748 34 = true := angBlock_to_block 8 a8 b8 748 34 (by decide +kernel)
theorem yr8_23 : block (angChecks 8 a8 b8) 782 34 = true := angBlock_to_block 8 a8 b8 782 34 (by decide +kernel)
theorem yr8_24 : block (angChecks 8 a8 b8) 816 34 = true := angBlock_to_block 8 a8 b8 816 34 (by decide +kernel)
theorem yr8_25 : block (angChecks 8 a8 b8) 850 34 = true := angBlock_to_block 8 a8 b8 850 34 (by decide +kernel)
theorem yr8_26 : block (angChecks 8 a8 b8) 884 34 = true := angBlock_to_block 8 a8 b8 884 34 (by decide +kernel)
theorem yr8_27 : block (angChecks 8 a8 b8) 918 34 = true := angBlock_to_block 8 a8 b8 918 34 (by decide +kernel)
theorem yr8_28 : block (angChecks 8 a8 b8) 952 34 = true := angBlock_to_block 8 a8 b8 952 34 (by decide +kernel)
theorem yr8_29 : block (angChecks 8 a8 b8) 986 34 = true := angBlock_to_block 8 a8 b8 986 34 (by decide +kernel)
theorem yr8_30 : block (angChecks 8 a8 b8) 1020 6 = true := angBlock_to_block 8 a8 b8 1020 6 (by decide +kernel)
theorem yr8 : angularOK (ycell 8) (read a8) (read b8) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr8_0 yr8_1 rfl rfl) yr8_2 rfl rfl) yr8_3 rfl rfl) yr8_4 rfl rfl) yr8_5 rfl rfl) yr8_6 rfl rfl) yr8_7 rfl rfl) yr8_8 rfl rfl) yr8_9 rfl rfl) yr8_10 rfl rfl) yr8_11 rfl rfl) yr8_12 rfl rfl) yr8_13 rfl rfl) yr8_14 rfl rfl) yr8_15 rfl rfl) yr8_16 rfl rfl) yr8_17 rfl rfl) yr8_18 rfl rfl) yr8_19 rfl rfl) yr8_20 rfl rfl) yr8_21 rfl rfl) yr8_22 rfl rfl) yr8_23 rfl rfl) yr8_24 rfl rfl) yr8_25 rfl rfl) yr8_26 rfl rfl) yr8_27 rfl rfl) yr8_28 rfl rfl) yr8_29 rfl rfl) yr8_30 rfl rfl) (by decide +kernel)

def yv8 : PackedRows := yPacked 8
theorem yt8_0 : block (taylorOK (read b8) yv8) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 0 65 (by decide +kernel)
theorem yt8_1 : block (taylorOK (read b8) yv8) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 65 65 (by decide +kernel)
theorem yt8_2 : block (taylorOK (read b8) yv8) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 130 65 (by decide +kernel)
theorem yt8_3 : block (taylorOK (read b8) yv8) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 195 65 (by decide +kernel)
theorem yt8_4 : block (taylorOK (read b8) yv8) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 260 65 (by decide +kernel)
theorem yt8_5 : block (taylorOK (read b8) yv8) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 325 65 (by decide +kernel)
theorem yt8_6 : block (taylorOK (read b8) yv8) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 390 65 (by decide +kernel)
theorem yt8_7 : block (taylorOK (read b8) yv8) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 455 65 (by decide +kernel)
theorem yt8_8 : block (taylorOK (read b8) yv8) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 520 65 (by decide +kernel)
theorem yt8_9 : block (taylorOK (read b8) yv8) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 585 65 (by decide +kernel)
theorem yt8_10 : block (taylorOK (read b8) yv8) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 650 65 (by decide +kernel)
theorem yt8_11 : block (taylorOK (read b8) yv8) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 715 65 (by decide +kernel)
theorem yt8_12 : block (taylorOK (read b8) yv8) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 780 65 (by decide +kernel)
theorem yt8_13 : block (taylorOK (read b8) yv8) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 845 65 (by decide +kernel)
theorem yt8_14 : block (taylorOK (read b8) yv8) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 910 65 (by decide +kernel)
theorem yt8_15 : block (taylorOK (read b8) yv8) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b8 yv8 975 51 (by decide +kernel)
theorem yt8 : every (taylorOK (read b8) yv8) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt8_0 yt8_1 rfl rfl) yt8_2 rfl rfl) yt8_3 rfl rfl) yt8_4 rfl rfl) yt8_5 rfl rfl) yt8_6 rfl rfl) yt8_7 rfl rfl) yt8_8 rfl rfl) yt8_9 rfl rfl) yt8_10 rfl rfl) yt8_11 rfl rfl) yt8_12 rfl rfl) yt8_13 rfl rfl) yt8_14 rfl rfl) yt8_15 rfl rfl)
theorem yc8_0 : block (columnOK true (flip 8) yv8 ws angular8) 0 1 = true := by decide +kernel
theorem yc8_1 : block (columnOK true (flip 8) yv8 ws angular8) 1 1 = true := by decide +kernel
theorem yc8_2 : block (columnOK true (flip 8) yv8 ws angular8) 2 1 = true := by decide +kernel
theorem yc8_3 : block (columnOK true (flip 8) yv8 ws angular8) 3 1 = true := by decide +kernel
theorem yc8_4 : block (columnOK true (flip 8) yv8 ws angular8) 4 1 = true := by decide +kernel
theorem yc8_5 : block (columnOK true (flip 8) yv8 ws angular8) 5 1 = true := by decide +kernel
theorem yc8_6 : block (columnOK true (flip 8) yv8 ws angular8) 6 1 = true := by decide +kernel
theorem yc8_7 : block (columnOK true (flip 8) yv8 ws angular8) 7 1 = true := by decide +kernel
theorem yc8_8 : block (columnOK true (flip 8) yv8 ws angular8) 8 1 = true := by decide +kernel
theorem yc8_9 : block (columnOK true (flip 8) yv8 ws angular8) 9 1 = true := by decide +kernel
theorem yc8_10 : block (columnOK true (flip 8) yv8 ws angular8) 10 1 = true := by decide +kernel
theorem yc8_11 : block (columnOK true (flip 8) yv8 ws angular8) 11 1 = true := by decide +kernel
theorem yc8_12 : block (columnOK true (flip 8) yv8 ws angular8) 12 1 = true := by decide +kernel
theorem yc8_13 : block (columnOK true (flip 8) yv8 ws angular8) 13 1 = true := by decide +kernel
theorem yc8_14 : block (columnOK true (flip 8) yv8 ws angular8) 14 1 = true := by decide +kernel
theorem yc8_15 : block (columnOK true (flip 8) yv8 ws angular8) 15 1 = true := by decide +kernel
theorem yc8_16 : block (columnOK true (flip 8) yv8 ws angular8) 16 1 = true := by decide +kernel
theorem yc8_17 : block (columnOK true (flip 8) yv8 ws angular8) 17 1 = true := by decide +kernel
theorem yc8_18 : block (columnOK true (flip 8) yv8 ws angular8) 18 1 = true := by decide +kernel
theorem yc8_19 : block (columnOK true (flip 8) yv8 ws angular8) 19 1 = true := by decide +kernel
theorem yc8_20 : block (columnOK true (flip 8) yv8 ws angular8) 20 1 = true := by decide +kernel
theorem yc8_21 : block (columnOK true (flip 8) yv8 ws angular8) 21 1 = true := by decide +kernel
theorem yc8_22 : block (columnOK true (flip 8) yv8 ws angular8) 22 1 = true := by decide +kernel
theorem yc8_23 : block (columnOK true (flip 8) yv8 ws angular8) 23 1 = true := by decide +kernel
theorem yc8_24 : block (columnOK true (flip 8) yv8 ws angular8) 24 1 = true := by decide +kernel
theorem yc8_25 : block (columnOK true (flip 8) yv8 ws angular8) 25 1 = true := by decide +kernel
theorem yc8_26 : block (columnOK true (flip 8) yv8 ws angular8) 26 1 = true := by decide +kernel
theorem yc8_27 : block (columnOK true (flip 8) yv8 ws angular8) 27 1 = true := by decide +kernel
theorem yc8_28 : block (columnOK true (flip 8) yv8 ws angular8) 28 1 = true := by decide +kernel
theorem yc8_29 : block (columnOK true (flip 8) yv8 ws angular8) 29 1 = true := by decide +kernel
theorem yc8_30 : block (columnOK true (flip 8) yv8 ws angular8) 30 1 = true := by decide +kernel
theorem yc8_31 : block (columnOK true (flip 8) yv8 ws angular8) 31 1 = true := by decide +kernel
theorem yc8_32 : block (columnOK true (flip 8) yv8 ws angular8) 32 1 = true := by decide +kernel
theorem yc8_33 : block (columnOK true (flip 8) yv8 ws angular8) 33 1 = true := by decide +kernel
theorem yc8_34 : block (columnOK true (flip 8) yv8 ws angular8) 34 1 = true := by decide +kernel
theorem yc8_35 : block (columnOK true (flip 8) yv8 ws angular8) 35 1 = true := by decide +kernel
theorem yc8_36 : block (columnOK true (flip 8) yv8 ws angular8) 36 1 = true := by decide +kernel
theorem yc8_37 : block (columnOK true (flip 8) yv8 ws angular8) 37 1 = true := by decide +kernel
theorem yc8_38 : block (columnOK true (flip 8) yv8 ws angular8) 38 1 = true := by decide +kernel
theorem yc8_39 : block (columnOK true (flip 8) yv8 ws angular8) 39 1 = true := by decide +kernel
theorem yc8_40 : block (columnOK true (flip 8) yv8 ws angular8) 40 1 = true := by decide +kernel
theorem yc8_41 : block (columnOK true (flip 8) yv8 ws angular8) 41 1 = true := by decide +kernel
theorem yc8_42 : block (columnOK true (flip 8) yv8 ws angular8) 42 1 = true := by decide +kernel
theorem yc8_43 : block (columnOK true (flip 8) yv8 ws angular8) 43 1 = true := by decide +kernel
theorem yc8_44 : block (columnOK true (flip 8) yv8 ws angular8) 44 1 = true := by decide +kernel
theorem yc8_45 : block (columnOK true (flip 8) yv8 ws angular8) 45 1 = true := by decide +kernel
theorem yc8_46 : block (columnOK true (flip 8) yv8 ws angular8) 46 1 = true := by decide +kernel
theorem yc8_47 : block (columnOK true (flip 8) yv8 ws angular8) 47 1 = true := by decide +kernel
theorem yc8_48 : block (columnOK true (flip 8) yv8 ws angular8) 48 1 = true := by decide +kernel
theorem yc8_49 : block (columnOK true (flip 8) yv8 ws angular8) 49 1 = true := by decide +kernel
theorem yc8_50 : block (columnOK true (flip 8) yv8 ws angular8) 50 1 = true := by decide +kernel
theorem yc8_51 : block (columnOK true (flip 8) yv8 ws angular8) 51 1 = true := by decide +kernel
theorem yc8_52 : block (columnOK true (flip 8) yv8 ws angular8) 52 1 = true := by decide +kernel
theorem yc8_53 : block (columnOK true (flip 8) yv8 ws angular8) 53 1 = true := by decide +kernel
theorem yc8_54 : block (columnOK true (flip 8) yv8 ws angular8) 54 1 = true := by decide +kernel
theorem yc8_55 : block (columnOK true (flip 8) yv8 ws angular8) 55 1 = true := by decide +kernel
theorem yc8_56 : block (columnOK true (flip 8) yv8 ws angular8) 56 1 = true := by decide +kernel
theorem yc8_57 : block (columnOK true (flip 8) yv8 ws angular8) 57 1 = true := by decide +kernel
theorem yc8_58 : block (columnOK true (flip 8) yv8 ws angular8) 58 1 = true := by decide +kernel
theorem yc8_59 : block (columnOK true (flip 8) yv8 ws angular8) 59 1 = true := by decide +kernel
theorem yc8_60 : block (columnOK true (flip 8) yv8 ws angular8) 60 1 = true := by decide +kernel
theorem yc8 : every (columnOK true (flip 8) yv8 ws angular8) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc8_0 yc8_1 rfl rfl) yc8_2 rfl rfl) yc8_3 rfl rfl) yc8_4 rfl rfl) yc8_5 rfl rfl) yc8_6 rfl rfl) yc8_7 rfl rfl) yc8_8 rfl rfl) yc8_9 rfl rfl) yc8_10 rfl rfl) yc8_11 rfl rfl) yc8_12 rfl rfl) yc8_13 rfl rfl) yc8_14 rfl rfl) yc8_15 rfl rfl) yc8_16 rfl rfl) yc8_17 rfl rfl) yc8_18 rfl rfl) yc8_19 rfl rfl) yc8_20 rfl rfl) yc8_21 rfl rfl) yc8_22 rfl rfl) yc8_23 rfl rfl) yc8_24 rfl rfl) yc8_25 rfl rfl) yc8_26 rfl rfl) yc8_27 rfl rfl) yc8_28 rfl rfl) yc8_29 rfl rfl) yc8_30 rfl rfl) yc8_31 rfl rfl) yc8_32 rfl rfl) yc8_33 rfl rfl) yc8_34 rfl rfl) yc8_35 rfl rfl) yc8_36 rfl rfl) yc8_37 rfl rfl) yc8_38 rfl rfl) yc8_39 rfl rfl) yc8_40 rfl rfl) yc8_41 rfl rfl) yc8_42 rfl rfl) yc8_43 rfl rfl) yc8_44 rfl rfl) yc8_45 rfl rfl) yc8_46 rfl rfl) yc8_47 rfl rfl) yc8_48 rfl rfl) yc8_49 rfl rfl) yc8_50 rfl rfl) yc8_51 rfl rfl) yc8_52 rfl rfl) yc8_53 rfl rfl) yc8_54 rfl rfl) yc8_55 rfl rfl) yc8_56 rfl rfl) yc8_57 rfl rfl) yc8_58 rfl rfl) yc8_59 rfl rfl) yc8_60 rfl rfl)
theorem yl8 : link 1026 true (flip 8) (read b8) yv8 ws angular8 = true :=
  linkFull yt8 yc8 (by decide +kernel)
theorem mid8 : intermediateOK angular8 = true := by decide +kernel
theorem yc105_0 : block (columnOK true (flip 105) yv8 ws angular105) 0 1 = true := by decide +kernel
theorem yc105_1 : block (columnOK true (flip 105) yv8 ws angular105) 1 1 = true := by decide +kernel
theorem yc105_2 : block (columnOK true (flip 105) yv8 ws angular105) 2 1 = true := by decide +kernel
theorem yc105_3 : block (columnOK true (flip 105) yv8 ws angular105) 3 1 = true := by decide +kernel
theorem yc105_4 : block (columnOK true (flip 105) yv8 ws angular105) 4 1 = true := by decide +kernel
theorem yc105_5 : block (columnOK true (flip 105) yv8 ws angular105) 5 1 = true := by decide +kernel
theorem yc105_6 : block (columnOK true (flip 105) yv8 ws angular105) 6 1 = true := by decide +kernel
theorem yc105_7 : block (columnOK true (flip 105) yv8 ws angular105) 7 1 = true := by decide +kernel
theorem yc105_8 : block (columnOK true (flip 105) yv8 ws angular105) 8 1 = true := by decide +kernel
theorem yc105_9 : block (columnOK true (flip 105) yv8 ws angular105) 9 1 = true := by decide +kernel
theorem yc105_10 : block (columnOK true (flip 105) yv8 ws angular105) 10 1 = true := by decide +kernel
theorem yc105_11 : block (columnOK true (flip 105) yv8 ws angular105) 11 1 = true := by decide +kernel
theorem yc105_12 : block (columnOK true (flip 105) yv8 ws angular105) 12 1 = true := by decide +kernel
theorem yc105_13 : block (columnOK true (flip 105) yv8 ws angular105) 13 1 = true := by decide +kernel
theorem yc105_14 : block (columnOK true (flip 105) yv8 ws angular105) 14 1 = true := by decide +kernel
theorem yc105_15 : block (columnOK true (flip 105) yv8 ws angular105) 15 1 = true := by decide +kernel
theorem yc105_16 : block (columnOK true (flip 105) yv8 ws angular105) 16 1 = true := by decide +kernel
theorem yc105_17 : block (columnOK true (flip 105) yv8 ws angular105) 17 1 = true := by decide +kernel
theorem yc105_18 : block (columnOK true (flip 105) yv8 ws angular105) 18 1 = true := by decide +kernel
theorem yc105_19 : block (columnOK true (flip 105) yv8 ws angular105) 19 1 = true := by decide +kernel
theorem yc105_20 : block (columnOK true (flip 105) yv8 ws angular105) 20 1 = true := by decide +kernel
theorem yc105_21 : block (columnOK true (flip 105) yv8 ws angular105) 21 1 = true := by decide +kernel
theorem yc105_22 : block (columnOK true (flip 105) yv8 ws angular105) 22 1 = true := by decide +kernel
theorem yc105_23 : block (columnOK true (flip 105) yv8 ws angular105) 23 1 = true := by decide +kernel
theorem yc105_24 : block (columnOK true (flip 105) yv8 ws angular105) 24 1 = true := by decide +kernel
theorem yc105_25 : block (columnOK true (flip 105) yv8 ws angular105) 25 1 = true := by decide +kernel
theorem yc105_26 : block (columnOK true (flip 105) yv8 ws angular105) 26 1 = true := by decide +kernel
theorem yc105_27 : block (columnOK true (flip 105) yv8 ws angular105) 27 1 = true := by decide +kernel
theorem yc105_28 : block (columnOK true (flip 105) yv8 ws angular105) 28 1 = true := by decide +kernel
theorem yc105_29 : block (columnOK true (flip 105) yv8 ws angular105) 29 1 = true := by decide +kernel
theorem yc105_30 : block (columnOK true (flip 105) yv8 ws angular105) 30 1 = true := by decide +kernel
theorem yc105_31 : block (columnOK true (flip 105) yv8 ws angular105) 31 1 = true := by decide +kernel
theorem yc105_32 : block (columnOK true (flip 105) yv8 ws angular105) 32 1 = true := by decide +kernel
theorem yc105_33 : block (columnOK true (flip 105) yv8 ws angular105) 33 1 = true := by decide +kernel
theorem yc105_34 : block (columnOK true (flip 105) yv8 ws angular105) 34 1 = true := by decide +kernel
theorem yc105_35 : block (columnOK true (flip 105) yv8 ws angular105) 35 1 = true := by decide +kernel
theorem yc105_36 : block (columnOK true (flip 105) yv8 ws angular105) 36 1 = true := by decide +kernel
theorem yc105_37 : block (columnOK true (flip 105) yv8 ws angular105) 37 1 = true := by decide +kernel
theorem yc105_38 : block (columnOK true (flip 105) yv8 ws angular105) 38 1 = true := by decide +kernel
theorem yc105_39 : block (columnOK true (flip 105) yv8 ws angular105) 39 1 = true := by decide +kernel
theorem yc105_40 : block (columnOK true (flip 105) yv8 ws angular105) 40 1 = true := by decide +kernel
theorem yc105_41 : block (columnOK true (flip 105) yv8 ws angular105) 41 1 = true := by decide +kernel
theorem yc105_42 : block (columnOK true (flip 105) yv8 ws angular105) 42 1 = true := by decide +kernel
theorem yc105_43 : block (columnOK true (flip 105) yv8 ws angular105) 43 1 = true := by decide +kernel
theorem yc105_44 : block (columnOK true (flip 105) yv8 ws angular105) 44 1 = true := by decide +kernel
theorem yc105_45 : block (columnOK true (flip 105) yv8 ws angular105) 45 1 = true := by decide +kernel
theorem yc105_46 : block (columnOK true (flip 105) yv8 ws angular105) 46 1 = true := by decide +kernel
theorem yc105_47 : block (columnOK true (flip 105) yv8 ws angular105) 47 1 = true := by decide +kernel
theorem yc105_48 : block (columnOK true (flip 105) yv8 ws angular105) 48 1 = true := by decide +kernel
theorem yc105_49 : block (columnOK true (flip 105) yv8 ws angular105) 49 1 = true := by decide +kernel
theorem yc105_50 : block (columnOK true (flip 105) yv8 ws angular105) 50 1 = true := by decide +kernel
theorem yc105_51 : block (columnOK true (flip 105) yv8 ws angular105) 51 1 = true := by decide +kernel
theorem yc105_52 : block (columnOK true (flip 105) yv8 ws angular105) 52 1 = true := by decide +kernel
theorem yc105_53 : block (columnOK true (flip 105) yv8 ws angular105) 53 1 = true := by decide +kernel
theorem yc105_54 : block (columnOK true (flip 105) yv8 ws angular105) 54 1 = true := by decide +kernel
theorem yc105_55 : block (columnOK true (flip 105) yv8 ws angular105) 55 1 = true := by decide +kernel
theorem yc105_56 : block (columnOK true (flip 105) yv8 ws angular105) 56 1 = true := by decide +kernel
theorem yc105_57 : block (columnOK true (flip 105) yv8 ws angular105) 57 1 = true := by decide +kernel
theorem yc105_58 : block (columnOK true (flip 105) yv8 ws angular105) 58 1 = true := by decide +kernel
theorem yc105_59 : block (columnOK true (flip 105) yv8 ws angular105) 59 1 = true := by decide +kernel
theorem yc105_60 : block (columnOK true (flip 105) yv8 ws angular105) 60 1 = true := by decide +kernel
theorem yc105 : every (columnOK true (flip 105) yv8 ws angular105) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc105_0 yc105_1 rfl rfl) yc105_2 rfl rfl) yc105_3 rfl rfl) yc105_4 rfl rfl) yc105_5 rfl rfl) yc105_6 rfl rfl) yc105_7 rfl rfl) yc105_8 rfl rfl) yc105_9 rfl rfl) yc105_10 rfl rfl) yc105_11 rfl rfl) yc105_12 rfl rfl) yc105_13 rfl rfl) yc105_14 rfl rfl) yc105_15 rfl rfl) yc105_16 rfl rfl) yc105_17 rfl rfl) yc105_18 rfl rfl) yc105_19 rfl rfl) yc105_20 rfl rfl) yc105_21 rfl rfl) yc105_22 rfl rfl) yc105_23 rfl rfl) yc105_24 rfl rfl) yc105_25 rfl rfl) yc105_26 rfl rfl) yc105_27 rfl rfl) yc105_28 rfl rfl) yc105_29 rfl rfl) yc105_30 rfl rfl) yc105_31 rfl rfl) yc105_32 rfl rfl) yc105_33 rfl rfl) yc105_34 rfl rfl) yc105_35 rfl rfl) yc105_36 rfl rfl) yc105_37 rfl rfl) yc105_38 rfl rfl) yc105_39 rfl rfl) yc105_40 rfl rfl) yc105_41 rfl rfl) yc105_42 rfl rfl) yc105_43 rfl rfl) yc105_44 rfl rfl) yc105_45 rfl rfl) yc105_46 rfl rfl) yc105_47 rfl rfl) yc105_48 rfl rfl) yc105_49 rfl rfl) yc105_50 rfl rfl) yc105_51 rfl rfl) yc105_52 rfl rfl) yc105_53 rfl rfl) yc105_54 rfl rfl) yc105_55 rfl rfl) yc105_56 rfl rfl) yc105_57 rfl rfl) yc105_58 rfl rfl) yc105_59 rfl rfl) yc105_60 rfl rfl)
theorem yl105 : link 1026 true (flip 105) (read b8) yv8 ws angular105 = true :=
  linkFull yt8 yc105 (by decide +kernel)
theorem mid105 : intermediateOK angular105 = true := by decide +kernel
