import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a92 : Data := yReal 92
def b92 : Data := yImag 92
theorem yr92_0 : block (angChecks 92 a92 b92) 0 34 = true := angBlock_to_block 92 a92 b92 0 34 (by decide +kernel)
theorem yr92_1 : block (angChecks 92 a92 b92) 34 34 = true := angBlock_to_block 92 a92 b92 34 34 (by decide +kernel)
theorem yr92_2 : block (angChecks 92 a92 b92) 68 34 = true := angBlock_to_block 92 a92 b92 68 34 (by decide +kernel)
theorem yr92_3 : block (angChecks 92 a92 b92) 102 34 = true := angBlock_to_block 92 a92 b92 102 34 (by decide +kernel)
theorem yr92_4 : block (angChecks 92 a92 b92) 136 34 = true := angBlock_to_block 92 a92 b92 136 34 (by decide +kernel)
theorem yr92_5 : block (angChecks 92 a92 b92) 170 34 = true := angBlock_to_block 92 a92 b92 170 34 (by decide +kernel)
theorem yr92_6 : block (angChecks 92 a92 b92) 204 34 = true := angBlock_to_block 92 a92 b92 204 34 (by decide +kernel)
theorem yr92_7 : block (angChecks 92 a92 b92) 238 34 = true := angBlock_to_block 92 a92 b92 238 34 (by decide +kernel)
theorem yr92_8 : block (angChecks 92 a92 b92) 272 34 = true := angBlock_to_block 92 a92 b92 272 34 (by decide +kernel)
theorem yr92_9 : block (angChecks 92 a92 b92) 306 34 = true := angBlock_to_block 92 a92 b92 306 34 (by decide +kernel)
theorem yr92_10 : block (angChecks 92 a92 b92) 340 34 = true := angBlock_to_block 92 a92 b92 340 34 (by decide +kernel)
theorem yr92_11 : block (angChecks 92 a92 b92) 374 34 = true := angBlock_to_block 92 a92 b92 374 34 (by decide +kernel)
theorem yr92_12 : block (angChecks 92 a92 b92) 408 34 = true := angBlock_to_block 92 a92 b92 408 34 (by decide +kernel)
theorem yr92_13 : block (angChecks 92 a92 b92) 442 34 = true := angBlock_to_block 92 a92 b92 442 34 (by decide +kernel)
theorem yr92_14 : block (angChecks 92 a92 b92) 476 34 = true := angBlock_to_block 92 a92 b92 476 34 (by decide +kernel)
theorem yr92_15 : block (angChecks 92 a92 b92) 510 34 = true := angBlock_to_block 92 a92 b92 510 34 (by decide +kernel)
theorem yr92_16 : block (angChecks 92 a92 b92) 544 34 = true := angBlock_to_block 92 a92 b92 544 34 (by decide +kernel)
theorem yr92_17 : block (angChecks 92 a92 b92) 578 34 = true := angBlock_to_block 92 a92 b92 578 34 (by decide +kernel)
theorem yr92_18 : block (angChecks 92 a92 b92) 612 34 = true := angBlock_to_block 92 a92 b92 612 34 (by decide +kernel)
theorem yr92_19 : block (angChecks 92 a92 b92) 646 34 = true := angBlock_to_block 92 a92 b92 646 34 (by decide +kernel)
theorem yr92_20 : block (angChecks 92 a92 b92) 680 34 = true := angBlock_to_block 92 a92 b92 680 34 (by decide +kernel)
theorem yr92_21 : block (angChecks 92 a92 b92) 714 34 = true := angBlock_to_block 92 a92 b92 714 34 (by decide +kernel)
theorem yr92_22 : block (angChecks 92 a92 b92) 748 34 = true := angBlock_to_block 92 a92 b92 748 34 (by decide +kernel)
theorem yr92_23 : block (angChecks 92 a92 b92) 782 34 = true := angBlock_to_block 92 a92 b92 782 34 (by decide +kernel)
theorem yr92_24 : block (angChecks 92 a92 b92) 816 34 = true := angBlock_to_block 92 a92 b92 816 34 (by decide +kernel)
theorem yr92_25 : block (angChecks 92 a92 b92) 850 34 = true := angBlock_to_block 92 a92 b92 850 34 (by decide +kernel)
theorem yr92_26 : block (angChecks 92 a92 b92) 884 34 = true := angBlock_to_block 92 a92 b92 884 34 (by decide +kernel)
theorem yr92_27 : block (angChecks 92 a92 b92) 918 34 = true := angBlock_to_block 92 a92 b92 918 34 (by decide +kernel)
theorem yr92_28 : block (angChecks 92 a92 b92) 952 34 = true := angBlock_to_block 92 a92 b92 952 34 (by decide +kernel)
theorem yr92_29 : block (angChecks 92 a92 b92) 986 34 = true := angBlock_to_block 92 a92 b92 986 34 (by decide +kernel)
theorem yr92_30 : block (angChecks 92 a92 b92) 1020 6 = true := angBlock_to_block 92 a92 b92 1020 6 (by decide +kernel)
theorem yr92 : angularOK (ycell 92) (read a92) (read b92) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr92_0 yr92_1 rfl rfl) yr92_2 rfl rfl) yr92_3 rfl rfl) yr92_4 rfl rfl) yr92_5 rfl rfl) yr92_6 rfl rfl) yr92_7 rfl rfl) yr92_8 rfl rfl) yr92_9 rfl rfl) yr92_10 rfl rfl) yr92_11 rfl rfl) yr92_12 rfl rfl) yr92_13 rfl rfl) yr92_14 rfl rfl) yr92_15 rfl rfl) yr92_16 rfl rfl) yr92_17 rfl rfl) yr92_18 rfl rfl) yr92_19 rfl rfl) yr92_20 rfl rfl) yr92_21 rfl rfl) yr92_22 rfl rfl) yr92_23 rfl rfl) yr92_24 rfl rfl) yr92_25 rfl rfl) yr92_26 rfl rfl) yr92_27 rfl rfl) yr92_28 rfl rfl) yr92_29 rfl rfl) yr92_30 rfl rfl) (by decide +kernel)

def yv92 : PackedRows := yPacked 92
theorem yt92_0 : block (taylorOK (read b92) yv92) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 0 65 (by decide +kernel)
theorem yt92_1 : block (taylorOK (read b92) yv92) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 65 65 (by decide +kernel)
theorem yt92_2 : block (taylorOK (read b92) yv92) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 130 65 (by decide +kernel)
theorem yt92_3 : block (taylorOK (read b92) yv92) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 195 65 (by decide +kernel)
theorem yt92_4 : block (taylorOK (read b92) yv92) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 260 65 (by decide +kernel)
theorem yt92_5 : block (taylorOK (read b92) yv92) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 325 65 (by decide +kernel)
theorem yt92_6 : block (taylorOK (read b92) yv92) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 390 65 (by decide +kernel)
theorem yt92_7 : block (taylorOK (read b92) yv92) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 455 65 (by decide +kernel)
theorem yt92_8 : block (taylorOK (read b92) yv92) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 520 65 (by decide +kernel)
theorem yt92_9 : block (taylorOK (read b92) yv92) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 585 65 (by decide +kernel)
theorem yt92_10 : block (taylorOK (read b92) yv92) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 650 65 (by decide +kernel)
theorem yt92_11 : block (taylorOK (read b92) yv92) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 715 65 (by decide +kernel)
theorem yt92_12 : block (taylorOK (read b92) yv92) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 780 65 (by decide +kernel)
theorem yt92_13 : block (taylorOK (read b92) yv92) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 845 65 (by decide +kernel)
theorem yt92_14 : block (taylorOK (read b92) yv92) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 910 65 (by decide +kernel)
theorem yt92_15 : block (taylorOK (read b92) yv92) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b92 yv92 975 51 (by decide +kernel)
theorem yt92 : every (taylorOK (read b92) yv92) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt92_0 yt92_1 rfl rfl) yt92_2 rfl rfl) yt92_3 rfl rfl) yt92_4 rfl rfl) yt92_5 rfl rfl) yt92_6 rfl rfl) yt92_7 rfl rfl) yt92_8 rfl rfl) yt92_9 rfl rfl) yt92_10 rfl rfl) yt92_11 rfl rfl) yt92_12 rfl rfl) yt92_13 rfl rfl) yt92_14 rfl rfl) yt92_15 rfl rfl)
theorem yc92_0 : block (columnOK true (flip 92) yv92 ws angular92) 0 1 = true := by decide +kernel
theorem yc92_1 : block (columnOK true (flip 92) yv92 ws angular92) 1 1 = true := by decide +kernel
theorem yc92_2 : block (columnOK true (flip 92) yv92 ws angular92) 2 1 = true := by decide +kernel
theorem yc92_3 : block (columnOK true (flip 92) yv92 ws angular92) 3 1 = true := by decide +kernel
theorem yc92_4 : block (columnOK true (flip 92) yv92 ws angular92) 4 1 = true := by decide +kernel
theorem yc92_5 : block (columnOK true (flip 92) yv92 ws angular92) 5 1 = true := by decide +kernel
theorem yc92_6 : block (columnOK true (flip 92) yv92 ws angular92) 6 1 = true := by decide +kernel
theorem yc92_7 : block (columnOK true (flip 92) yv92 ws angular92) 7 1 = true := by decide +kernel
theorem yc92_8 : block (columnOK true (flip 92) yv92 ws angular92) 8 1 = true := by decide +kernel
theorem yc92_9 : block (columnOK true (flip 92) yv92 ws angular92) 9 1 = true := by decide +kernel
theorem yc92_10 : block (columnOK true (flip 92) yv92 ws angular92) 10 1 = true := by decide +kernel
theorem yc92_11 : block (columnOK true (flip 92) yv92 ws angular92) 11 1 = true := by decide +kernel
theorem yc92_12 : block (columnOK true (flip 92) yv92 ws angular92) 12 1 = true := by decide +kernel
theorem yc92_13 : block (columnOK true (flip 92) yv92 ws angular92) 13 1 = true := by decide +kernel
theorem yc92_14 : block (columnOK true (flip 92) yv92 ws angular92) 14 1 = true := by decide +kernel
theorem yc92_15 : block (columnOK true (flip 92) yv92 ws angular92) 15 1 = true := by decide +kernel
theorem yc92_16 : block (columnOK true (flip 92) yv92 ws angular92) 16 1 = true := by decide +kernel
theorem yc92_17 : block (columnOK true (flip 92) yv92 ws angular92) 17 1 = true := by decide +kernel
theorem yc92_18 : block (columnOK true (flip 92) yv92 ws angular92) 18 1 = true := by decide +kernel
theorem yc92_19 : block (columnOK true (flip 92) yv92 ws angular92) 19 1 = true := by decide +kernel
theorem yc92_20 : block (columnOK true (flip 92) yv92 ws angular92) 20 1 = true := by decide +kernel
theorem yc92_21 : block (columnOK true (flip 92) yv92 ws angular92) 21 1 = true := by decide +kernel
theorem yc92_22 : block (columnOK true (flip 92) yv92 ws angular92) 22 1 = true := by decide +kernel
theorem yc92_23 : block (columnOK true (flip 92) yv92 ws angular92) 23 1 = true := by decide +kernel
theorem yc92_24 : block (columnOK true (flip 92) yv92 ws angular92) 24 1 = true := by decide +kernel
theorem yc92_25 : block (columnOK true (flip 92) yv92 ws angular92) 25 1 = true := by decide +kernel
theorem yc92_26 : block (columnOK true (flip 92) yv92 ws angular92) 26 1 = true := by decide +kernel
theorem yc92_27 : block (columnOK true (flip 92) yv92 ws angular92) 27 1 = true := by decide +kernel
theorem yc92_28 : block (columnOK true (flip 92) yv92 ws angular92) 28 1 = true := by decide +kernel
theorem yc92_29 : block (columnOK true (flip 92) yv92 ws angular92) 29 1 = true := by decide +kernel
theorem yc92_30 : block (columnOK true (flip 92) yv92 ws angular92) 30 1 = true := by decide +kernel
theorem yc92_31 : block (columnOK true (flip 92) yv92 ws angular92) 31 1 = true := by decide +kernel
theorem yc92_32 : block (columnOK true (flip 92) yv92 ws angular92) 32 1 = true := by decide +kernel
theorem yc92_33 : block (columnOK true (flip 92) yv92 ws angular92) 33 1 = true := by decide +kernel
theorem yc92_34 : block (columnOK true (flip 92) yv92 ws angular92) 34 1 = true := by decide +kernel
theorem yc92_35 : block (columnOK true (flip 92) yv92 ws angular92) 35 1 = true := by decide +kernel
theorem yc92_36 : block (columnOK true (flip 92) yv92 ws angular92) 36 1 = true := by decide +kernel
theorem yc92_37 : block (columnOK true (flip 92) yv92 ws angular92) 37 1 = true := by decide +kernel
theorem yc92_38 : block (columnOK true (flip 92) yv92 ws angular92) 38 1 = true := by decide +kernel
theorem yc92_39 : block (columnOK true (flip 92) yv92 ws angular92) 39 1 = true := by decide +kernel
theorem yc92_40 : block (columnOK true (flip 92) yv92 ws angular92) 40 1 = true := by decide +kernel
theorem yc92_41 : block (columnOK true (flip 92) yv92 ws angular92) 41 1 = true := by decide +kernel
theorem yc92_42 : block (columnOK true (flip 92) yv92 ws angular92) 42 1 = true := by decide +kernel
theorem yc92_43 : block (columnOK true (flip 92) yv92 ws angular92) 43 1 = true := by decide +kernel
theorem yc92_44 : block (columnOK true (flip 92) yv92 ws angular92) 44 1 = true := by decide +kernel
theorem yc92_45 : block (columnOK true (flip 92) yv92 ws angular92) 45 1 = true := by decide +kernel
theorem yc92_46 : block (columnOK true (flip 92) yv92 ws angular92) 46 1 = true := by decide +kernel
theorem yc92_47 : block (columnOK true (flip 92) yv92 ws angular92) 47 1 = true := by decide +kernel
theorem yc92_48 : block (columnOK true (flip 92) yv92 ws angular92) 48 1 = true := by decide +kernel
theorem yc92_49 : block (columnOK true (flip 92) yv92 ws angular92) 49 1 = true := by decide +kernel
theorem yc92_50 : block (columnOK true (flip 92) yv92 ws angular92) 50 1 = true := by decide +kernel
theorem yc92_51 : block (columnOK true (flip 92) yv92 ws angular92) 51 1 = true := by decide +kernel
theorem yc92_52 : block (columnOK true (flip 92) yv92 ws angular92) 52 1 = true := by decide +kernel
theorem yc92_53 : block (columnOK true (flip 92) yv92 ws angular92) 53 1 = true := by decide +kernel
theorem yc92_54 : block (columnOK true (flip 92) yv92 ws angular92) 54 1 = true := by decide +kernel
theorem yc92_55 : block (columnOK true (flip 92) yv92 ws angular92) 55 1 = true := by decide +kernel
theorem yc92_56 : block (columnOK true (flip 92) yv92 ws angular92) 56 1 = true := by decide +kernel
theorem yc92_57 : block (columnOK true (flip 92) yv92 ws angular92) 57 1 = true := by decide +kernel
theorem yc92_58 : block (columnOK true (flip 92) yv92 ws angular92) 58 1 = true := by decide +kernel
theorem yc92_59 : block (columnOK true (flip 92) yv92 ws angular92) 59 1 = true := by decide +kernel
theorem yc92_60 : block (columnOK true (flip 92) yv92 ws angular92) 60 1 = true := by decide +kernel
theorem yc92 : every (columnOK true (flip 92) yv92 ws angular92) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc92_0 yc92_1 rfl rfl) yc92_2 rfl rfl) yc92_3 rfl rfl) yc92_4 rfl rfl) yc92_5 rfl rfl) yc92_6 rfl rfl) yc92_7 rfl rfl) yc92_8 rfl rfl) yc92_9 rfl rfl) yc92_10 rfl rfl) yc92_11 rfl rfl) yc92_12 rfl rfl) yc92_13 rfl rfl) yc92_14 rfl rfl) yc92_15 rfl rfl) yc92_16 rfl rfl) yc92_17 rfl rfl) yc92_18 rfl rfl) yc92_19 rfl rfl) yc92_20 rfl rfl) yc92_21 rfl rfl) yc92_22 rfl rfl) yc92_23 rfl rfl) yc92_24 rfl rfl) yc92_25 rfl rfl) yc92_26 rfl rfl) yc92_27 rfl rfl) yc92_28 rfl rfl) yc92_29 rfl rfl) yc92_30 rfl rfl) yc92_31 rfl rfl) yc92_32 rfl rfl) yc92_33 rfl rfl) yc92_34 rfl rfl) yc92_35 rfl rfl) yc92_36 rfl rfl) yc92_37 rfl rfl) yc92_38 rfl rfl) yc92_39 rfl rfl) yc92_40 rfl rfl) yc92_41 rfl rfl) yc92_42 rfl rfl) yc92_43 rfl rfl) yc92_44 rfl rfl) yc92_45 rfl rfl) yc92_46 rfl rfl) yc92_47 rfl rfl) yc92_48 rfl rfl) yc92_49 rfl rfl) yc92_50 rfl rfl) yc92_51 rfl rfl) yc92_52 rfl rfl) yc92_53 rfl rfl) yc92_54 rfl rfl) yc92_55 rfl rfl) yc92_56 rfl rfl) yc92_57 rfl rfl) yc92_58 rfl rfl) yc92_59 rfl rfl) yc92_60 rfl rfl)
theorem yl92 : link 1026 true (flip 92) (read b92) yv92 ws angular92 = true :=
  linkFull yt92 yc92 (by decide +kernel)
theorem mid92 : intermediateOK angular92 = true := by decide +kernel
theorem yc189_0 : block (columnOK true (flip 189) yv92 ws angular189) 0 1 = true := by decide +kernel
theorem yc189_1 : block (columnOK true (flip 189) yv92 ws angular189) 1 1 = true := by decide +kernel
theorem yc189_2 : block (columnOK true (flip 189) yv92 ws angular189) 2 1 = true := by decide +kernel
theorem yc189_3 : block (columnOK true (flip 189) yv92 ws angular189) 3 1 = true := by decide +kernel
theorem yc189_4 : block (columnOK true (flip 189) yv92 ws angular189) 4 1 = true := by decide +kernel
theorem yc189_5 : block (columnOK true (flip 189) yv92 ws angular189) 5 1 = true := by decide +kernel
theorem yc189_6 : block (columnOK true (flip 189) yv92 ws angular189) 6 1 = true := by decide +kernel
theorem yc189_7 : block (columnOK true (flip 189) yv92 ws angular189) 7 1 = true := by decide +kernel
theorem yc189_8 : block (columnOK true (flip 189) yv92 ws angular189) 8 1 = true := by decide +kernel
theorem yc189_9 : block (columnOK true (flip 189) yv92 ws angular189) 9 1 = true := by decide +kernel
theorem yc189_10 : block (columnOK true (flip 189) yv92 ws angular189) 10 1 = true := by decide +kernel
theorem yc189_11 : block (columnOK true (flip 189) yv92 ws angular189) 11 1 = true := by decide +kernel
theorem yc189_12 : block (columnOK true (flip 189) yv92 ws angular189) 12 1 = true := by decide +kernel
theorem yc189_13 : block (columnOK true (flip 189) yv92 ws angular189) 13 1 = true := by decide +kernel
theorem yc189_14 : block (columnOK true (flip 189) yv92 ws angular189) 14 1 = true := by decide +kernel
theorem yc189_15 : block (columnOK true (flip 189) yv92 ws angular189) 15 1 = true := by decide +kernel
theorem yc189_16 : block (columnOK true (flip 189) yv92 ws angular189) 16 1 = true := by decide +kernel
theorem yc189_17 : block (columnOK true (flip 189) yv92 ws angular189) 17 1 = true := by decide +kernel
theorem yc189_18 : block (columnOK true (flip 189) yv92 ws angular189) 18 1 = true := by decide +kernel
theorem yc189_19 : block (columnOK true (flip 189) yv92 ws angular189) 19 1 = true := by decide +kernel
theorem yc189_20 : block (columnOK true (flip 189) yv92 ws angular189) 20 1 = true := by decide +kernel
theorem yc189_21 : block (columnOK true (flip 189) yv92 ws angular189) 21 1 = true := by decide +kernel
theorem yc189_22 : block (columnOK true (flip 189) yv92 ws angular189) 22 1 = true := by decide +kernel
theorem yc189_23 : block (columnOK true (flip 189) yv92 ws angular189) 23 1 = true := by decide +kernel
theorem yc189_24 : block (columnOK true (flip 189) yv92 ws angular189) 24 1 = true := by decide +kernel
theorem yc189_25 : block (columnOK true (flip 189) yv92 ws angular189) 25 1 = true := by decide +kernel
theorem yc189_26 : block (columnOK true (flip 189) yv92 ws angular189) 26 1 = true := by decide +kernel
theorem yc189_27 : block (columnOK true (flip 189) yv92 ws angular189) 27 1 = true := by decide +kernel
theorem yc189_28 : block (columnOK true (flip 189) yv92 ws angular189) 28 1 = true := by decide +kernel
theorem yc189_29 : block (columnOK true (flip 189) yv92 ws angular189) 29 1 = true := by decide +kernel
theorem yc189_30 : block (columnOK true (flip 189) yv92 ws angular189) 30 1 = true := by decide +kernel
theorem yc189_31 : block (columnOK true (flip 189) yv92 ws angular189) 31 1 = true := by decide +kernel
theorem yc189_32 : block (columnOK true (flip 189) yv92 ws angular189) 32 1 = true := by decide +kernel
theorem yc189_33 : block (columnOK true (flip 189) yv92 ws angular189) 33 1 = true := by decide +kernel
theorem yc189_34 : block (columnOK true (flip 189) yv92 ws angular189) 34 1 = true := by decide +kernel
theorem yc189_35 : block (columnOK true (flip 189) yv92 ws angular189) 35 1 = true := by decide +kernel
theorem yc189_36 : block (columnOK true (flip 189) yv92 ws angular189) 36 1 = true := by decide +kernel
theorem yc189_37 : block (columnOK true (flip 189) yv92 ws angular189) 37 1 = true := by decide +kernel
theorem yc189_38 : block (columnOK true (flip 189) yv92 ws angular189) 38 1 = true := by decide +kernel
theorem yc189_39 : block (columnOK true (flip 189) yv92 ws angular189) 39 1 = true := by decide +kernel
theorem yc189_40 : block (columnOK true (flip 189) yv92 ws angular189) 40 1 = true := by decide +kernel
theorem yc189_41 : block (columnOK true (flip 189) yv92 ws angular189) 41 1 = true := by decide +kernel
theorem yc189_42 : block (columnOK true (flip 189) yv92 ws angular189) 42 1 = true := by decide +kernel
theorem yc189_43 : block (columnOK true (flip 189) yv92 ws angular189) 43 1 = true := by decide +kernel
theorem yc189_44 : block (columnOK true (flip 189) yv92 ws angular189) 44 1 = true := by decide +kernel
theorem yc189_45 : block (columnOK true (flip 189) yv92 ws angular189) 45 1 = true := by decide +kernel
theorem yc189_46 : block (columnOK true (flip 189) yv92 ws angular189) 46 1 = true := by decide +kernel
theorem yc189_47 : block (columnOK true (flip 189) yv92 ws angular189) 47 1 = true := by decide +kernel
theorem yc189_48 : block (columnOK true (flip 189) yv92 ws angular189) 48 1 = true := by decide +kernel
theorem yc189_49 : block (columnOK true (flip 189) yv92 ws angular189) 49 1 = true := by decide +kernel
theorem yc189_50 : block (columnOK true (flip 189) yv92 ws angular189) 50 1 = true := by decide +kernel
theorem yc189_51 : block (columnOK true (flip 189) yv92 ws angular189) 51 1 = true := by decide +kernel
theorem yc189_52 : block (columnOK true (flip 189) yv92 ws angular189) 52 1 = true := by decide +kernel
theorem yc189_53 : block (columnOK true (flip 189) yv92 ws angular189) 53 1 = true := by decide +kernel
theorem yc189_54 : block (columnOK true (flip 189) yv92 ws angular189) 54 1 = true := by decide +kernel
theorem yc189_55 : block (columnOK true (flip 189) yv92 ws angular189) 55 1 = true := by decide +kernel
theorem yc189_56 : block (columnOK true (flip 189) yv92 ws angular189) 56 1 = true := by decide +kernel
theorem yc189_57 : block (columnOK true (flip 189) yv92 ws angular189) 57 1 = true := by decide +kernel
theorem yc189_58 : block (columnOK true (flip 189) yv92 ws angular189) 58 1 = true := by decide +kernel
theorem yc189_59 : block (columnOK true (flip 189) yv92 ws angular189) 59 1 = true := by decide +kernel
theorem yc189_60 : block (columnOK true (flip 189) yv92 ws angular189) 60 1 = true := by decide +kernel
theorem yc189 : every (columnOK true (flip 189) yv92 ws angular189) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc189_0 yc189_1 rfl rfl) yc189_2 rfl rfl) yc189_3 rfl rfl) yc189_4 rfl rfl) yc189_5 rfl rfl) yc189_6 rfl rfl) yc189_7 rfl rfl) yc189_8 rfl rfl) yc189_9 rfl rfl) yc189_10 rfl rfl) yc189_11 rfl rfl) yc189_12 rfl rfl) yc189_13 rfl rfl) yc189_14 rfl rfl) yc189_15 rfl rfl) yc189_16 rfl rfl) yc189_17 rfl rfl) yc189_18 rfl rfl) yc189_19 rfl rfl) yc189_20 rfl rfl) yc189_21 rfl rfl) yc189_22 rfl rfl) yc189_23 rfl rfl) yc189_24 rfl rfl) yc189_25 rfl rfl) yc189_26 rfl rfl) yc189_27 rfl rfl) yc189_28 rfl rfl) yc189_29 rfl rfl) yc189_30 rfl rfl) yc189_31 rfl rfl) yc189_32 rfl rfl) yc189_33 rfl rfl) yc189_34 rfl rfl) yc189_35 rfl rfl) yc189_36 rfl rfl) yc189_37 rfl rfl) yc189_38 rfl rfl) yc189_39 rfl rfl) yc189_40 rfl rfl) yc189_41 rfl rfl) yc189_42 rfl rfl) yc189_43 rfl rfl) yc189_44 rfl rfl) yc189_45 rfl rfl) yc189_46 rfl rfl) yc189_47 rfl rfl) yc189_48 rfl rfl) yc189_49 rfl rfl) yc189_50 rfl rfl) yc189_51 rfl rfl) yc189_52 rfl rfl) yc189_53 rfl rfl) yc189_54 rfl rfl) yc189_55 rfl rfl) yc189_56 rfl rfl) yc189_57 rfl rfl) yc189_58 rfl rfl) yc189_59 rfl rfl) yc189_60 rfl rfl)
theorem yl189 : link 1026 true (flip 189) (read b92) yv92 ws angular189 = true :=
  linkFull yt92 yc189 (by decide +kernel)
theorem mid189 : intermediateOK angular189 = true := by decide +kernel
