import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a16 : Data := yReal 16
def b16 : Data := yImag 16
theorem yr16_0 : block (angChecks 16 a16 b16) 0 34 = true := angBlock_to_block 16 a16 b16 0 34 (by decide +kernel)
theorem yr16_1 : block (angChecks 16 a16 b16) 34 34 = true := angBlock_to_block 16 a16 b16 34 34 (by decide +kernel)
theorem yr16_2 : block (angChecks 16 a16 b16) 68 34 = true := angBlock_to_block 16 a16 b16 68 34 (by decide +kernel)
theorem yr16_3 : block (angChecks 16 a16 b16) 102 34 = true := angBlock_to_block 16 a16 b16 102 34 (by decide +kernel)
theorem yr16_4 : block (angChecks 16 a16 b16) 136 34 = true := angBlock_to_block 16 a16 b16 136 34 (by decide +kernel)
theorem yr16_5 : block (angChecks 16 a16 b16) 170 34 = true := angBlock_to_block 16 a16 b16 170 34 (by decide +kernel)
theorem yr16_6 : block (angChecks 16 a16 b16) 204 34 = true := angBlock_to_block 16 a16 b16 204 34 (by decide +kernel)
theorem yr16_7 : block (angChecks 16 a16 b16) 238 34 = true := angBlock_to_block 16 a16 b16 238 34 (by decide +kernel)
theorem yr16_8 : block (angChecks 16 a16 b16) 272 34 = true := angBlock_to_block 16 a16 b16 272 34 (by decide +kernel)
theorem yr16_9 : block (angChecks 16 a16 b16) 306 34 = true := angBlock_to_block 16 a16 b16 306 34 (by decide +kernel)
theorem yr16_10 : block (angChecks 16 a16 b16) 340 34 = true := angBlock_to_block 16 a16 b16 340 34 (by decide +kernel)
theorem yr16_11 : block (angChecks 16 a16 b16) 374 34 = true := angBlock_to_block 16 a16 b16 374 34 (by decide +kernel)
theorem yr16_12 : block (angChecks 16 a16 b16) 408 34 = true := angBlock_to_block 16 a16 b16 408 34 (by decide +kernel)
theorem yr16_13 : block (angChecks 16 a16 b16) 442 34 = true := angBlock_to_block 16 a16 b16 442 34 (by decide +kernel)
theorem yr16_14 : block (angChecks 16 a16 b16) 476 34 = true := angBlock_to_block 16 a16 b16 476 34 (by decide +kernel)
theorem yr16_15 : block (angChecks 16 a16 b16) 510 34 = true := angBlock_to_block 16 a16 b16 510 34 (by decide +kernel)
theorem yr16_16 : block (angChecks 16 a16 b16) 544 34 = true := angBlock_to_block 16 a16 b16 544 34 (by decide +kernel)
theorem yr16_17 : block (angChecks 16 a16 b16) 578 34 = true := angBlock_to_block 16 a16 b16 578 34 (by decide +kernel)
theorem yr16_18 : block (angChecks 16 a16 b16) 612 34 = true := angBlock_to_block 16 a16 b16 612 34 (by decide +kernel)
theorem yr16_19 : block (angChecks 16 a16 b16) 646 34 = true := angBlock_to_block 16 a16 b16 646 34 (by decide +kernel)
theorem yr16_20 : block (angChecks 16 a16 b16) 680 34 = true := angBlock_to_block 16 a16 b16 680 34 (by decide +kernel)
theorem yr16_21 : block (angChecks 16 a16 b16) 714 34 = true := angBlock_to_block 16 a16 b16 714 34 (by decide +kernel)
theorem yr16_22 : block (angChecks 16 a16 b16) 748 34 = true := angBlock_to_block 16 a16 b16 748 34 (by decide +kernel)
theorem yr16_23 : block (angChecks 16 a16 b16) 782 34 = true := angBlock_to_block 16 a16 b16 782 34 (by decide +kernel)
theorem yr16_24 : block (angChecks 16 a16 b16) 816 34 = true := angBlock_to_block 16 a16 b16 816 34 (by decide +kernel)
theorem yr16_25 : block (angChecks 16 a16 b16) 850 34 = true := angBlock_to_block 16 a16 b16 850 34 (by decide +kernel)
theorem yr16_26 : block (angChecks 16 a16 b16) 884 34 = true := angBlock_to_block 16 a16 b16 884 34 (by decide +kernel)
theorem yr16_27 : block (angChecks 16 a16 b16) 918 34 = true := angBlock_to_block 16 a16 b16 918 34 (by decide +kernel)
theorem yr16_28 : block (angChecks 16 a16 b16) 952 34 = true := angBlock_to_block 16 a16 b16 952 34 (by decide +kernel)
theorem yr16_29 : block (angChecks 16 a16 b16) 986 34 = true := angBlock_to_block 16 a16 b16 986 34 (by decide +kernel)
theorem yr16_30 : block (angChecks 16 a16 b16) 1020 6 = true := angBlock_to_block 16 a16 b16 1020 6 (by decide +kernel)
theorem yr16 : angularOK (ycell 16) (read a16) (read b16) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr16_0 yr16_1 rfl rfl) yr16_2 rfl rfl) yr16_3 rfl rfl) yr16_4 rfl rfl) yr16_5 rfl rfl) yr16_6 rfl rfl) yr16_7 rfl rfl) yr16_8 rfl rfl) yr16_9 rfl rfl) yr16_10 rfl rfl) yr16_11 rfl rfl) yr16_12 rfl rfl) yr16_13 rfl rfl) yr16_14 rfl rfl) yr16_15 rfl rfl) yr16_16 rfl rfl) yr16_17 rfl rfl) yr16_18 rfl rfl) yr16_19 rfl rfl) yr16_20 rfl rfl) yr16_21 rfl rfl) yr16_22 rfl rfl) yr16_23 rfl rfl) yr16_24 rfl rfl) yr16_25 rfl rfl) yr16_26 rfl rfl) yr16_27 rfl rfl) yr16_28 rfl rfl) yr16_29 rfl rfl) yr16_30 rfl rfl) (by decide +kernel)

def yv16 : PackedRows := yPacked 16
theorem yt16_0 : block (taylorOK (read b16) yv16) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 0 65 (by decide +kernel)
theorem yt16_1 : block (taylorOK (read b16) yv16) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 65 65 (by decide +kernel)
theorem yt16_2 : block (taylorOK (read b16) yv16) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 130 65 (by decide +kernel)
theorem yt16_3 : block (taylorOK (read b16) yv16) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 195 65 (by decide +kernel)
theorem yt16_4 : block (taylorOK (read b16) yv16) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 260 65 (by decide +kernel)
theorem yt16_5 : block (taylorOK (read b16) yv16) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 325 65 (by decide +kernel)
theorem yt16_6 : block (taylorOK (read b16) yv16) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 390 65 (by decide +kernel)
theorem yt16_7 : block (taylorOK (read b16) yv16) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 455 65 (by decide +kernel)
theorem yt16_8 : block (taylorOK (read b16) yv16) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 520 65 (by decide +kernel)
theorem yt16_9 : block (taylorOK (read b16) yv16) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 585 65 (by decide +kernel)
theorem yt16_10 : block (taylorOK (read b16) yv16) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 650 65 (by decide +kernel)
theorem yt16_11 : block (taylorOK (read b16) yv16) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 715 65 (by decide +kernel)
theorem yt16_12 : block (taylorOK (read b16) yv16) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 780 65 (by decide +kernel)
theorem yt16_13 : block (taylorOK (read b16) yv16) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 845 65 (by decide +kernel)
theorem yt16_14 : block (taylorOK (read b16) yv16) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 910 65 (by decide +kernel)
theorem yt16_15 : block (taylorOK (read b16) yv16) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b16 yv16 975 51 (by decide +kernel)
theorem yt16 : every (taylorOK (read b16) yv16) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt16_0 yt16_1 rfl rfl) yt16_2 rfl rfl) yt16_3 rfl rfl) yt16_4 rfl rfl) yt16_5 rfl rfl) yt16_6 rfl rfl) yt16_7 rfl rfl) yt16_8 rfl rfl) yt16_9 rfl rfl) yt16_10 rfl rfl) yt16_11 rfl rfl) yt16_12 rfl rfl) yt16_13 rfl rfl) yt16_14 rfl rfl) yt16_15 rfl rfl)
theorem yc16_0 : block (columnOK true (flip 16) yv16 ws angular16) 0 1 = true := by decide +kernel
theorem yc16_1 : block (columnOK true (flip 16) yv16 ws angular16) 1 1 = true := by decide +kernel
theorem yc16_2 : block (columnOK true (flip 16) yv16 ws angular16) 2 1 = true := by decide +kernel
theorem yc16_3 : block (columnOK true (flip 16) yv16 ws angular16) 3 1 = true := by decide +kernel
theorem yc16_4 : block (columnOK true (flip 16) yv16 ws angular16) 4 1 = true := by decide +kernel
theorem yc16_5 : block (columnOK true (flip 16) yv16 ws angular16) 5 1 = true := by decide +kernel
theorem yc16_6 : block (columnOK true (flip 16) yv16 ws angular16) 6 1 = true := by decide +kernel
theorem yc16_7 : block (columnOK true (flip 16) yv16 ws angular16) 7 1 = true := by decide +kernel
theorem yc16_8 : block (columnOK true (flip 16) yv16 ws angular16) 8 1 = true := by decide +kernel
theorem yc16_9 : block (columnOK true (flip 16) yv16 ws angular16) 9 1 = true := by decide +kernel
theorem yc16_10 : block (columnOK true (flip 16) yv16 ws angular16) 10 1 = true := by decide +kernel
theorem yc16_11 : block (columnOK true (flip 16) yv16 ws angular16) 11 1 = true := by decide +kernel
theorem yc16_12 : block (columnOK true (flip 16) yv16 ws angular16) 12 1 = true := by decide +kernel
theorem yc16_13 : block (columnOK true (flip 16) yv16 ws angular16) 13 1 = true := by decide +kernel
theorem yc16_14 : block (columnOK true (flip 16) yv16 ws angular16) 14 1 = true := by decide +kernel
theorem yc16_15 : block (columnOK true (flip 16) yv16 ws angular16) 15 1 = true := by decide +kernel
theorem yc16_16 : block (columnOK true (flip 16) yv16 ws angular16) 16 1 = true := by decide +kernel
theorem yc16_17 : block (columnOK true (flip 16) yv16 ws angular16) 17 1 = true := by decide +kernel
theorem yc16_18 : block (columnOK true (flip 16) yv16 ws angular16) 18 1 = true := by decide +kernel
theorem yc16_19 : block (columnOK true (flip 16) yv16 ws angular16) 19 1 = true := by decide +kernel
theorem yc16_20 : block (columnOK true (flip 16) yv16 ws angular16) 20 1 = true := by decide +kernel
theorem yc16_21 : block (columnOK true (flip 16) yv16 ws angular16) 21 1 = true := by decide +kernel
theorem yc16_22 : block (columnOK true (flip 16) yv16 ws angular16) 22 1 = true := by decide +kernel
theorem yc16_23 : block (columnOK true (flip 16) yv16 ws angular16) 23 1 = true := by decide +kernel
theorem yc16_24 : block (columnOK true (flip 16) yv16 ws angular16) 24 1 = true := by decide +kernel
theorem yc16_25 : block (columnOK true (flip 16) yv16 ws angular16) 25 1 = true := by decide +kernel
theorem yc16_26 : block (columnOK true (flip 16) yv16 ws angular16) 26 1 = true := by decide +kernel
theorem yc16_27 : block (columnOK true (flip 16) yv16 ws angular16) 27 1 = true := by decide +kernel
theorem yc16_28 : block (columnOK true (flip 16) yv16 ws angular16) 28 1 = true := by decide +kernel
theorem yc16_29 : block (columnOK true (flip 16) yv16 ws angular16) 29 1 = true := by decide +kernel
theorem yc16_30 : block (columnOK true (flip 16) yv16 ws angular16) 30 1 = true := by decide +kernel
theorem yc16_31 : block (columnOK true (flip 16) yv16 ws angular16) 31 1 = true := by decide +kernel
theorem yc16_32 : block (columnOK true (flip 16) yv16 ws angular16) 32 1 = true := by decide +kernel
theorem yc16_33 : block (columnOK true (flip 16) yv16 ws angular16) 33 1 = true := by decide +kernel
theorem yc16_34 : block (columnOK true (flip 16) yv16 ws angular16) 34 1 = true := by decide +kernel
theorem yc16_35 : block (columnOK true (flip 16) yv16 ws angular16) 35 1 = true := by decide +kernel
theorem yc16_36 : block (columnOK true (flip 16) yv16 ws angular16) 36 1 = true := by decide +kernel
theorem yc16_37 : block (columnOK true (flip 16) yv16 ws angular16) 37 1 = true := by decide +kernel
theorem yc16_38 : block (columnOK true (flip 16) yv16 ws angular16) 38 1 = true := by decide +kernel
theorem yc16_39 : block (columnOK true (flip 16) yv16 ws angular16) 39 1 = true := by decide +kernel
theorem yc16_40 : block (columnOK true (flip 16) yv16 ws angular16) 40 1 = true := by decide +kernel
theorem yc16_41 : block (columnOK true (flip 16) yv16 ws angular16) 41 1 = true := by decide +kernel
theorem yc16_42 : block (columnOK true (flip 16) yv16 ws angular16) 42 1 = true := by decide +kernel
theorem yc16_43 : block (columnOK true (flip 16) yv16 ws angular16) 43 1 = true := by decide +kernel
theorem yc16_44 : block (columnOK true (flip 16) yv16 ws angular16) 44 1 = true := by decide +kernel
theorem yc16_45 : block (columnOK true (flip 16) yv16 ws angular16) 45 1 = true := by decide +kernel
theorem yc16_46 : block (columnOK true (flip 16) yv16 ws angular16) 46 1 = true := by decide +kernel
theorem yc16_47 : block (columnOK true (flip 16) yv16 ws angular16) 47 1 = true := by decide +kernel
theorem yc16_48 : block (columnOK true (flip 16) yv16 ws angular16) 48 1 = true := by decide +kernel
theorem yc16_49 : block (columnOK true (flip 16) yv16 ws angular16) 49 1 = true := by decide +kernel
theorem yc16_50 : block (columnOK true (flip 16) yv16 ws angular16) 50 1 = true := by decide +kernel
theorem yc16_51 : block (columnOK true (flip 16) yv16 ws angular16) 51 1 = true := by decide +kernel
theorem yc16_52 : block (columnOK true (flip 16) yv16 ws angular16) 52 1 = true := by decide +kernel
theorem yc16_53 : block (columnOK true (flip 16) yv16 ws angular16) 53 1 = true := by decide +kernel
theorem yc16_54 : block (columnOK true (flip 16) yv16 ws angular16) 54 1 = true := by decide +kernel
theorem yc16_55 : block (columnOK true (flip 16) yv16 ws angular16) 55 1 = true := by decide +kernel
theorem yc16_56 : block (columnOK true (flip 16) yv16 ws angular16) 56 1 = true := by decide +kernel
theorem yc16_57 : block (columnOK true (flip 16) yv16 ws angular16) 57 1 = true := by decide +kernel
theorem yc16_58 : block (columnOK true (flip 16) yv16 ws angular16) 58 1 = true := by decide +kernel
theorem yc16_59 : block (columnOK true (flip 16) yv16 ws angular16) 59 1 = true := by decide +kernel
theorem yc16_60 : block (columnOK true (flip 16) yv16 ws angular16) 60 1 = true := by decide +kernel
theorem yc16 : every (columnOK true (flip 16) yv16 ws angular16) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc16_0 yc16_1 rfl rfl) yc16_2 rfl rfl) yc16_3 rfl rfl) yc16_4 rfl rfl) yc16_5 rfl rfl) yc16_6 rfl rfl) yc16_7 rfl rfl) yc16_8 rfl rfl) yc16_9 rfl rfl) yc16_10 rfl rfl) yc16_11 rfl rfl) yc16_12 rfl rfl) yc16_13 rfl rfl) yc16_14 rfl rfl) yc16_15 rfl rfl) yc16_16 rfl rfl) yc16_17 rfl rfl) yc16_18 rfl rfl) yc16_19 rfl rfl) yc16_20 rfl rfl) yc16_21 rfl rfl) yc16_22 rfl rfl) yc16_23 rfl rfl) yc16_24 rfl rfl) yc16_25 rfl rfl) yc16_26 rfl rfl) yc16_27 rfl rfl) yc16_28 rfl rfl) yc16_29 rfl rfl) yc16_30 rfl rfl) yc16_31 rfl rfl) yc16_32 rfl rfl) yc16_33 rfl rfl) yc16_34 rfl rfl) yc16_35 rfl rfl) yc16_36 rfl rfl) yc16_37 rfl rfl) yc16_38 rfl rfl) yc16_39 rfl rfl) yc16_40 rfl rfl) yc16_41 rfl rfl) yc16_42 rfl rfl) yc16_43 rfl rfl) yc16_44 rfl rfl) yc16_45 rfl rfl) yc16_46 rfl rfl) yc16_47 rfl rfl) yc16_48 rfl rfl) yc16_49 rfl rfl) yc16_50 rfl rfl) yc16_51 rfl rfl) yc16_52 rfl rfl) yc16_53 rfl rfl) yc16_54 rfl rfl) yc16_55 rfl rfl) yc16_56 rfl rfl) yc16_57 rfl rfl) yc16_58 rfl rfl) yc16_59 rfl rfl) yc16_60 rfl rfl)
theorem yl16 : link 1026 true (flip 16) (read b16) yv16 ws angular16 = true :=
  linkFull yt16 yc16 (by decide +kernel)
theorem mid16 : intermediateOK angular16 = true := by decide +kernel
theorem yc113_0 : block (columnOK true (flip 113) yv16 ws angular113) 0 1 = true := by decide +kernel
theorem yc113_1 : block (columnOK true (flip 113) yv16 ws angular113) 1 1 = true := by decide +kernel
theorem yc113_2 : block (columnOK true (flip 113) yv16 ws angular113) 2 1 = true := by decide +kernel
theorem yc113_3 : block (columnOK true (flip 113) yv16 ws angular113) 3 1 = true := by decide +kernel
theorem yc113_4 : block (columnOK true (flip 113) yv16 ws angular113) 4 1 = true := by decide +kernel
theorem yc113_5 : block (columnOK true (flip 113) yv16 ws angular113) 5 1 = true := by decide +kernel
theorem yc113_6 : block (columnOK true (flip 113) yv16 ws angular113) 6 1 = true := by decide +kernel
theorem yc113_7 : block (columnOK true (flip 113) yv16 ws angular113) 7 1 = true := by decide +kernel
theorem yc113_8 : block (columnOK true (flip 113) yv16 ws angular113) 8 1 = true := by decide +kernel
theorem yc113_9 : block (columnOK true (flip 113) yv16 ws angular113) 9 1 = true := by decide +kernel
theorem yc113_10 : block (columnOK true (flip 113) yv16 ws angular113) 10 1 = true := by decide +kernel
theorem yc113_11 : block (columnOK true (flip 113) yv16 ws angular113) 11 1 = true := by decide +kernel
theorem yc113_12 : block (columnOK true (flip 113) yv16 ws angular113) 12 1 = true := by decide +kernel
theorem yc113_13 : block (columnOK true (flip 113) yv16 ws angular113) 13 1 = true := by decide +kernel
theorem yc113_14 : block (columnOK true (flip 113) yv16 ws angular113) 14 1 = true := by decide +kernel
theorem yc113_15 : block (columnOK true (flip 113) yv16 ws angular113) 15 1 = true := by decide +kernel
theorem yc113_16 : block (columnOK true (flip 113) yv16 ws angular113) 16 1 = true := by decide +kernel
theorem yc113_17 : block (columnOK true (flip 113) yv16 ws angular113) 17 1 = true := by decide +kernel
theorem yc113_18 : block (columnOK true (flip 113) yv16 ws angular113) 18 1 = true := by decide +kernel
theorem yc113_19 : block (columnOK true (flip 113) yv16 ws angular113) 19 1 = true := by decide +kernel
theorem yc113_20 : block (columnOK true (flip 113) yv16 ws angular113) 20 1 = true := by decide +kernel
theorem yc113_21 : block (columnOK true (flip 113) yv16 ws angular113) 21 1 = true := by decide +kernel
theorem yc113_22 : block (columnOK true (flip 113) yv16 ws angular113) 22 1 = true := by decide +kernel
theorem yc113_23 : block (columnOK true (flip 113) yv16 ws angular113) 23 1 = true := by decide +kernel
theorem yc113_24 : block (columnOK true (flip 113) yv16 ws angular113) 24 1 = true := by decide +kernel
theorem yc113_25 : block (columnOK true (flip 113) yv16 ws angular113) 25 1 = true := by decide +kernel
theorem yc113_26 : block (columnOK true (flip 113) yv16 ws angular113) 26 1 = true := by decide +kernel
theorem yc113_27 : block (columnOK true (flip 113) yv16 ws angular113) 27 1 = true := by decide +kernel
theorem yc113_28 : block (columnOK true (flip 113) yv16 ws angular113) 28 1 = true := by decide +kernel
theorem yc113_29 : block (columnOK true (flip 113) yv16 ws angular113) 29 1 = true := by decide +kernel
theorem yc113_30 : block (columnOK true (flip 113) yv16 ws angular113) 30 1 = true := by decide +kernel
theorem yc113_31 : block (columnOK true (flip 113) yv16 ws angular113) 31 1 = true := by decide +kernel
theorem yc113_32 : block (columnOK true (flip 113) yv16 ws angular113) 32 1 = true := by decide +kernel
theorem yc113_33 : block (columnOK true (flip 113) yv16 ws angular113) 33 1 = true := by decide +kernel
theorem yc113_34 : block (columnOK true (flip 113) yv16 ws angular113) 34 1 = true := by decide +kernel
theorem yc113_35 : block (columnOK true (flip 113) yv16 ws angular113) 35 1 = true := by decide +kernel
theorem yc113_36 : block (columnOK true (flip 113) yv16 ws angular113) 36 1 = true := by decide +kernel
theorem yc113_37 : block (columnOK true (flip 113) yv16 ws angular113) 37 1 = true := by decide +kernel
theorem yc113_38 : block (columnOK true (flip 113) yv16 ws angular113) 38 1 = true := by decide +kernel
theorem yc113_39 : block (columnOK true (flip 113) yv16 ws angular113) 39 1 = true := by decide +kernel
theorem yc113_40 : block (columnOK true (flip 113) yv16 ws angular113) 40 1 = true := by decide +kernel
theorem yc113_41 : block (columnOK true (flip 113) yv16 ws angular113) 41 1 = true := by decide +kernel
theorem yc113_42 : block (columnOK true (flip 113) yv16 ws angular113) 42 1 = true := by decide +kernel
theorem yc113_43 : block (columnOK true (flip 113) yv16 ws angular113) 43 1 = true := by decide +kernel
theorem yc113_44 : block (columnOK true (flip 113) yv16 ws angular113) 44 1 = true := by decide +kernel
theorem yc113_45 : block (columnOK true (flip 113) yv16 ws angular113) 45 1 = true := by decide +kernel
theorem yc113_46 : block (columnOK true (flip 113) yv16 ws angular113) 46 1 = true := by decide +kernel
theorem yc113_47 : block (columnOK true (flip 113) yv16 ws angular113) 47 1 = true := by decide +kernel
theorem yc113_48 : block (columnOK true (flip 113) yv16 ws angular113) 48 1 = true := by decide +kernel
theorem yc113_49 : block (columnOK true (flip 113) yv16 ws angular113) 49 1 = true := by decide +kernel
theorem yc113_50 : block (columnOK true (flip 113) yv16 ws angular113) 50 1 = true := by decide +kernel
theorem yc113_51 : block (columnOK true (flip 113) yv16 ws angular113) 51 1 = true := by decide +kernel
theorem yc113_52 : block (columnOK true (flip 113) yv16 ws angular113) 52 1 = true := by decide +kernel
theorem yc113_53 : block (columnOK true (flip 113) yv16 ws angular113) 53 1 = true := by decide +kernel
theorem yc113_54 : block (columnOK true (flip 113) yv16 ws angular113) 54 1 = true := by decide +kernel
theorem yc113_55 : block (columnOK true (flip 113) yv16 ws angular113) 55 1 = true := by decide +kernel
theorem yc113_56 : block (columnOK true (flip 113) yv16 ws angular113) 56 1 = true := by decide +kernel
theorem yc113_57 : block (columnOK true (flip 113) yv16 ws angular113) 57 1 = true := by decide +kernel
theorem yc113_58 : block (columnOK true (flip 113) yv16 ws angular113) 58 1 = true := by decide +kernel
theorem yc113_59 : block (columnOK true (flip 113) yv16 ws angular113) 59 1 = true := by decide +kernel
theorem yc113_60 : block (columnOK true (flip 113) yv16 ws angular113) 60 1 = true := by decide +kernel
theorem yc113 : every (columnOK true (flip 113) yv16 ws angular113) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc113_0 yc113_1 rfl rfl) yc113_2 rfl rfl) yc113_3 rfl rfl) yc113_4 rfl rfl) yc113_5 rfl rfl) yc113_6 rfl rfl) yc113_7 rfl rfl) yc113_8 rfl rfl) yc113_9 rfl rfl) yc113_10 rfl rfl) yc113_11 rfl rfl) yc113_12 rfl rfl) yc113_13 rfl rfl) yc113_14 rfl rfl) yc113_15 rfl rfl) yc113_16 rfl rfl) yc113_17 rfl rfl) yc113_18 rfl rfl) yc113_19 rfl rfl) yc113_20 rfl rfl) yc113_21 rfl rfl) yc113_22 rfl rfl) yc113_23 rfl rfl) yc113_24 rfl rfl) yc113_25 rfl rfl) yc113_26 rfl rfl) yc113_27 rfl rfl) yc113_28 rfl rfl) yc113_29 rfl rfl) yc113_30 rfl rfl) yc113_31 rfl rfl) yc113_32 rfl rfl) yc113_33 rfl rfl) yc113_34 rfl rfl) yc113_35 rfl rfl) yc113_36 rfl rfl) yc113_37 rfl rfl) yc113_38 rfl rfl) yc113_39 rfl rfl) yc113_40 rfl rfl) yc113_41 rfl rfl) yc113_42 rfl rfl) yc113_43 rfl rfl) yc113_44 rfl rfl) yc113_45 rfl rfl) yc113_46 rfl rfl) yc113_47 rfl rfl) yc113_48 rfl rfl) yc113_49 rfl rfl) yc113_50 rfl rfl) yc113_51 rfl rfl) yc113_52 rfl rfl) yc113_53 rfl rfl) yc113_54 rfl rfl) yc113_55 rfl rfl) yc113_56 rfl rfl) yc113_57 rfl rfl) yc113_58 rfl rfl) yc113_59 rfl rfl) yc113_60 rfl rfl)
theorem yl113 : link 1026 true (flip 113) (read b16) yv16 ws angular113 = true :=
  linkFull yt16 yc113 (by decide +kernel)
theorem mid113 : intermediateOK angular113 = true := by decide +kernel
