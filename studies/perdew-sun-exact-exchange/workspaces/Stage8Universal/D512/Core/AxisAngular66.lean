import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a66 : Data := yReal 66
def b66 : Data := yImag 66
theorem yr66_0 : block (angChecks 66 a66 b66) 0 34 = true := angBlock_to_block 66 a66 b66 0 34 (by decide +kernel)
theorem yr66_1 : block (angChecks 66 a66 b66) 34 34 = true := angBlock_to_block 66 a66 b66 34 34 (by decide +kernel)
theorem yr66_2 : block (angChecks 66 a66 b66) 68 34 = true := angBlock_to_block 66 a66 b66 68 34 (by decide +kernel)
theorem yr66_3 : block (angChecks 66 a66 b66) 102 34 = true := angBlock_to_block 66 a66 b66 102 34 (by decide +kernel)
theorem yr66_4 : block (angChecks 66 a66 b66) 136 34 = true := angBlock_to_block 66 a66 b66 136 34 (by decide +kernel)
theorem yr66_5 : block (angChecks 66 a66 b66) 170 34 = true := angBlock_to_block 66 a66 b66 170 34 (by decide +kernel)
theorem yr66_6 : block (angChecks 66 a66 b66) 204 34 = true := angBlock_to_block 66 a66 b66 204 34 (by decide +kernel)
theorem yr66_7 : block (angChecks 66 a66 b66) 238 34 = true := angBlock_to_block 66 a66 b66 238 34 (by decide +kernel)
theorem yr66_8 : block (angChecks 66 a66 b66) 272 34 = true := angBlock_to_block 66 a66 b66 272 34 (by decide +kernel)
theorem yr66_9 : block (angChecks 66 a66 b66) 306 34 = true := angBlock_to_block 66 a66 b66 306 34 (by decide +kernel)
theorem yr66_10 : block (angChecks 66 a66 b66) 340 34 = true := angBlock_to_block 66 a66 b66 340 34 (by decide +kernel)
theorem yr66_11 : block (angChecks 66 a66 b66) 374 34 = true := angBlock_to_block 66 a66 b66 374 34 (by decide +kernel)
theorem yr66_12 : block (angChecks 66 a66 b66) 408 34 = true := angBlock_to_block 66 a66 b66 408 34 (by decide +kernel)
theorem yr66_13 : block (angChecks 66 a66 b66) 442 34 = true := angBlock_to_block 66 a66 b66 442 34 (by decide +kernel)
theorem yr66_14 : block (angChecks 66 a66 b66) 476 34 = true := angBlock_to_block 66 a66 b66 476 34 (by decide +kernel)
theorem yr66_15 : block (angChecks 66 a66 b66) 510 34 = true := angBlock_to_block 66 a66 b66 510 34 (by decide +kernel)
theorem yr66_16 : block (angChecks 66 a66 b66) 544 34 = true := angBlock_to_block 66 a66 b66 544 34 (by decide +kernel)
theorem yr66_17 : block (angChecks 66 a66 b66) 578 34 = true := angBlock_to_block 66 a66 b66 578 34 (by decide +kernel)
theorem yr66_18 : block (angChecks 66 a66 b66) 612 34 = true := angBlock_to_block 66 a66 b66 612 34 (by decide +kernel)
theorem yr66_19 : block (angChecks 66 a66 b66) 646 34 = true := angBlock_to_block 66 a66 b66 646 34 (by decide +kernel)
theorem yr66_20 : block (angChecks 66 a66 b66) 680 34 = true := angBlock_to_block 66 a66 b66 680 34 (by decide +kernel)
theorem yr66_21 : block (angChecks 66 a66 b66) 714 34 = true := angBlock_to_block 66 a66 b66 714 34 (by decide +kernel)
theorem yr66_22 : block (angChecks 66 a66 b66) 748 34 = true := angBlock_to_block 66 a66 b66 748 34 (by decide +kernel)
theorem yr66_23 : block (angChecks 66 a66 b66) 782 34 = true := angBlock_to_block 66 a66 b66 782 34 (by decide +kernel)
theorem yr66_24 : block (angChecks 66 a66 b66) 816 34 = true := angBlock_to_block 66 a66 b66 816 34 (by decide +kernel)
theorem yr66_25 : block (angChecks 66 a66 b66) 850 34 = true := angBlock_to_block 66 a66 b66 850 34 (by decide +kernel)
theorem yr66_26 : block (angChecks 66 a66 b66) 884 34 = true := angBlock_to_block 66 a66 b66 884 34 (by decide +kernel)
theorem yr66_27 : block (angChecks 66 a66 b66) 918 34 = true := angBlock_to_block 66 a66 b66 918 34 (by decide +kernel)
theorem yr66_28 : block (angChecks 66 a66 b66) 952 34 = true := angBlock_to_block 66 a66 b66 952 34 (by decide +kernel)
theorem yr66_29 : block (angChecks 66 a66 b66) 986 34 = true := angBlock_to_block 66 a66 b66 986 34 (by decide +kernel)
theorem yr66_30 : block (angChecks 66 a66 b66) 1020 6 = true := angBlock_to_block 66 a66 b66 1020 6 (by decide +kernel)
theorem yr66 : angularOK (ycell 66) (read a66) (read b66) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr66_0 yr66_1 rfl rfl) yr66_2 rfl rfl) yr66_3 rfl rfl) yr66_4 rfl rfl) yr66_5 rfl rfl) yr66_6 rfl rfl) yr66_7 rfl rfl) yr66_8 rfl rfl) yr66_9 rfl rfl) yr66_10 rfl rfl) yr66_11 rfl rfl) yr66_12 rfl rfl) yr66_13 rfl rfl) yr66_14 rfl rfl) yr66_15 rfl rfl) yr66_16 rfl rfl) yr66_17 rfl rfl) yr66_18 rfl rfl) yr66_19 rfl rfl) yr66_20 rfl rfl) yr66_21 rfl rfl) yr66_22 rfl rfl) yr66_23 rfl rfl) yr66_24 rfl rfl) yr66_25 rfl rfl) yr66_26 rfl rfl) yr66_27 rfl rfl) yr66_28 rfl rfl) yr66_29 rfl rfl) yr66_30 rfl rfl) (by decide +kernel)

def yv66 : PackedRows := yPacked 66
theorem yt66_0 : block (taylorOK (read b66) yv66) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 0 65 (by decide +kernel)
theorem yt66_1 : block (taylorOK (read b66) yv66) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 65 65 (by decide +kernel)
theorem yt66_2 : block (taylorOK (read b66) yv66) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 130 65 (by decide +kernel)
theorem yt66_3 : block (taylorOK (read b66) yv66) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 195 65 (by decide +kernel)
theorem yt66_4 : block (taylorOK (read b66) yv66) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 260 65 (by decide +kernel)
theorem yt66_5 : block (taylorOK (read b66) yv66) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 325 65 (by decide +kernel)
theorem yt66_6 : block (taylorOK (read b66) yv66) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 390 65 (by decide +kernel)
theorem yt66_7 : block (taylorOK (read b66) yv66) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 455 65 (by decide +kernel)
theorem yt66_8 : block (taylorOK (read b66) yv66) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 520 65 (by decide +kernel)
theorem yt66_9 : block (taylorOK (read b66) yv66) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 585 65 (by decide +kernel)
theorem yt66_10 : block (taylorOK (read b66) yv66) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 650 65 (by decide +kernel)
theorem yt66_11 : block (taylorOK (read b66) yv66) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 715 65 (by decide +kernel)
theorem yt66_12 : block (taylorOK (read b66) yv66) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 780 65 (by decide +kernel)
theorem yt66_13 : block (taylorOK (read b66) yv66) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 845 65 (by decide +kernel)
theorem yt66_14 : block (taylorOK (read b66) yv66) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 910 65 (by decide +kernel)
theorem yt66_15 : block (taylorOK (read b66) yv66) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b66 yv66 975 51 (by decide +kernel)
theorem yt66 : every (taylorOK (read b66) yv66) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt66_0 yt66_1 rfl rfl) yt66_2 rfl rfl) yt66_3 rfl rfl) yt66_4 rfl rfl) yt66_5 rfl rfl) yt66_6 rfl rfl) yt66_7 rfl rfl) yt66_8 rfl rfl) yt66_9 rfl rfl) yt66_10 rfl rfl) yt66_11 rfl rfl) yt66_12 rfl rfl) yt66_13 rfl rfl) yt66_14 rfl rfl) yt66_15 rfl rfl)
theorem yc66_0 : block (columnOK true (flip 66) yv66 ws angular66) 0 1 = true := by decide +kernel
theorem yc66_1 : block (columnOK true (flip 66) yv66 ws angular66) 1 1 = true := by decide +kernel
theorem yc66_2 : block (columnOK true (flip 66) yv66 ws angular66) 2 1 = true := by decide +kernel
theorem yc66_3 : block (columnOK true (flip 66) yv66 ws angular66) 3 1 = true := by decide +kernel
theorem yc66_4 : block (columnOK true (flip 66) yv66 ws angular66) 4 1 = true := by decide +kernel
theorem yc66_5 : block (columnOK true (flip 66) yv66 ws angular66) 5 1 = true := by decide +kernel
theorem yc66_6 : block (columnOK true (flip 66) yv66 ws angular66) 6 1 = true := by decide +kernel
theorem yc66_7 : block (columnOK true (flip 66) yv66 ws angular66) 7 1 = true := by decide +kernel
theorem yc66_8 : block (columnOK true (flip 66) yv66 ws angular66) 8 1 = true := by decide +kernel
theorem yc66_9 : block (columnOK true (flip 66) yv66 ws angular66) 9 1 = true := by decide +kernel
theorem yc66_10 : block (columnOK true (flip 66) yv66 ws angular66) 10 1 = true := by decide +kernel
theorem yc66_11 : block (columnOK true (flip 66) yv66 ws angular66) 11 1 = true := by decide +kernel
theorem yc66_12 : block (columnOK true (flip 66) yv66 ws angular66) 12 1 = true := by decide +kernel
theorem yc66_13 : block (columnOK true (flip 66) yv66 ws angular66) 13 1 = true := by decide +kernel
theorem yc66_14 : block (columnOK true (flip 66) yv66 ws angular66) 14 1 = true := by decide +kernel
theorem yc66_15 : block (columnOK true (flip 66) yv66 ws angular66) 15 1 = true := by decide +kernel
theorem yc66_16 : block (columnOK true (flip 66) yv66 ws angular66) 16 1 = true := by decide +kernel
theorem yc66_17 : block (columnOK true (flip 66) yv66 ws angular66) 17 1 = true := by decide +kernel
theorem yc66_18 : block (columnOK true (flip 66) yv66 ws angular66) 18 1 = true := by decide +kernel
theorem yc66_19 : block (columnOK true (flip 66) yv66 ws angular66) 19 1 = true := by decide +kernel
theorem yc66_20 : block (columnOK true (flip 66) yv66 ws angular66) 20 1 = true := by decide +kernel
theorem yc66_21 : block (columnOK true (flip 66) yv66 ws angular66) 21 1 = true := by decide +kernel
theorem yc66_22 : block (columnOK true (flip 66) yv66 ws angular66) 22 1 = true := by decide +kernel
theorem yc66_23 : block (columnOK true (flip 66) yv66 ws angular66) 23 1 = true := by decide +kernel
theorem yc66_24 : block (columnOK true (flip 66) yv66 ws angular66) 24 1 = true := by decide +kernel
theorem yc66_25 : block (columnOK true (flip 66) yv66 ws angular66) 25 1 = true := by decide +kernel
theorem yc66_26 : block (columnOK true (flip 66) yv66 ws angular66) 26 1 = true := by decide +kernel
theorem yc66_27 : block (columnOK true (flip 66) yv66 ws angular66) 27 1 = true := by decide +kernel
theorem yc66_28 : block (columnOK true (flip 66) yv66 ws angular66) 28 1 = true := by decide +kernel
theorem yc66_29 : block (columnOK true (flip 66) yv66 ws angular66) 29 1 = true := by decide +kernel
theorem yc66_30 : block (columnOK true (flip 66) yv66 ws angular66) 30 1 = true := by decide +kernel
theorem yc66_31 : block (columnOK true (flip 66) yv66 ws angular66) 31 1 = true := by decide +kernel
theorem yc66_32 : block (columnOK true (flip 66) yv66 ws angular66) 32 1 = true := by decide +kernel
theorem yc66_33 : block (columnOK true (flip 66) yv66 ws angular66) 33 1 = true := by decide +kernel
theorem yc66_34 : block (columnOK true (flip 66) yv66 ws angular66) 34 1 = true := by decide +kernel
theorem yc66_35 : block (columnOK true (flip 66) yv66 ws angular66) 35 1 = true := by decide +kernel
theorem yc66_36 : block (columnOK true (flip 66) yv66 ws angular66) 36 1 = true := by decide +kernel
theorem yc66_37 : block (columnOK true (flip 66) yv66 ws angular66) 37 1 = true := by decide +kernel
theorem yc66_38 : block (columnOK true (flip 66) yv66 ws angular66) 38 1 = true := by decide +kernel
theorem yc66_39 : block (columnOK true (flip 66) yv66 ws angular66) 39 1 = true := by decide +kernel
theorem yc66_40 : block (columnOK true (flip 66) yv66 ws angular66) 40 1 = true := by decide +kernel
theorem yc66_41 : block (columnOK true (flip 66) yv66 ws angular66) 41 1 = true := by decide +kernel
theorem yc66_42 : block (columnOK true (flip 66) yv66 ws angular66) 42 1 = true := by decide +kernel
theorem yc66_43 : block (columnOK true (flip 66) yv66 ws angular66) 43 1 = true := by decide +kernel
theorem yc66_44 : block (columnOK true (flip 66) yv66 ws angular66) 44 1 = true := by decide +kernel
theorem yc66_45 : block (columnOK true (flip 66) yv66 ws angular66) 45 1 = true := by decide +kernel
theorem yc66_46 : block (columnOK true (flip 66) yv66 ws angular66) 46 1 = true := by decide +kernel
theorem yc66_47 : block (columnOK true (flip 66) yv66 ws angular66) 47 1 = true := by decide +kernel
theorem yc66_48 : block (columnOK true (flip 66) yv66 ws angular66) 48 1 = true := by decide +kernel
theorem yc66_49 : block (columnOK true (flip 66) yv66 ws angular66) 49 1 = true := by decide +kernel
theorem yc66_50 : block (columnOK true (flip 66) yv66 ws angular66) 50 1 = true := by decide +kernel
theorem yc66_51 : block (columnOK true (flip 66) yv66 ws angular66) 51 1 = true := by decide +kernel
theorem yc66_52 : block (columnOK true (flip 66) yv66 ws angular66) 52 1 = true := by decide +kernel
theorem yc66_53 : block (columnOK true (flip 66) yv66 ws angular66) 53 1 = true := by decide +kernel
theorem yc66_54 : block (columnOK true (flip 66) yv66 ws angular66) 54 1 = true := by decide +kernel
theorem yc66_55 : block (columnOK true (flip 66) yv66 ws angular66) 55 1 = true := by decide +kernel
theorem yc66_56 : block (columnOK true (flip 66) yv66 ws angular66) 56 1 = true := by decide +kernel
theorem yc66_57 : block (columnOK true (flip 66) yv66 ws angular66) 57 1 = true := by decide +kernel
theorem yc66_58 : block (columnOK true (flip 66) yv66 ws angular66) 58 1 = true := by decide +kernel
theorem yc66_59 : block (columnOK true (flip 66) yv66 ws angular66) 59 1 = true := by decide +kernel
theorem yc66_60 : block (columnOK true (flip 66) yv66 ws angular66) 60 1 = true := by decide +kernel
theorem yc66 : every (columnOK true (flip 66) yv66 ws angular66) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc66_0 yc66_1 rfl rfl) yc66_2 rfl rfl) yc66_3 rfl rfl) yc66_4 rfl rfl) yc66_5 rfl rfl) yc66_6 rfl rfl) yc66_7 rfl rfl) yc66_8 rfl rfl) yc66_9 rfl rfl) yc66_10 rfl rfl) yc66_11 rfl rfl) yc66_12 rfl rfl) yc66_13 rfl rfl) yc66_14 rfl rfl) yc66_15 rfl rfl) yc66_16 rfl rfl) yc66_17 rfl rfl) yc66_18 rfl rfl) yc66_19 rfl rfl) yc66_20 rfl rfl) yc66_21 rfl rfl) yc66_22 rfl rfl) yc66_23 rfl rfl) yc66_24 rfl rfl) yc66_25 rfl rfl) yc66_26 rfl rfl) yc66_27 rfl rfl) yc66_28 rfl rfl) yc66_29 rfl rfl) yc66_30 rfl rfl) yc66_31 rfl rfl) yc66_32 rfl rfl) yc66_33 rfl rfl) yc66_34 rfl rfl) yc66_35 rfl rfl) yc66_36 rfl rfl) yc66_37 rfl rfl) yc66_38 rfl rfl) yc66_39 rfl rfl) yc66_40 rfl rfl) yc66_41 rfl rfl) yc66_42 rfl rfl) yc66_43 rfl rfl) yc66_44 rfl rfl) yc66_45 rfl rfl) yc66_46 rfl rfl) yc66_47 rfl rfl) yc66_48 rfl rfl) yc66_49 rfl rfl) yc66_50 rfl rfl) yc66_51 rfl rfl) yc66_52 rfl rfl) yc66_53 rfl rfl) yc66_54 rfl rfl) yc66_55 rfl rfl) yc66_56 rfl rfl) yc66_57 rfl rfl) yc66_58 rfl rfl) yc66_59 rfl rfl) yc66_60 rfl rfl)
theorem yl66 : link 1026 true (flip 66) (read b66) yv66 ws angular66 = true :=
  linkFull yt66 yc66 (by decide +kernel)
theorem mid66 : intermediateOK angular66 = true := by decide +kernel
theorem yc163_0 : block (columnOK true (flip 163) yv66 ws angular163) 0 1 = true := by decide +kernel
theorem yc163_1 : block (columnOK true (flip 163) yv66 ws angular163) 1 1 = true := by decide +kernel
theorem yc163_2 : block (columnOK true (flip 163) yv66 ws angular163) 2 1 = true := by decide +kernel
theorem yc163_3 : block (columnOK true (flip 163) yv66 ws angular163) 3 1 = true := by decide +kernel
theorem yc163_4 : block (columnOK true (flip 163) yv66 ws angular163) 4 1 = true := by decide +kernel
theorem yc163_5 : block (columnOK true (flip 163) yv66 ws angular163) 5 1 = true := by decide +kernel
theorem yc163_6 : block (columnOK true (flip 163) yv66 ws angular163) 6 1 = true := by decide +kernel
theorem yc163_7 : block (columnOK true (flip 163) yv66 ws angular163) 7 1 = true := by decide +kernel
theorem yc163_8 : block (columnOK true (flip 163) yv66 ws angular163) 8 1 = true := by decide +kernel
theorem yc163_9 : block (columnOK true (flip 163) yv66 ws angular163) 9 1 = true := by decide +kernel
theorem yc163_10 : block (columnOK true (flip 163) yv66 ws angular163) 10 1 = true := by decide +kernel
theorem yc163_11 : block (columnOK true (flip 163) yv66 ws angular163) 11 1 = true := by decide +kernel
theorem yc163_12 : block (columnOK true (flip 163) yv66 ws angular163) 12 1 = true := by decide +kernel
theorem yc163_13 : block (columnOK true (flip 163) yv66 ws angular163) 13 1 = true := by decide +kernel
theorem yc163_14 : block (columnOK true (flip 163) yv66 ws angular163) 14 1 = true := by decide +kernel
theorem yc163_15 : block (columnOK true (flip 163) yv66 ws angular163) 15 1 = true := by decide +kernel
theorem yc163_16 : block (columnOK true (flip 163) yv66 ws angular163) 16 1 = true := by decide +kernel
theorem yc163_17 : block (columnOK true (flip 163) yv66 ws angular163) 17 1 = true := by decide +kernel
theorem yc163_18 : block (columnOK true (flip 163) yv66 ws angular163) 18 1 = true := by decide +kernel
theorem yc163_19 : block (columnOK true (flip 163) yv66 ws angular163) 19 1 = true := by decide +kernel
theorem yc163_20 : block (columnOK true (flip 163) yv66 ws angular163) 20 1 = true := by decide +kernel
theorem yc163_21 : block (columnOK true (flip 163) yv66 ws angular163) 21 1 = true := by decide +kernel
theorem yc163_22 : block (columnOK true (flip 163) yv66 ws angular163) 22 1 = true := by decide +kernel
theorem yc163_23 : block (columnOK true (flip 163) yv66 ws angular163) 23 1 = true := by decide +kernel
theorem yc163_24 : block (columnOK true (flip 163) yv66 ws angular163) 24 1 = true := by decide +kernel
theorem yc163_25 : block (columnOK true (flip 163) yv66 ws angular163) 25 1 = true := by decide +kernel
theorem yc163_26 : block (columnOK true (flip 163) yv66 ws angular163) 26 1 = true := by decide +kernel
theorem yc163_27 : block (columnOK true (flip 163) yv66 ws angular163) 27 1 = true := by decide +kernel
theorem yc163_28 : block (columnOK true (flip 163) yv66 ws angular163) 28 1 = true := by decide +kernel
theorem yc163_29 : block (columnOK true (flip 163) yv66 ws angular163) 29 1 = true := by decide +kernel
theorem yc163_30 : block (columnOK true (flip 163) yv66 ws angular163) 30 1 = true := by decide +kernel
theorem yc163_31 : block (columnOK true (flip 163) yv66 ws angular163) 31 1 = true := by decide +kernel
theorem yc163_32 : block (columnOK true (flip 163) yv66 ws angular163) 32 1 = true := by decide +kernel
theorem yc163_33 : block (columnOK true (flip 163) yv66 ws angular163) 33 1 = true := by decide +kernel
theorem yc163_34 : block (columnOK true (flip 163) yv66 ws angular163) 34 1 = true := by decide +kernel
theorem yc163_35 : block (columnOK true (flip 163) yv66 ws angular163) 35 1 = true := by decide +kernel
theorem yc163_36 : block (columnOK true (flip 163) yv66 ws angular163) 36 1 = true := by decide +kernel
theorem yc163_37 : block (columnOK true (flip 163) yv66 ws angular163) 37 1 = true := by decide +kernel
theorem yc163_38 : block (columnOK true (flip 163) yv66 ws angular163) 38 1 = true := by decide +kernel
theorem yc163_39 : block (columnOK true (flip 163) yv66 ws angular163) 39 1 = true := by decide +kernel
theorem yc163_40 : block (columnOK true (flip 163) yv66 ws angular163) 40 1 = true := by decide +kernel
theorem yc163_41 : block (columnOK true (flip 163) yv66 ws angular163) 41 1 = true := by decide +kernel
theorem yc163_42 : block (columnOK true (flip 163) yv66 ws angular163) 42 1 = true := by decide +kernel
theorem yc163_43 : block (columnOK true (flip 163) yv66 ws angular163) 43 1 = true := by decide +kernel
theorem yc163_44 : block (columnOK true (flip 163) yv66 ws angular163) 44 1 = true := by decide +kernel
theorem yc163_45 : block (columnOK true (flip 163) yv66 ws angular163) 45 1 = true := by decide +kernel
theorem yc163_46 : block (columnOK true (flip 163) yv66 ws angular163) 46 1 = true := by decide +kernel
theorem yc163_47 : block (columnOK true (flip 163) yv66 ws angular163) 47 1 = true := by decide +kernel
theorem yc163_48 : block (columnOK true (flip 163) yv66 ws angular163) 48 1 = true := by decide +kernel
theorem yc163_49 : block (columnOK true (flip 163) yv66 ws angular163) 49 1 = true := by decide +kernel
theorem yc163_50 : block (columnOK true (flip 163) yv66 ws angular163) 50 1 = true := by decide +kernel
theorem yc163_51 : block (columnOK true (flip 163) yv66 ws angular163) 51 1 = true := by decide +kernel
theorem yc163_52 : block (columnOK true (flip 163) yv66 ws angular163) 52 1 = true := by decide +kernel
theorem yc163_53 : block (columnOK true (flip 163) yv66 ws angular163) 53 1 = true := by decide +kernel
theorem yc163_54 : block (columnOK true (flip 163) yv66 ws angular163) 54 1 = true := by decide +kernel
theorem yc163_55 : block (columnOK true (flip 163) yv66 ws angular163) 55 1 = true := by decide +kernel
theorem yc163_56 : block (columnOK true (flip 163) yv66 ws angular163) 56 1 = true := by decide +kernel
theorem yc163_57 : block (columnOK true (flip 163) yv66 ws angular163) 57 1 = true := by decide +kernel
theorem yc163_58 : block (columnOK true (flip 163) yv66 ws angular163) 58 1 = true := by decide +kernel
theorem yc163_59 : block (columnOK true (flip 163) yv66 ws angular163) 59 1 = true := by decide +kernel
theorem yc163_60 : block (columnOK true (flip 163) yv66 ws angular163) 60 1 = true := by decide +kernel
theorem yc163 : every (columnOK true (flip 163) yv66 ws angular163) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc163_0 yc163_1 rfl rfl) yc163_2 rfl rfl) yc163_3 rfl rfl) yc163_4 rfl rfl) yc163_5 rfl rfl) yc163_6 rfl rfl) yc163_7 rfl rfl) yc163_8 rfl rfl) yc163_9 rfl rfl) yc163_10 rfl rfl) yc163_11 rfl rfl) yc163_12 rfl rfl) yc163_13 rfl rfl) yc163_14 rfl rfl) yc163_15 rfl rfl) yc163_16 rfl rfl) yc163_17 rfl rfl) yc163_18 rfl rfl) yc163_19 rfl rfl) yc163_20 rfl rfl) yc163_21 rfl rfl) yc163_22 rfl rfl) yc163_23 rfl rfl) yc163_24 rfl rfl) yc163_25 rfl rfl) yc163_26 rfl rfl) yc163_27 rfl rfl) yc163_28 rfl rfl) yc163_29 rfl rfl) yc163_30 rfl rfl) yc163_31 rfl rfl) yc163_32 rfl rfl) yc163_33 rfl rfl) yc163_34 rfl rfl) yc163_35 rfl rfl) yc163_36 rfl rfl) yc163_37 rfl rfl) yc163_38 rfl rfl) yc163_39 rfl rfl) yc163_40 rfl rfl) yc163_41 rfl rfl) yc163_42 rfl rfl) yc163_43 rfl rfl) yc163_44 rfl rfl) yc163_45 rfl rfl) yc163_46 rfl rfl) yc163_47 rfl rfl) yc163_48 rfl rfl) yc163_49 rfl rfl) yc163_50 rfl rfl) yc163_51 rfl rfl) yc163_52 rfl rfl) yc163_53 rfl rfl) yc163_54 rfl rfl) yc163_55 rfl rfl) yc163_56 rfl rfl) yc163_57 rfl rfl) yc163_58 rfl rfl) yc163_59 rfl rfl) yc163_60 rfl rfl)
theorem yl163 : link 1026 true (flip 163) (read b66) yv66 ws angular163 = true :=
  linkFull yt66 yc163 (by decide +kernel)
theorem mid163 : intermediateOK angular163 = true := by decide +kernel
