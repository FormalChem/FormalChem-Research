import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a5 : Data := yReal 5
def b5 : Data := yImag 5
theorem yr5_0 : block (angChecks 5 a5 b5) 0 34 = true := angBlock_to_block 5 a5 b5 0 34 (by decide +kernel)
theorem yr5_1 : block (angChecks 5 a5 b5) 34 34 = true := angBlock_to_block 5 a5 b5 34 34 (by decide +kernel)
theorem yr5_2 : block (angChecks 5 a5 b5) 68 34 = true := angBlock_to_block 5 a5 b5 68 34 (by decide +kernel)
theorem yr5_3 : block (angChecks 5 a5 b5) 102 34 = true := angBlock_to_block 5 a5 b5 102 34 (by decide +kernel)
theorem yr5_4 : block (angChecks 5 a5 b5) 136 34 = true := angBlock_to_block 5 a5 b5 136 34 (by decide +kernel)
theorem yr5_5 : block (angChecks 5 a5 b5) 170 34 = true := angBlock_to_block 5 a5 b5 170 34 (by decide +kernel)
theorem yr5_6 : block (angChecks 5 a5 b5) 204 34 = true := angBlock_to_block 5 a5 b5 204 34 (by decide +kernel)
theorem yr5_7 : block (angChecks 5 a5 b5) 238 34 = true := angBlock_to_block 5 a5 b5 238 34 (by decide +kernel)
theorem yr5_8 : block (angChecks 5 a5 b5) 272 34 = true := angBlock_to_block 5 a5 b5 272 34 (by decide +kernel)
theorem yr5_9 : block (angChecks 5 a5 b5) 306 34 = true := angBlock_to_block 5 a5 b5 306 34 (by decide +kernel)
theorem yr5_10 : block (angChecks 5 a5 b5) 340 34 = true := angBlock_to_block 5 a5 b5 340 34 (by decide +kernel)
theorem yr5_11 : block (angChecks 5 a5 b5) 374 34 = true := angBlock_to_block 5 a5 b5 374 34 (by decide +kernel)
theorem yr5_12 : block (angChecks 5 a5 b5) 408 34 = true := angBlock_to_block 5 a5 b5 408 34 (by decide +kernel)
theorem yr5_13 : block (angChecks 5 a5 b5) 442 34 = true := angBlock_to_block 5 a5 b5 442 34 (by decide +kernel)
theorem yr5_14 : block (angChecks 5 a5 b5) 476 34 = true := angBlock_to_block 5 a5 b5 476 34 (by decide +kernel)
theorem yr5_15 : block (angChecks 5 a5 b5) 510 34 = true := angBlock_to_block 5 a5 b5 510 34 (by decide +kernel)
theorem yr5_16 : block (angChecks 5 a5 b5) 544 34 = true := angBlock_to_block 5 a5 b5 544 34 (by decide +kernel)
theorem yr5_17 : block (angChecks 5 a5 b5) 578 34 = true := angBlock_to_block 5 a5 b5 578 34 (by decide +kernel)
theorem yr5_18 : block (angChecks 5 a5 b5) 612 34 = true := angBlock_to_block 5 a5 b5 612 34 (by decide +kernel)
theorem yr5_19 : block (angChecks 5 a5 b5) 646 34 = true := angBlock_to_block 5 a5 b5 646 34 (by decide +kernel)
theorem yr5_20 : block (angChecks 5 a5 b5) 680 34 = true := angBlock_to_block 5 a5 b5 680 34 (by decide +kernel)
theorem yr5_21 : block (angChecks 5 a5 b5) 714 34 = true := angBlock_to_block 5 a5 b5 714 34 (by decide +kernel)
theorem yr5_22 : block (angChecks 5 a5 b5) 748 34 = true := angBlock_to_block 5 a5 b5 748 34 (by decide +kernel)
theorem yr5_23 : block (angChecks 5 a5 b5) 782 34 = true := angBlock_to_block 5 a5 b5 782 34 (by decide +kernel)
theorem yr5_24 : block (angChecks 5 a5 b5) 816 34 = true := angBlock_to_block 5 a5 b5 816 34 (by decide +kernel)
theorem yr5_25 : block (angChecks 5 a5 b5) 850 34 = true := angBlock_to_block 5 a5 b5 850 34 (by decide +kernel)
theorem yr5_26 : block (angChecks 5 a5 b5) 884 34 = true := angBlock_to_block 5 a5 b5 884 34 (by decide +kernel)
theorem yr5_27 : block (angChecks 5 a5 b5) 918 34 = true := angBlock_to_block 5 a5 b5 918 34 (by decide +kernel)
theorem yr5_28 : block (angChecks 5 a5 b5) 952 34 = true := angBlock_to_block 5 a5 b5 952 34 (by decide +kernel)
theorem yr5_29 : block (angChecks 5 a5 b5) 986 34 = true := angBlock_to_block 5 a5 b5 986 34 (by decide +kernel)
theorem yr5_30 : block (angChecks 5 a5 b5) 1020 6 = true := angBlock_to_block 5 a5 b5 1020 6 (by decide +kernel)
theorem yr5 : angularOK (ycell 5) (read a5) (read b5) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr5_0 yr5_1 rfl rfl) yr5_2 rfl rfl) yr5_3 rfl rfl) yr5_4 rfl rfl) yr5_5 rfl rfl) yr5_6 rfl rfl) yr5_7 rfl rfl) yr5_8 rfl rfl) yr5_9 rfl rfl) yr5_10 rfl rfl) yr5_11 rfl rfl) yr5_12 rfl rfl) yr5_13 rfl rfl) yr5_14 rfl rfl) yr5_15 rfl rfl) yr5_16 rfl rfl) yr5_17 rfl rfl) yr5_18 rfl rfl) yr5_19 rfl rfl) yr5_20 rfl rfl) yr5_21 rfl rfl) yr5_22 rfl rfl) yr5_23 rfl rfl) yr5_24 rfl rfl) yr5_25 rfl rfl) yr5_26 rfl rfl) yr5_27 rfl rfl) yr5_28 rfl rfl) yr5_29 rfl rfl) yr5_30 rfl rfl) (by decide +kernel)

def yv5 : PackedRows := yPacked 5
theorem yt5_0 : block (taylorOK (read b5) yv5) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 0 65 (by decide +kernel)
theorem yt5_1 : block (taylorOK (read b5) yv5) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 65 65 (by decide +kernel)
theorem yt5_2 : block (taylorOK (read b5) yv5) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 130 65 (by decide +kernel)
theorem yt5_3 : block (taylorOK (read b5) yv5) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 195 65 (by decide +kernel)
theorem yt5_4 : block (taylorOK (read b5) yv5) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 260 65 (by decide +kernel)
theorem yt5_5 : block (taylorOK (read b5) yv5) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 325 65 (by decide +kernel)
theorem yt5_6 : block (taylorOK (read b5) yv5) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 390 65 (by decide +kernel)
theorem yt5_7 : block (taylorOK (read b5) yv5) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 455 65 (by decide +kernel)
theorem yt5_8 : block (taylorOK (read b5) yv5) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 520 65 (by decide +kernel)
theorem yt5_9 : block (taylorOK (read b5) yv5) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 585 65 (by decide +kernel)
theorem yt5_10 : block (taylorOK (read b5) yv5) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 650 65 (by decide +kernel)
theorem yt5_11 : block (taylorOK (read b5) yv5) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 715 65 (by decide +kernel)
theorem yt5_12 : block (taylorOK (read b5) yv5) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 780 65 (by decide +kernel)
theorem yt5_13 : block (taylorOK (read b5) yv5) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 845 65 (by decide +kernel)
theorem yt5_14 : block (taylorOK (read b5) yv5) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 910 65 (by decide +kernel)
theorem yt5_15 : block (taylorOK (read b5) yv5) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b5 yv5 975 51 (by decide +kernel)
theorem yt5 : every (taylorOK (read b5) yv5) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt5_0 yt5_1 rfl rfl) yt5_2 rfl rfl) yt5_3 rfl rfl) yt5_4 rfl rfl) yt5_5 rfl rfl) yt5_6 rfl rfl) yt5_7 rfl rfl) yt5_8 rfl rfl) yt5_9 rfl rfl) yt5_10 rfl rfl) yt5_11 rfl rfl) yt5_12 rfl rfl) yt5_13 rfl rfl) yt5_14 rfl rfl) yt5_15 rfl rfl)
theorem yc5_0 : block (columnOK true (flip 5) yv5 ws angular5) 0 1 = true := by decide +kernel
theorem yc5_1 : block (columnOK true (flip 5) yv5 ws angular5) 1 1 = true := by decide +kernel
theorem yc5_2 : block (columnOK true (flip 5) yv5 ws angular5) 2 1 = true := by decide +kernel
theorem yc5_3 : block (columnOK true (flip 5) yv5 ws angular5) 3 1 = true := by decide +kernel
theorem yc5_4 : block (columnOK true (flip 5) yv5 ws angular5) 4 1 = true := by decide +kernel
theorem yc5_5 : block (columnOK true (flip 5) yv5 ws angular5) 5 1 = true := by decide +kernel
theorem yc5_6 : block (columnOK true (flip 5) yv5 ws angular5) 6 1 = true := by decide +kernel
theorem yc5_7 : block (columnOK true (flip 5) yv5 ws angular5) 7 1 = true := by decide +kernel
theorem yc5_8 : block (columnOK true (flip 5) yv5 ws angular5) 8 1 = true := by decide +kernel
theorem yc5_9 : block (columnOK true (flip 5) yv5 ws angular5) 9 1 = true := by decide +kernel
theorem yc5_10 : block (columnOK true (flip 5) yv5 ws angular5) 10 1 = true := by decide +kernel
theorem yc5_11 : block (columnOK true (flip 5) yv5 ws angular5) 11 1 = true := by decide +kernel
theorem yc5_12 : block (columnOK true (flip 5) yv5 ws angular5) 12 1 = true := by decide +kernel
theorem yc5_13 : block (columnOK true (flip 5) yv5 ws angular5) 13 1 = true := by decide +kernel
theorem yc5_14 : block (columnOK true (flip 5) yv5 ws angular5) 14 1 = true := by decide +kernel
theorem yc5_15 : block (columnOK true (flip 5) yv5 ws angular5) 15 1 = true := by decide +kernel
theorem yc5_16 : block (columnOK true (flip 5) yv5 ws angular5) 16 1 = true := by decide +kernel
theorem yc5_17 : block (columnOK true (flip 5) yv5 ws angular5) 17 1 = true := by decide +kernel
theorem yc5_18 : block (columnOK true (flip 5) yv5 ws angular5) 18 1 = true := by decide +kernel
theorem yc5_19 : block (columnOK true (flip 5) yv5 ws angular5) 19 1 = true := by decide +kernel
theorem yc5_20 : block (columnOK true (flip 5) yv5 ws angular5) 20 1 = true := by decide +kernel
theorem yc5_21 : block (columnOK true (flip 5) yv5 ws angular5) 21 1 = true := by decide +kernel
theorem yc5_22 : block (columnOK true (flip 5) yv5 ws angular5) 22 1 = true := by decide +kernel
theorem yc5_23 : block (columnOK true (flip 5) yv5 ws angular5) 23 1 = true := by decide +kernel
theorem yc5_24 : block (columnOK true (flip 5) yv5 ws angular5) 24 1 = true := by decide +kernel
theorem yc5_25 : block (columnOK true (flip 5) yv5 ws angular5) 25 1 = true := by decide +kernel
theorem yc5_26 : block (columnOK true (flip 5) yv5 ws angular5) 26 1 = true := by decide +kernel
theorem yc5_27 : block (columnOK true (flip 5) yv5 ws angular5) 27 1 = true := by decide +kernel
theorem yc5_28 : block (columnOK true (flip 5) yv5 ws angular5) 28 1 = true := by decide +kernel
theorem yc5_29 : block (columnOK true (flip 5) yv5 ws angular5) 29 1 = true := by decide +kernel
theorem yc5_30 : block (columnOK true (flip 5) yv5 ws angular5) 30 1 = true := by decide +kernel
theorem yc5_31 : block (columnOK true (flip 5) yv5 ws angular5) 31 1 = true := by decide +kernel
theorem yc5_32 : block (columnOK true (flip 5) yv5 ws angular5) 32 1 = true := by decide +kernel
theorem yc5_33 : block (columnOK true (flip 5) yv5 ws angular5) 33 1 = true := by decide +kernel
theorem yc5_34 : block (columnOK true (flip 5) yv5 ws angular5) 34 1 = true := by decide +kernel
theorem yc5_35 : block (columnOK true (flip 5) yv5 ws angular5) 35 1 = true := by decide +kernel
theorem yc5_36 : block (columnOK true (flip 5) yv5 ws angular5) 36 1 = true := by decide +kernel
theorem yc5_37 : block (columnOK true (flip 5) yv5 ws angular5) 37 1 = true := by decide +kernel
theorem yc5_38 : block (columnOK true (flip 5) yv5 ws angular5) 38 1 = true := by decide +kernel
theorem yc5_39 : block (columnOK true (flip 5) yv5 ws angular5) 39 1 = true := by decide +kernel
theorem yc5_40 : block (columnOK true (flip 5) yv5 ws angular5) 40 1 = true := by decide +kernel
theorem yc5_41 : block (columnOK true (flip 5) yv5 ws angular5) 41 1 = true := by decide +kernel
theorem yc5_42 : block (columnOK true (flip 5) yv5 ws angular5) 42 1 = true := by decide +kernel
theorem yc5_43 : block (columnOK true (flip 5) yv5 ws angular5) 43 1 = true := by decide +kernel
theorem yc5_44 : block (columnOK true (flip 5) yv5 ws angular5) 44 1 = true := by decide +kernel
theorem yc5_45 : block (columnOK true (flip 5) yv5 ws angular5) 45 1 = true := by decide +kernel
theorem yc5_46 : block (columnOK true (flip 5) yv5 ws angular5) 46 1 = true := by decide +kernel
theorem yc5_47 : block (columnOK true (flip 5) yv5 ws angular5) 47 1 = true := by decide +kernel
theorem yc5_48 : block (columnOK true (flip 5) yv5 ws angular5) 48 1 = true := by decide +kernel
theorem yc5_49 : block (columnOK true (flip 5) yv5 ws angular5) 49 1 = true := by decide +kernel
theorem yc5_50 : block (columnOK true (flip 5) yv5 ws angular5) 50 1 = true := by decide +kernel
theorem yc5_51 : block (columnOK true (flip 5) yv5 ws angular5) 51 1 = true := by decide +kernel
theorem yc5_52 : block (columnOK true (flip 5) yv5 ws angular5) 52 1 = true := by decide +kernel
theorem yc5_53 : block (columnOK true (flip 5) yv5 ws angular5) 53 1 = true := by decide +kernel
theorem yc5_54 : block (columnOK true (flip 5) yv5 ws angular5) 54 1 = true := by decide +kernel
theorem yc5_55 : block (columnOK true (flip 5) yv5 ws angular5) 55 1 = true := by decide +kernel
theorem yc5_56 : block (columnOK true (flip 5) yv5 ws angular5) 56 1 = true := by decide +kernel
theorem yc5_57 : block (columnOK true (flip 5) yv5 ws angular5) 57 1 = true := by decide +kernel
theorem yc5_58 : block (columnOK true (flip 5) yv5 ws angular5) 58 1 = true := by decide +kernel
theorem yc5_59 : block (columnOK true (flip 5) yv5 ws angular5) 59 1 = true := by decide +kernel
theorem yc5_60 : block (columnOK true (flip 5) yv5 ws angular5) 60 1 = true := by decide +kernel
theorem yc5 : every (columnOK true (flip 5) yv5 ws angular5) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc5_0 yc5_1 rfl rfl) yc5_2 rfl rfl) yc5_3 rfl rfl) yc5_4 rfl rfl) yc5_5 rfl rfl) yc5_6 rfl rfl) yc5_7 rfl rfl) yc5_8 rfl rfl) yc5_9 rfl rfl) yc5_10 rfl rfl) yc5_11 rfl rfl) yc5_12 rfl rfl) yc5_13 rfl rfl) yc5_14 rfl rfl) yc5_15 rfl rfl) yc5_16 rfl rfl) yc5_17 rfl rfl) yc5_18 rfl rfl) yc5_19 rfl rfl) yc5_20 rfl rfl) yc5_21 rfl rfl) yc5_22 rfl rfl) yc5_23 rfl rfl) yc5_24 rfl rfl) yc5_25 rfl rfl) yc5_26 rfl rfl) yc5_27 rfl rfl) yc5_28 rfl rfl) yc5_29 rfl rfl) yc5_30 rfl rfl) yc5_31 rfl rfl) yc5_32 rfl rfl) yc5_33 rfl rfl) yc5_34 rfl rfl) yc5_35 rfl rfl) yc5_36 rfl rfl) yc5_37 rfl rfl) yc5_38 rfl rfl) yc5_39 rfl rfl) yc5_40 rfl rfl) yc5_41 rfl rfl) yc5_42 rfl rfl) yc5_43 rfl rfl) yc5_44 rfl rfl) yc5_45 rfl rfl) yc5_46 rfl rfl) yc5_47 rfl rfl) yc5_48 rfl rfl) yc5_49 rfl rfl) yc5_50 rfl rfl) yc5_51 rfl rfl) yc5_52 rfl rfl) yc5_53 rfl rfl) yc5_54 rfl rfl) yc5_55 rfl rfl) yc5_56 rfl rfl) yc5_57 rfl rfl) yc5_58 rfl rfl) yc5_59 rfl rfl) yc5_60 rfl rfl)
theorem yl5 : link 1026 true (flip 5) (read b5) yv5 ws angular5 = true :=
  linkFull yt5 yc5 (by decide +kernel)
theorem mid5 : intermediateOK angular5 = true := by decide +kernel
theorem yc102_0 : block (columnOK true (flip 102) yv5 ws angular102) 0 1 = true := by decide +kernel
theorem yc102_1 : block (columnOK true (flip 102) yv5 ws angular102) 1 1 = true := by decide +kernel
theorem yc102_2 : block (columnOK true (flip 102) yv5 ws angular102) 2 1 = true := by decide +kernel
theorem yc102_3 : block (columnOK true (flip 102) yv5 ws angular102) 3 1 = true := by decide +kernel
theorem yc102_4 : block (columnOK true (flip 102) yv5 ws angular102) 4 1 = true := by decide +kernel
theorem yc102_5 : block (columnOK true (flip 102) yv5 ws angular102) 5 1 = true := by decide +kernel
theorem yc102_6 : block (columnOK true (flip 102) yv5 ws angular102) 6 1 = true := by decide +kernel
theorem yc102_7 : block (columnOK true (flip 102) yv5 ws angular102) 7 1 = true := by decide +kernel
theorem yc102_8 : block (columnOK true (flip 102) yv5 ws angular102) 8 1 = true := by decide +kernel
theorem yc102_9 : block (columnOK true (flip 102) yv5 ws angular102) 9 1 = true := by decide +kernel
theorem yc102_10 : block (columnOK true (flip 102) yv5 ws angular102) 10 1 = true := by decide +kernel
theorem yc102_11 : block (columnOK true (flip 102) yv5 ws angular102) 11 1 = true := by decide +kernel
theorem yc102_12 : block (columnOK true (flip 102) yv5 ws angular102) 12 1 = true := by decide +kernel
theorem yc102_13 : block (columnOK true (flip 102) yv5 ws angular102) 13 1 = true := by decide +kernel
theorem yc102_14 : block (columnOK true (flip 102) yv5 ws angular102) 14 1 = true := by decide +kernel
theorem yc102_15 : block (columnOK true (flip 102) yv5 ws angular102) 15 1 = true := by decide +kernel
theorem yc102_16 : block (columnOK true (flip 102) yv5 ws angular102) 16 1 = true := by decide +kernel
theorem yc102_17 : block (columnOK true (flip 102) yv5 ws angular102) 17 1 = true := by decide +kernel
theorem yc102_18 : block (columnOK true (flip 102) yv5 ws angular102) 18 1 = true := by decide +kernel
theorem yc102_19 : block (columnOK true (flip 102) yv5 ws angular102) 19 1 = true := by decide +kernel
theorem yc102_20 : block (columnOK true (flip 102) yv5 ws angular102) 20 1 = true := by decide +kernel
theorem yc102_21 : block (columnOK true (flip 102) yv5 ws angular102) 21 1 = true := by decide +kernel
theorem yc102_22 : block (columnOK true (flip 102) yv5 ws angular102) 22 1 = true := by decide +kernel
theorem yc102_23 : block (columnOK true (flip 102) yv5 ws angular102) 23 1 = true := by decide +kernel
theorem yc102_24 : block (columnOK true (flip 102) yv5 ws angular102) 24 1 = true := by decide +kernel
theorem yc102_25 : block (columnOK true (flip 102) yv5 ws angular102) 25 1 = true := by decide +kernel
theorem yc102_26 : block (columnOK true (flip 102) yv5 ws angular102) 26 1 = true := by decide +kernel
theorem yc102_27 : block (columnOK true (flip 102) yv5 ws angular102) 27 1 = true := by decide +kernel
theorem yc102_28 : block (columnOK true (flip 102) yv5 ws angular102) 28 1 = true := by decide +kernel
theorem yc102_29 : block (columnOK true (flip 102) yv5 ws angular102) 29 1 = true := by decide +kernel
theorem yc102_30 : block (columnOK true (flip 102) yv5 ws angular102) 30 1 = true := by decide +kernel
theorem yc102_31 : block (columnOK true (flip 102) yv5 ws angular102) 31 1 = true := by decide +kernel
theorem yc102_32 : block (columnOK true (flip 102) yv5 ws angular102) 32 1 = true := by decide +kernel
theorem yc102_33 : block (columnOK true (flip 102) yv5 ws angular102) 33 1 = true := by decide +kernel
theorem yc102_34 : block (columnOK true (flip 102) yv5 ws angular102) 34 1 = true := by decide +kernel
theorem yc102_35 : block (columnOK true (flip 102) yv5 ws angular102) 35 1 = true := by decide +kernel
theorem yc102_36 : block (columnOK true (flip 102) yv5 ws angular102) 36 1 = true := by decide +kernel
theorem yc102_37 : block (columnOK true (flip 102) yv5 ws angular102) 37 1 = true := by decide +kernel
theorem yc102_38 : block (columnOK true (flip 102) yv5 ws angular102) 38 1 = true := by decide +kernel
theorem yc102_39 : block (columnOK true (flip 102) yv5 ws angular102) 39 1 = true := by decide +kernel
theorem yc102_40 : block (columnOK true (flip 102) yv5 ws angular102) 40 1 = true := by decide +kernel
theorem yc102_41 : block (columnOK true (flip 102) yv5 ws angular102) 41 1 = true := by decide +kernel
theorem yc102_42 : block (columnOK true (flip 102) yv5 ws angular102) 42 1 = true := by decide +kernel
theorem yc102_43 : block (columnOK true (flip 102) yv5 ws angular102) 43 1 = true := by decide +kernel
theorem yc102_44 : block (columnOK true (flip 102) yv5 ws angular102) 44 1 = true := by decide +kernel
theorem yc102_45 : block (columnOK true (flip 102) yv5 ws angular102) 45 1 = true := by decide +kernel
theorem yc102_46 : block (columnOK true (flip 102) yv5 ws angular102) 46 1 = true := by decide +kernel
theorem yc102_47 : block (columnOK true (flip 102) yv5 ws angular102) 47 1 = true := by decide +kernel
theorem yc102_48 : block (columnOK true (flip 102) yv5 ws angular102) 48 1 = true := by decide +kernel
theorem yc102_49 : block (columnOK true (flip 102) yv5 ws angular102) 49 1 = true := by decide +kernel
theorem yc102_50 : block (columnOK true (flip 102) yv5 ws angular102) 50 1 = true := by decide +kernel
theorem yc102_51 : block (columnOK true (flip 102) yv5 ws angular102) 51 1 = true := by decide +kernel
theorem yc102_52 : block (columnOK true (flip 102) yv5 ws angular102) 52 1 = true := by decide +kernel
theorem yc102_53 : block (columnOK true (flip 102) yv5 ws angular102) 53 1 = true := by decide +kernel
theorem yc102_54 : block (columnOK true (flip 102) yv5 ws angular102) 54 1 = true := by decide +kernel
theorem yc102_55 : block (columnOK true (flip 102) yv5 ws angular102) 55 1 = true := by decide +kernel
theorem yc102_56 : block (columnOK true (flip 102) yv5 ws angular102) 56 1 = true := by decide +kernel
theorem yc102_57 : block (columnOK true (flip 102) yv5 ws angular102) 57 1 = true := by decide +kernel
theorem yc102_58 : block (columnOK true (flip 102) yv5 ws angular102) 58 1 = true := by decide +kernel
theorem yc102_59 : block (columnOK true (flip 102) yv5 ws angular102) 59 1 = true := by decide +kernel
theorem yc102_60 : block (columnOK true (flip 102) yv5 ws angular102) 60 1 = true := by decide +kernel
theorem yc102 : every (columnOK true (flip 102) yv5 ws angular102) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc102_0 yc102_1 rfl rfl) yc102_2 rfl rfl) yc102_3 rfl rfl) yc102_4 rfl rfl) yc102_5 rfl rfl) yc102_6 rfl rfl) yc102_7 rfl rfl) yc102_8 rfl rfl) yc102_9 rfl rfl) yc102_10 rfl rfl) yc102_11 rfl rfl) yc102_12 rfl rfl) yc102_13 rfl rfl) yc102_14 rfl rfl) yc102_15 rfl rfl) yc102_16 rfl rfl) yc102_17 rfl rfl) yc102_18 rfl rfl) yc102_19 rfl rfl) yc102_20 rfl rfl) yc102_21 rfl rfl) yc102_22 rfl rfl) yc102_23 rfl rfl) yc102_24 rfl rfl) yc102_25 rfl rfl) yc102_26 rfl rfl) yc102_27 rfl rfl) yc102_28 rfl rfl) yc102_29 rfl rfl) yc102_30 rfl rfl) yc102_31 rfl rfl) yc102_32 rfl rfl) yc102_33 rfl rfl) yc102_34 rfl rfl) yc102_35 rfl rfl) yc102_36 rfl rfl) yc102_37 rfl rfl) yc102_38 rfl rfl) yc102_39 rfl rfl) yc102_40 rfl rfl) yc102_41 rfl rfl) yc102_42 rfl rfl) yc102_43 rfl rfl) yc102_44 rfl rfl) yc102_45 rfl rfl) yc102_46 rfl rfl) yc102_47 rfl rfl) yc102_48 rfl rfl) yc102_49 rfl rfl) yc102_50 rfl rfl) yc102_51 rfl rfl) yc102_52 rfl rfl) yc102_53 rfl rfl) yc102_54 rfl rfl) yc102_55 rfl rfl) yc102_56 rfl rfl) yc102_57 rfl rfl) yc102_58 rfl rfl) yc102_59 rfl rfl) yc102_60 rfl rfl)
theorem yl102 : link 1026 true (flip 102) (read b5) yv5 ws angular102 = true :=
  linkFull yt5 yc102 (by decide +kernel)
theorem mid102 : intermediateOK angular102 = true := by decide +kernel
