import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a18 : Data := yReal 18
def b18 : Data := yImag 18
theorem yr18_0 : block (angChecks 18 a18 b18) 0 34 = true := angBlock_to_block 18 a18 b18 0 34 (by decide +kernel)
theorem yr18_1 : block (angChecks 18 a18 b18) 34 34 = true := angBlock_to_block 18 a18 b18 34 34 (by decide +kernel)
theorem yr18_2 : block (angChecks 18 a18 b18) 68 34 = true := angBlock_to_block 18 a18 b18 68 34 (by decide +kernel)
theorem yr18_3 : block (angChecks 18 a18 b18) 102 34 = true := angBlock_to_block 18 a18 b18 102 34 (by decide +kernel)
theorem yr18_4 : block (angChecks 18 a18 b18) 136 34 = true := angBlock_to_block 18 a18 b18 136 34 (by decide +kernel)
theorem yr18_5 : block (angChecks 18 a18 b18) 170 34 = true := angBlock_to_block 18 a18 b18 170 34 (by decide +kernel)
theorem yr18_6 : block (angChecks 18 a18 b18) 204 34 = true := angBlock_to_block 18 a18 b18 204 34 (by decide +kernel)
theorem yr18_7 : block (angChecks 18 a18 b18) 238 34 = true := angBlock_to_block 18 a18 b18 238 34 (by decide +kernel)
theorem yr18_8 : block (angChecks 18 a18 b18) 272 34 = true := angBlock_to_block 18 a18 b18 272 34 (by decide +kernel)
theorem yr18_9 : block (angChecks 18 a18 b18) 306 34 = true := angBlock_to_block 18 a18 b18 306 34 (by decide +kernel)
theorem yr18_10 : block (angChecks 18 a18 b18) 340 34 = true := angBlock_to_block 18 a18 b18 340 34 (by decide +kernel)
theorem yr18_11 : block (angChecks 18 a18 b18) 374 34 = true := angBlock_to_block 18 a18 b18 374 34 (by decide +kernel)
theorem yr18_12 : block (angChecks 18 a18 b18) 408 34 = true := angBlock_to_block 18 a18 b18 408 34 (by decide +kernel)
theorem yr18_13 : block (angChecks 18 a18 b18) 442 34 = true := angBlock_to_block 18 a18 b18 442 34 (by decide +kernel)
theorem yr18_14 : block (angChecks 18 a18 b18) 476 34 = true := angBlock_to_block 18 a18 b18 476 34 (by decide +kernel)
theorem yr18_15 : block (angChecks 18 a18 b18) 510 34 = true := angBlock_to_block 18 a18 b18 510 34 (by decide +kernel)
theorem yr18_16 : block (angChecks 18 a18 b18) 544 34 = true := angBlock_to_block 18 a18 b18 544 34 (by decide +kernel)
theorem yr18_17 : block (angChecks 18 a18 b18) 578 34 = true := angBlock_to_block 18 a18 b18 578 34 (by decide +kernel)
theorem yr18_18 : block (angChecks 18 a18 b18) 612 34 = true := angBlock_to_block 18 a18 b18 612 34 (by decide +kernel)
theorem yr18_19 : block (angChecks 18 a18 b18) 646 34 = true := angBlock_to_block 18 a18 b18 646 34 (by decide +kernel)
theorem yr18_20 : block (angChecks 18 a18 b18) 680 34 = true := angBlock_to_block 18 a18 b18 680 34 (by decide +kernel)
theorem yr18_21 : block (angChecks 18 a18 b18) 714 34 = true := angBlock_to_block 18 a18 b18 714 34 (by decide +kernel)
theorem yr18_22 : block (angChecks 18 a18 b18) 748 34 = true := angBlock_to_block 18 a18 b18 748 34 (by decide +kernel)
theorem yr18_23 : block (angChecks 18 a18 b18) 782 34 = true := angBlock_to_block 18 a18 b18 782 34 (by decide +kernel)
theorem yr18_24 : block (angChecks 18 a18 b18) 816 34 = true := angBlock_to_block 18 a18 b18 816 34 (by decide +kernel)
theorem yr18_25 : block (angChecks 18 a18 b18) 850 34 = true := angBlock_to_block 18 a18 b18 850 34 (by decide +kernel)
theorem yr18_26 : block (angChecks 18 a18 b18) 884 34 = true := angBlock_to_block 18 a18 b18 884 34 (by decide +kernel)
theorem yr18_27 : block (angChecks 18 a18 b18) 918 34 = true := angBlock_to_block 18 a18 b18 918 34 (by decide +kernel)
theorem yr18_28 : block (angChecks 18 a18 b18) 952 34 = true := angBlock_to_block 18 a18 b18 952 34 (by decide +kernel)
theorem yr18_29 : block (angChecks 18 a18 b18) 986 34 = true := angBlock_to_block 18 a18 b18 986 34 (by decide +kernel)
theorem yr18_30 : block (angChecks 18 a18 b18) 1020 6 = true := angBlock_to_block 18 a18 b18 1020 6 (by decide +kernel)
theorem yr18 : angularOK (ycell 18) (read a18) (read b18) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr18_0 yr18_1 rfl rfl) yr18_2 rfl rfl) yr18_3 rfl rfl) yr18_4 rfl rfl) yr18_5 rfl rfl) yr18_6 rfl rfl) yr18_7 rfl rfl) yr18_8 rfl rfl) yr18_9 rfl rfl) yr18_10 rfl rfl) yr18_11 rfl rfl) yr18_12 rfl rfl) yr18_13 rfl rfl) yr18_14 rfl rfl) yr18_15 rfl rfl) yr18_16 rfl rfl) yr18_17 rfl rfl) yr18_18 rfl rfl) yr18_19 rfl rfl) yr18_20 rfl rfl) yr18_21 rfl rfl) yr18_22 rfl rfl) yr18_23 rfl rfl) yr18_24 rfl rfl) yr18_25 rfl rfl) yr18_26 rfl rfl) yr18_27 rfl rfl) yr18_28 rfl rfl) yr18_29 rfl rfl) yr18_30 rfl rfl) (by decide +kernel)

def yv18 : PackedRows := yPacked 18
theorem yt18_0 : block (taylorOK (read b18) yv18) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 0 65 (by decide +kernel)
theorem yt18_1 : block (taylorOK (read b18) yv18) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 65 65 (by decide +kernel)
theorem yt18_2 : block (taylorOK (read b18) yv18) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 130 65 (by decide +kernel)
theorem yt18_3 : block (taylorOK (read b18) yv18) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 195 65 (by decide +kernel)
theorem yt18_4 : block (taylorOK (read b18) yv18) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 260 65 (by decide +kernel)
theorem yt18_5 : block (taylorOK (read b18) yv18) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 325 65 (by decide +kernel)
theorem yt18_6 : block (taylorOK (read b18) yv18) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 390 65 (by decide +kernel)
theorem yt18_7 : block (taylorOK (read b18) yv18) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 455 65 (by decide +kernel)
theorem yt18_8 : block (taylorOK (read b18) yv18) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 520 65 (by decide +kernel)
theorem yt18_9 : block (taylorOK (read b18) yv18) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 585 65 (by decide +kernel)
theorem yt18_10 : block (taylorOK (read b18) yv18) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 650 65 (by decide +kernel)
theorem yt18_11 : block (taylorOK (read b18) yv18) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 715 65 (by decide +kernel)
theorem yt18_12 : block (taylorOK (read b18) yv18) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 780 65 (by decide +kernel)
theorem yt18_13 : block (taylorOK (read b18) yv18) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 845 65 (by decide +kernel)
theorem yt18_14 : block (taylorOK (read b18) yv18) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 910 65 (by decide +kernel)
theorem yt18_15 : block (taylorOK (read b18) yv18) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b18 yv18 975 51 (by decide +kernel)
theorem yt18 : every (taylorOK (read b18) yv18) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt18_0 yt18_1 rfl rfl) yt18_2 rfl rfl) yt18_3 rfl rfl) yt18_4 rfl rfl) yt18_5 rfl rfl) yt18_6 rfl rfl) yt18_7 rfl rfl) yt18_8 rfl rfl) yt18_9 rfl rfl) yt18_10 rfl rfl) yt18_11 rfl rfl) yt18_12 rfl rfl) yt18_13 rfl rfl) yt18_14 rfl rfl) yt18_15 rfl rfl)
theorem yc18_0 : block (columnOK true (flip 18) yv18 ws angular18) 0 1 = true := by decide +kernel
theorem yc18_1 : block (columnOK true (flip 18) yv18 ws angular18) 1 1 = true := by decide +kernel
theorem yc18_2 : block (columnOK true (flip 18) yv18 ws angular18) 2 1 = true := by decide +kernel
theorem yc18_3 : block (columnOK true (flip 18) yv18 ws angular18) 3 1 = true := by decide +kernel
theorem yc18_4 : block (columnOK true (flip 18) yv18 ws angular18) 4 1 = true := by decide +kernel
theorem yc18_5 : block (columnOK true (flip 18) yv18 ws angular18) 5 1 = true := by decide +kernel
theorem yc18_6 : block (columnOK true (flip 18) yv18 ws angular18) 6 1 = true := by decide +kernel
theorem yc18_7 : block (columnOK true (flip 18) yv18 ws angular18) 7 1 = true := by decide +kernel
theorem yc18_8 : block (columnOK true (flip 18) yv18 ws angular18) 8 1 = true := by decide +kernel
theorem yc18_9 : block (columnOK true (flip 18) yv18 ws angular18) 9 1 = true := by decide +kernel
theorem yc18_10 : block (columnOK true (flip 18) yv18 ws angular18) 10 1 = true := by decide +kernel
theorem yc18_11 : block (columnOK true (flip 18) yv18 ws angular18) 11 1 = true := by decide +kernel
theorem yc18_12 : block (columnOK true (flip 18) yv18 ws angular18) 12 1 = true := by decide +kernel
theorem yc18_13 : block (columnOK true (flip 18) yv18 ws angular18) 13 1 = true := by decide +kernel
theorem yc18_14 : block (columnOK true (flip 18) yv18 ws angular18) 14 1 = true := by decide +kernel
theorem yc18_15 : block (columnOK true (flip 18) yv18 ws angular18) 15 1 = true := by decide +kernel
theorem yc18_16 : block (columnOK true (flip 18) yv18 ws angular18) 16 1 = true := by decide +kernel
theorem yc18_17 : block (columnOK true (flip 18) yv18 ws angular18) 17 1 = true := by decide +kernel
theorem yc18_18 : block (columnOK true (flip 18) yv18 ws angular18) 18 1 = true := by decide +kernel
theorem yc18_19 : block (columnOK true (flip 18) yv18 ws angular18) 19 1 = true := by decide +kernel
theorem yc18_20 : block (columnOK true (flip 18) yv18 ws angular18) 20 1 = true := by decide +kernel
theorem yc18_21 : block (columnOK true (flip 18) yv18 ws angular18) 21 1 = true := by decide +kernel
theorem yc18_22 : block (columnOK true (flip 18) yv18 ws angular18) 22 1 = true := by decide +kernel
theorem yc18_23 : block (columnOK true (flip 18) yv18 ws angular18) 23 1 = true := by decide +kernel
theorem yc18_24 : block (columnOK true (flip 18) yv18 ws angular18) 24 1 = true := by decide +kernel
theorem yc18_25 : block (columnOK true (flip 18) yv18 ws angular18) 25 1 = true := by decide +kernel
theorem yc18_26 : block (columnOK true (flip 18) yv18 ws angular18) 26 1 = true := by decide +kernel
theorem yc18_27 : block (columnOK true (flip 18) yv18 ws angular18) 27 1 = true := by decide +kernel
theorem yc18_28 : block (columnOK true (flip 18) yv18 ws angular18) 28 1 = true := by decide +kernel
theorem yc18_29 : block (columnOK true (flip 18) yv18 ws angular18) 29 1 = true := by decide +kernel
theorem yc18_30 : block (columnOK true (flip 18) yv18 ws angular18) 30 1 = true := by decide +kernel
theorem yc18_31 : block (columnOK true (flip 18) yv18 ws angular18) 31 1 = true := by decide +kernel
theorem yc18_32 : block (columnOK true (flip 18) yv18 ws angular18) 32 1 = true := by decide +kernel
theorem yc18_33 : block (columnOK true (flip 18) yv18 ws angular18) 33 1 = true := by decide +kernel
theorem yc18_34 : block (columnOK true (flip 18) yv18 ws angular18) 34 1 = true := by decide +kernel
theorem yc18_35 : block (columnOK true (flip 18) yv18 ws angular18) 35 1 = true := by decide +kernel
theorem yc18_36 : block (columnOK true (flip 18) yv18 ws angular18) 36 1 = true := by decide +kernel
theorem yc18_37 : block (columnOK true (flip 18) yv18 ws angular18) 37 1 = true := by decide +kernel
theorem yc18_38 : block (columnOK true (flip 18) yv18 ws angular18) 38 1 = true := by decide +kernel
theorem yc18_39 : block (columnOK true (flip 18) yv18 ws angular18) 39 1 = true := by decide +kernel
theorem yc18_40 : block (columnOK true (flip 18) yv18 ws angular18) 40 1 = true := by decide +kernel
theorem yc18_41 : block (columnOK true (flip 18) yv18 ws angular18) 41 1 = true := by decide +kernel
theorem yc18_42 : block (columnOK true (flip 18) yv18 ws angular18) 42 1 = true := by decide +kernel
theorem yc18_43 : block (columnOK true (flip 18) yv18 ws angular18) 43 1 = true := by decide +kernel
theorem yc18_44 : block (columnOK true (flip 18) yv18 ws angular18) 44 1 = true := by decide +kernel
theorem yc18_45 : block (columnOK true (flip 18) yv18 ws angular18) 45 1 = true := by decide +kernel
theorem yc18_46 : block (columnOK true (flip 18) yv18 ws angular18) 46 1 = true := by decide +kernel
theorem yc18_47 : block (columnOK true (flip 18) yv18 ws angular18) 47 1 = true := by decide +kernel
theorem yc18_48 : block (columnOK true (flip 18) yv18 ws angular18) 48 1 = true := by decide +kernel
theorem yc18_49 : block (columnOK true (flip 18) yv18 ws angular18) 49 1 = true := by decide +kernel
theorem yc18_50 : block (columnOK true (flip 18) yv18 ws angular18) 50 1 = true := by decide +kernel
theorem yc18_51 : block (columnOK true (flip 18) yv18 ws angular18) 51 1 = true := by decide +kernel
theorem yc18_52 : block (columnOK true (flip 18) yv18 ws angular18) 52 1 = true := by decide +kernel
theorem yc18_53 : block (columnOK true (flip 18) yv18 ws angular18) 53 1 = true := by decide +kernel
theorem yc18_54 : block (columnOK true (flip 18) yv18 ws angular18) 54 1 = true := by decide +kernel
theorem yc18_55 : block (columnOK true (flip 18) yv18 ws angular18) 55 1 = true := by decide +kernel
theorem yc18_56 : block (columnOK true (flip 18) yv18 ws angular18) 56 1 = true := by decide +kernel
theorem yc18_57 : block (columnOK true (flip 18) yv18 ws angular18) 57 1 = true := by decide +kernel
theorem yc18_58 : block (columnOK true (flip 18) yv18 ws angular18) 58 1 = true := by decide +kernel
theorem yc18_59 : block (columnOK true (flip 18) yv18 ws angular18) 59 1 = true := by decide +kernel
theorem yc18_60 : block (columnOK true (flip 18) yv18 ws angular18) 60 1 = true := by decide +kernel
theorem yc18 : every (columnOK true (flip 18) yv18 ws angular18) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc18_0 yc18_1 rfl rfl) yc18_2 rfl rfl) yc18_3 rfl rfl) yc18_4 rfl rfl) yc18_5 rfl rfl) yc18_6 rfl rfl) yc18_7 rfl rfl) yc18_8 rfl rfl) yc18_9 rfl rfl) yc18_10 rfl rfl) yc18_11 rfl rfl) yc18_12 rfl rfl) yc18_13 rfl rfl) yc18_14 rfl rfl) yc18_15 rfl rfl) yc18_16 rfl rfl) yc18_17 rfl rfl) yc18_18 rfl rfl) yc18_19 rfl rfl) yc18_20 rfl rfl) yc18_21 rfl rfl) yc18_22 rfl rfl) yc18_23 rfl rfl) yc18_24 rfl rfl) yc18_25 rfl rfl) yc18_26 rfl rfl) yc18_27 rfl rfl) yc18_28 rfl rfl) yc18_29 rfl rfl) yc18_30 rfl rfl) yc18_31 rfl rfl) yc18_32 rfl rfl) yc18_33 rfl rfl) yc18_34 rfl rfl) yc18_35 rfl rfl) yc18_36 rfl rfl) yc18_37 rfl rfl) yc18_38 rfl rfl) yc18_39 rfl rfl) yc18_40 rfl rfl) yc18_41 rfl rfl) yc18_42 rfl rfl) yc18_43 rfl rfl) yc18_44 rfl rfl) yc18_45 rfl rfl) yc18_46 rfl rfl) yc18_47 rfl rfl) yc18_48 rfl rfl) yc18_49 rfl rfl) yc18_50 rfl rfl) yc18_51 rfl rfl) yc18_52 rfl rfl) yc18_53 rfl rfl) yc18_54 rfl rfl) yc18_55 rfl rfl) yc18_56 rfl rfl) yc18_57 rfl rfl) yc18_58 rfl rfl) yc18_59 rfl rfl) yc18_60 rfl rfl)
theorem yl18 : link 1026 true (flip 18) (read b18) yv18 ws angular18 = true :=
  linkFull yt18 yc18 (by decide +kernel)
theorem mid18 : intermediateOK angular18 = true := by decide +kernel
theorem yc115_0 : block (columnOK true (flip 115) yv18 ws angular115) 0 1 = true := by decide +kernel
theorem yc115_1 : block (columnOK true (flip 115) yv18 ws angular115) 1 1 = true := by decide +kernel
theorem yc115_2 : block (columnOK true (flip 115) yv18 ws angular115) 2 1 = true := by decide +kernel
theorem yc115_3 : block (columnOK true (flip 115) yv18 ws angular115) 3 1 = true := by decide +kernel
theorem yc115_4 : block (columnOK true (flip 115) yv18 ws angular115) 4 1 = true := by decide +kernel
theorem yc115_5 : block (columnOK true (flip 115) yv18 ws angular115) 5 1 = true := by decide +kernel
theorem yc115_6 : block (columnOK true (flip 115) yv18 ws angular115) 6 1 = true := by decide +kernel
theorem yc115_7 : block (columnOK true (flip 115) yv18 ws angular115) 7 1 = true := by decide +kernel
theorem yc115_8 : block (columnOK true (flip 115) yv18 ws angular115) 8 1 = true := by decide +kernel
theorem yc115_9 : block (columnOK true (flip 115) yv18 ws angular115) 9 1 = true := by decide +kernel
theorem yc115_10 : block (columnOK true (flip 115) yv18 ws angular115) 10 1 = true := by decide +kernel
theorem yc115_11 : block (columnOK true (flip 115) yv18 ws angular115) 11 1 = true := by decide +kernel
theorem yc115_12 : block (columnOK true (flip 115) yv18 ws angular115) 12 1 = true := by decide +kernel
theorem yc115_13 : block (columnOK true (flip 115) yv18 ws angular115) 13 1 = true := by decide +kernel
theorem yc115_14 : block (columnOK true (flip 115) yv18 ws angular115) 14 1 = true := by decide +kernel
theorem yc115_15 : block (columnOK true (flip 115) yv18 ws angular115) 15 1 = true := by decide +kernel
theorem yc115_16 : block (columnOK true (flip 115) yv18 ws angular115) 16 1 = true := by decide +kernel
theorem yc115_17 : block (columnOK true (flip 115) yv18 ws angular115) 17 1 = true := by decide +kernel
theorem yc115_18 : block (columnOK true (flip 115) yv18 ws angular115) 18 1 = true := by decide +kernel
theorem yc115_19 : block (columnOK true (flip 115) yv18 ws angular115) 19 1 = true := by decide +kernel
theorem yc115_20 : block (columnOK true (flip 115) yv18 ws angular115) 20 1 = true := by decide +kernel
theorem yc115_21 : block (columnOK true (flip 115) yv18 ws angular115) 21 1 = true := by decide +kernel
theorem yc115_22 : block (columnOK true (flip 115) yv18 ws angular115) 22 1 = true := by decide +kernel
theorem yc115_23 : block (columnOK true (flip 115) yv18 ws angular115) 23 1 = true := by decide +kernel
theorem yc115_24 : block (columnOK true (flip 115) yv18 ws angular115) 24 1 = true := by decide +kernel
theorem yc115_25 : block (columnOK true (flip 115) yv18 ws angular115) 25 1 = true := by decide +kernel
theorem yc115_26 : block (columnOK true (flip 115) yv18 ws angular115) 26 1 = true := by decide +kernel
theorem yc115_27 : block (columnOK true (flip 115) yv18 ws angular115) 27 1 = true := by decide +kernel
theorem yc115_28 : block (columnOK true (flip 115) yv18 ws angular115) 28 1 = true := by decide +kernel
theorem yc115_29 : block (columnOK true (flip 115) yv18 ws angular115) 29 1 = true := by decide +kernel
theorem yc115_30 : block (columnOK true (flip 115) yv18 ws angular115) 30 1 = true := by decide +kernel
theorem yc115_31 : block (columnOK true (flip 115) yv18 ws angular115) 31 1 = true := by decide +kernel
theorem yc115_32 : block (columnOK true (flip 115) yv18 ws angular115) 32 1 = true := by decide +kernel
theorem yc115_33 : block (columnOK true (flip 115) yv18 ws angular115) 33 1 = true := by decide +kernel
theorem yc115_34 : block (columnOK true (flip 115) yv18 ws angular115) 34 1 = true := by decide +kernel
theorem yc115_35 : block (columnOK true (flip 115) yv18 ws angular115) 35 1 = true := by decide +kernel
theorem yc115_36 : block (columnOK true (flip 115) yv18 ws angular115) 36 1 = true := by decide +kernel
theorem yc115_37 : block (columnOK true (flip 115) yv18 ws angular115) 37 1 = true := by decide +kernel
theorem yc115_38 : block (columnOK true (flip 115) yv18 ws angular115) 38 1 = true := by decide +kernel
theorem yc115_39 : block (columnOK true (flip 115) yv18 ws angular115) 39 1 = true := by decide +kernel
theorem yc115_40 : block (columnOK true (flip 115) yv18 ws angular115) 40 1 = true := by decide +kernel
theorem yc115_41 : block (columnOK true (flip 115) yv18 ws angular115) 41 1 = true := by decide +kernel
theorem yc115_42 : block (columnOK true (flip 115) yv18 ws angular115) 42 1 = true := by decide +kernel
theorem yc115_43 : block (columnOK true (flip 115) yv18 ws angular115) 43 1 = true := by decide +kernel
theorem yc115_44 : block (columnOK true (flip 115) yv18 ws angular115) 44 1 = true := by decide +kernel
theorem yc115_45 : block (columnOK true (flip 115) yv18 ws angular115) 45 1 = true := by decide +kernel
theorem yc115_46 : block (columnOK true (flip 115) yv18 ws angular115) 46 1 = true := by decide +kernel
theorem yc115_47 : block (columnOK true (flip 115) yv18 ws angular115) 47 1 = true := by decide +kernel
theorem yc115_48 : block (columnOK true (flip 115) yv18 ws angular115) 48 1 = true := by decide +kernel
theorem yc115_49 : block (columnOK true (flip 115) yv18 ws angular115) 49 1 = true := by decide +kernel
theorem yc115_50 : block (columnOK true (flip 115) yv18 ws angular115) 50 1 = true := by decide +kernel
theorem yc115_51 : block (columnOK true (flip 115) yv18 ws angular115) 51 1 = true := by decide +kernel
theorem yc115_52 : block (columnOK true (flip 115) yv18 ws angular115) 52 1 = true := by decide +kernel
theorem yc115_53 : block (columnOK true (flip 115) yv18 ws angular115) 53 1 = true := by decide +kernel
theorem yc115_54 : block (columnOK true (flip 115) yv18 ws angular115) 54 1 = true := by decide +kernel
theorem yc115_55 : block (columnOK true (flip 115) yv18 ws angular115) 55 1 = true := by decide +kernel
theorem yc115_56 : block (columnOK true (flip 115) yv18 ws angular115) 56 1 = true := by decide +kernel
theorem yc115_57 : block (columnOK true (flip 115) yv18 ws angular115) 57 1 = true := by decide +kernel
theorem yc115_58 : block (columnOK true (flip 115) yv18 ws angular115) 58 1 = true := by decide +kernel
theorem yc115_59 : block (columnOK true (flip 115) yv18 ws angular115) 59 1 = true := by decide +kernel
theorem yc115_60 : block (columnOK true (flip 115) yv18 ws angular115) 60 1 = true := by decide +kernel
theorem yc115 : every (columnOK true (flip 115) yv18 ws angular115) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc115_0 yc115_1 rfl rfl) yc115_2 rfl rfl) yc115_3 rfl rfl) yc115_4 rfl rfl) yc115_5 rfl rfl) yc115_6 rfl rfl) yc115_7 rfl rfl) yc115_8 rfl rfl) yc115_9 rfl rfl) yc115_10 rfl rfl) yc115_11 rfl rfl) yc115_12 rfl rfl) yc115_13 rfl rfl) yc115_14 rfl rfl) yc115_15 rfl rfl) yc115_16 rfl rfl) yc115_17 rfl rfl) yc115_18 rfl rfl) yc115_19 rfl rfl) yc115_20 rfl rfl) yc115_21 rfl rfl) yc115_22 rfl rfl) yc115_23 rfl rfl) yc115_24 rfl rfl) yc115_25 rfl rfl) yc115_26 rfl rfl) yc115_27 rfl rfl) yc115_28 rfl rfl) yc115_29 rfl rfl) yc115_30 rfl rfl) yc115_31 rfl rfl) yc115_32 rfl rfl) yc115_33 rfl rfl) yc115_34 rfl rfl) yc115_35 rfl rfl) yc115_36 rfl rfl) yc115_37 rfl rfl) yc115_38 rfl rfl) yc115_39 rfl rfl) yc115_40 rfl rfl) yc115_41 rfl rfl) yc115_42 rfl rfl) yc115_43 rfl rfl) yc115_44 rfl rfl) yc115_45 rfl rfl) yc115_46 rfl rfl) yc115_47 rfl rfl) yc115_48 rfl rfl) yc115_49 rfl rfl) yc115_50 rfl rfl) yc115_51 rfl rfl) yc115_52 rfl rfl) yc115_53 rfl rfl) yc115_54 rfl rfl) yc115_55 rfl rfl) yc115_56 rfl rfl) yc115_57 rfl rfl) yc115_58 rfl rfl) yc115_59 rfl rfl) yc115_60 rfl rfl)
theorem yl115 : link 1026 true (flip 115) (read b18) yv18 ws angular115 = true :=
  linkFull yt18 yc115 (by decide +kernel)
theorem mid115 : intermediateOK angular115 = true := by decide +kernel
