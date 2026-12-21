import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a28 : Data := yReal 28
def b28 : Data := yImag 28
theorem yr28_0 : block (angChecks 28 a28 b28) 0 34 = true := angBlock_to_block 28 a28 b28 0 34 (by decide +kernel)
theorem yr28_1 : block (angChecks 28 a28 b28) 34 34 = true := angBlock_to_block 28 a28 b28 34 34 (by decide +kernel)
theorem yr28_2 : block (angChecks 28 a28 b28) 68 34 = true := angBlock_to_block 28 a28 b28 68 34 (by decide +kernel)
theorem yr28_3 : block (angChecks 28 a28 b28) 102 34 = true := angBlock_to_block 28 a28 b28 102 34 (by decide +kernel)
theorem yr28_4 : block (angChecks 28 a28 b28) 136 34 = true := angBlock_to_block 28 a28 b28 136 34 (by decide +kernel)
theorem yr28_5 : block (angChecks 28 a28 b28) 170 34 = true := angBlock_to_block 28 a28 b28 170 34 (by decide +kernel)
theorem yr28_6 : block (angChecks 28 a28 b28) 204 34 = true := angBlock_to_block 28 a28 b28 204 34 (by decide +kernel)
theorem yr28_7 : block (angChecks 28 a28 b28) 238 34 = true := angBlock_to_block 28 a28 b28 238 34 (by decide +kernel)
theorem yr28_8 : block (angChecks 28 a28 b28) 272 34 = true := angBlock_to_block 28 a28 b28 272 34 (by decide +kernel)
theorem yr28_9 : block (angChecks 28 a28 b28) 306 34 = true := angBlock_to_block 28 a28 b28 306 34 (by decide +kernel)
theorem yr28_10 : block (angChecks 28 a28 b28) 340 34 = true := angBlock_to_block 28 a28 b28 340 34 (by decide +kernel)
theorem yr28_11 : block (angChecks 28 a28 b28) 374 34 = true := angBlock_to_block 28 a28 b28 374 34 (by decide +kernel)
theorem yr28_12 : block (angChecks 28 a28 b28) 408 34 = true := angBlock_to_block 28 a28 b28 408 34 (by decide +kernel)
theorem yr28_13 : block (angChecks 28 a28 b28) 442 34 = true := angBlock_to_block 28 a28 b28 442 34 (by decide +kernel)
theorem yr28_14 : block (angChecks 28 a28 b28) 476 34 = true := angBlock_to_block 28 a28 b28 476 34 (by decide +kernel)
theorem yr28_15 : block (angChecks 28 a28 b28) 510 34 = true := angBlock_to_block 28 a28 b28 510 34 (by decide +kernel)
theorem yr28_16 : block (angChecks 28 a28 b28) 544 34 = true := angBlock_to_block 28 a28 b28 544 34 (by decide +kernel)
theorem yr28_17 : block (angChecks 28 a28 b28) 578 34 = true := angBlock_to_block 28 a28 b28 578 34 (by decide +kernel)
theorem yr28_18 : block (angChecks 28 a28 b28) 612 34 = true := angBlock_to_block 28 a28 b28 612 34 (by decide +kernel)
theorem yr28_19 : block (angChecks 28 a28 b28) 646 34 = true := angBlock_to_block 28 a28 b28 646 34 (by decide +kernel)
theorem yr28_20 : block (angChecks 28 a28 b28) 680 34 = true := angBlock_to_block 28 a28 b28 680 34 (by decide +kernel)
theorem yr28_21 : block (angChecks 28 a28 b28) 714 34 = true := angBlock_to_block 28 a28 b28 714 34 (by decide +kernel)
theorem yr28_22 : block (angChecks 28 a28 b28) 748 34 = true := angBlock_to_block 28 a28 b28 748 34 (by decide +kernel)
theorem yr28_23 : block (angChecks 28 a28 b28) 782 34 = true := angBlock_to_block 28 a28 b28 782 34 (by decide +kernel)
theorem yr28_24 : block (angChecks 28 a28 b28) 816 34 = true := angBlock_to_block 28 a28 b28 816 34 (by decide +kernel)
theorem yr28_25 : block (angChecks 28 a28 b28) 850 34 = true := angBlock_to_block 28 a28 b28 850 34 (by decide +kernel)
theorem yr28_26 : block (angChecks 28 a28 b28) 884 34 = true := angBlock_to_block 28 a28 b28 884 34 (by decide +kernel)
theorem yr28_27 : block (angChecks 28 a28 b28) 918 34 = true := angBlock_to_block 28 a28 b28 918 34 (by decide +kernel)
theorem yr28_28 : block (angChecks 28 a28 b28) 952 34 = true := angBlock_to_block 28 a28 b28 952 34 (by decide +kernel)
theorem yr28_29 : block (angChecks 28 a28 b28) 986 34 = true := angBlock_to_block 28 a28 b28 986 34 (by decide +kernel)
theorem yr28_30 : block (angChecks 28 a28 b28) 1020 6 = true := angBlock_to_block 28 a28 b28 1020 6 (by decide +kernel)
theorem yr28 : angularOK (ycell 28) (read a28) (read b28) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr28_0 yr28_1 rfl rfl) yr28_2 rfl rfl) yr28_3 rfl rfl) yr28_4 rfl rfl) yr28_5 rfl rfl) yr28_6 rfl rfl) yr28_7 rfl rfl) yr28_8 rfl rfl) yr28_9 rfl rfl) yr28_10 rfl rfl) yr28_11 rfl rfl) yr28_12 rfl rfl) yr28_13 rfl rfl) yr28_14 rfl rfl) yr28_15 rfl rfl) yr28_16 rfl rfl) yr28_17 rfl rfl) yr28_18 rfl rfl) yr28_19 rfl rfl) yr28_20 rfl rfl) yr28_21 rfl rfl) yr28_22 rfl rfl) yr28_23 rfl rfl) yr28_24 rfl rfl) yr28_25 rfl rfl) yr28_26 rfl rfl) yr28_27 rfl rfl) yr28_28 rfl rfl) yr28_29 rfl rfl) yr28_30 rfl rfl) (by decide +kernel)

def yv28 : PackedRows := yPacked 28
theorem yt28_0 : block (taylorOK (read b28) yv28) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 0 65 (by decide +kernel)
theorem yt28_1 : block (taylorOK (read b28) yv28) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 65 65 (by decide +kernel)
theorem yt28_2 : block (taylorOK (read b28) yv28) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 130 65 (by decide +kernel)
theorem yt28_3 : block (taylorOK (read b28) yv28) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 195 65 (by decide +kernel)
theorem yt28_4 : block (taylorOK (read b28) yv28) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 260 65 (by decide +kernel)
theorem yt28_5 : block (taylorOK (read b28) yv28) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 325 65 (by decide +kernel)
theorem yt28_6 : block (taylorOK (read b28) yv28) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 390 65 (by decide +kernel)
theorem yt28_7 : block (taylorOK (read b28) yv28) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 455 65 (by decide +kernel)
theorem yt28_8 : block (taylorOK (read b28) yv28) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 520 65 (by decide +kernel)
theorem yt28_9 : block (taylorOK (read b28) yv28) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 585 65 (by decide +kernel)
theorem yt28_10 : block (taylorOK (read b28) yv28) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 650 65 (by decide +kernel)
theorem yt28_11 : block (taylorOK (read b28) yv28) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 715 65 (by decide +kernel)
theorem yt28_12 : block (taylorOK (read b28) yv28) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 780 65 (by decide +kernel)
theorem yt28_13 : block (taylorOK (read b28) yv28) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 845 65 (by decide +kernel)
theorem yt28_14 : block (taylorOK (read b28) yv28) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 910 65 (by decide +kernel)
theorem yt28_15 : block (taylorOK (read b28) yv28) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b28 yv28 975 51 (by decide +kernel)
theorem yt28 : every (taylorOK (read b28) yv28) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt28_0 yt28_1 rfl rfl) yt28_2 rfl rfl) yt28_3 rfl rfl) yt28_4 rfl rfl) yt28_5 rfl rfl) yt28_6 rfl rfl) yt28_7 rfl rfl) yt28_8 rfl rfl) yt28_9 rfl rfl) yt28_10 rfl rfl) yt28_11 rfl rfl) yt28_12 rfl rfl) yt28_13 rfl rfl) yt28_14 rfl rfl) yt28_15 rfl rfl)
theorem yc28_0 : block (columnOK true (flip 28) yv28 ws angular28) 0 1 = true := by decide +kernel
theorem yc28_1 : block (columnOK true (flip 28) yv28 ws angular28) 1 1 = true := by decide +kernel
theorem yc28_2 : block (columnOK true (flip 28) yv28 ws angular28) 2 1 = true := by decide +kernel
theorem yc28_3 : block (columnOK true (flip 28) yv28 ws angular28) 3 1 = true := by decide +kernel
theorem yc28_4 : block (columnOK true (flip 28) yv28 ws angular28) 4 1 = true := by decide +kernel
theorem yc28_5 : block (columnOK true (flip 28) yv28 ws angular28) 5 1 = true := by decide +kernel
theorem yc28_6 : block (columnOK true (flip 28) yv28 ws angular28) 6 1 = true := by decide +kernel
theorem yc28_7 : block (columnOK true (flip 28) yv28 ws angular28) 7 1 = true := by decide +kernel
theorem yc28_8 : block (columnOK true (flip 28) yv28 ws angular28) 8 1 = true := by decide +kernel
theorem yc28_9 : block (columnOK true (flip 28) yv28 ws angular28) 9 1 = true := by decide +kernel
theorem yc28_10 : block (columnOK true (flip 28) yv28 ws angular28) 10 1 = true := by decide +kernel
theorem yc28_11 : block (columnOK true (flip 28) yv28 ws angular28) 11 1 = true := by decide +kernel
theorem yc28_12 : block (columnOK true (flip 28) yv28 ws angular28) 12 1 = true := by decide +kernel
theorem yc28_13 : block (columnOK true (flip 28) yv28 ws angular28) 13 1 = true := by decide +kernel
theorem yc28_14 : block (columnOK true (flip 28) yv28 ws angular28) 14 1 = true := by decide +kernel
theorem yc28_15 : block (columnOK true (flip 28) yv28 ws angular28) 15 1 = true := by decide +kernel
theorem yc28_16 : block (columnOK true (flip 28) yv28 ws angular28) 16 1 = true := by decide +kernel
theorem yc28_17 : block (columnOK true (flip 28) yv28 ws angular28) 17 1 = true := by decide +kernel
theorem yc28_18 : block (columnOK true (flip 28) yv28 ws angular28) 18 1 = true := by decide +kernel
theorem yc28_19 : block (columnOK true (flip 28) yv28 ws angular28) 19 1 = true := by decide +kernel
theorem yc28_20 : block (columnOK true (flip 28) yv28 ws angular28) 20 1 = true := by decide +kernel
theorem yc28_21 : block (columnOK true (flip 28) yv28 ws angular28) 21 1 = true := by decide +kernel
theorem yc28_22 : block (columnOK true (flip 28) yv28 ws angular28) 22 1 = true := by decide +kernel
theorem yc28_23 : block (columnOK true (flip 28) yv28 ws angular28) 23 1 = true := by decide +kernel
theorem yc28_24 : block (columnOK true (flip 28) yv28 ws angular28) 24 1 = true := by decide +kernel
theorem yc28_25 : block (columnOK true (flip 28) yv28 ws angular28) 25 1 = true := by decide +kernel
theorem yc28_26 : block (columnOK true (flip 28) yv28 ws angular28) 26 1 = true := by decide +kernel
theorem yc28_27 : block (columnOK true (flip 28) yv28 ws angular28) 27 1 = true := by decide +kernel
theorem yc28_28 : block (columnOK true (flip 28) yv28 ws angular28) 28 1 = true := by decide +kernel
theorem yc28_29 : block (columnOK true (flip 28) yv28 ws angular28) 29 1 = true := by decide +kernel
theorem yc28_30 : block (columnOK true (flip 28) yv28 ws angular28) 30 1 = true := by decide +kernel
theorem yc28_31 : block (columnOK true (flip 28) yv28 ws angular28) 31 1 = true := by decide +kernel
theorem yc28_32 : block (columnOK true (flip 28) yv28 ws angular28) 32 1 = true := by decide +kernel
theorem yc28_33 : block (columnOK true (flip 28) yv28 ws angular28) 33 1 = true := by decide +kernel
theorem yc28_34 : block (columnOK true (flip 28) yv28 ws angular28) 34 1 = true := by decide +kernel
theorem yc28_35 : block (columnOK true (flip 28) yv28 ws angular28) 35 1 = true := by decide +kernel
theorem yc28_36 : block (columnOK true (flip 28) yv28 ws angular28) 36 1 = true := by decide +kernel
theorem yc28_37 : block (columnOK true (flip 28) yv28 ws angular28) 37 1 = true := by decide +kernel
theorem yc28_38 : block (columnOK true (flip 28) yv28 ws angular28) 38 1 = true := by decide +kernel
theorem yc28_39 : block (columnOK true (flip 28) yv28 ws angular28) 39 1 = true := by decide +kernel
theorem yc28_40 : block (columnOK true (flip 28) yv28 ws angular28) 40 1 = true := by decide +kernel
theorem yc28_41 : block (columnOK true (flip 28) yv28 ws angular28) 41 1 = true := by decide +kernel
theorem yc28_42 : block (columnOK true (flip 28) yv28 ws angular28) 42 1 = true := by decide +kernel
theorem yc28_43 : block (columnOK true (flip 28) yv28 ws angular28) 43 1 = true := by decide +kernel
theorem yc28_44 : block (columnOK true (flip 28) yv28 ws angular28) 44 1 = true := by decide +kernel
theorem yc28_45 : block (columnOK true (flip 28) yv28 ws angular28) 45 1 = true := by decide +kernel
theorem yc28_46 : block (columnOK true (flip 28) yv28 ws angular28) 46 1 = true := by decide +kernel
theorem yc28_47 : block (columnOK true (flip 28) yv28 ws angular28) 47 1 = true := by decide +kernel
theorem yc28_48 : block (columnOK true (flip 28) yv28 ws angular28) 48 1 = true := by decide +kernel
theorem yc28_49 : block (columnOK true (flip 28) yv28 ws angular28) 49 1 = true := by decide +kernel
theorem yc28_50 : block (columnOK true (flip 28) yv28 ws angular28) 50 1 = true := by decide +kernel
theorem yc28_51 : block (columnOK true (flip 28) yv28 ws angular28) 51 1 = true := by decide +kernel
theorem yc28_52 : block (columnOK true (flip 28) yv28 ws angular28) 52 1 = true := by decide +kernel
theorem yc28_53 : block (columnOK true (flip 28) yv28 ws angular28) 53 1 = true := by decide +kernel
theorem yc28_54 : block (columnOK true (flip 28) yv28 ws angular28) 54 1 = true := by decide +kernel
theorem yc28_55 : block (columnOK true (flip 28) yv28 ws angular28) 55 1 = true := by decide +kernel
theorem yc28_56 : block (columnOK true (flip 28) yv28 ws angular28) 56 1 = true := by decide +kernel
theorem yc28_57 : block (columnOK true (flip 28) yv28 ws angular28) 57 1 = true := by decide +kernel
theorem yc28_58 : block (columnOK true (flip 28) yv28 ws angular28) 58 1 = true := by decide +kernel
theorem yc28_59 : block (columnOK true (flip 28) yv28 ws angular28) 59 1 = true := by decide +kernel
theorem yc28_60 : block (columnOK true (flip 28) yv28 ws angular28) 60 1 = true := by decide +kernel
theorem yc28 : every (columnOK true (flip 28) yv28 ws angular28) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc28_0 yc28_1 rfl rfl) yc28_2 rfl rfl) yc28_3 rfl rfl) yc28_4 rfl rfl) yc28_5 rfl rfl) yc28_6 rfl rfl) yc28_7 rfl rfl) yc28_8 rfl rfl) yc28_9 rfl rfl) yc28_10 rfl rfl) yc28_11 rfl rfl) yc28_12 rfl rfl) yc28_13 rfl rfl) yc28_14 rfl rfl) yc28_15 rfl rfl) yc28_16 rfl rfl) yc28_17 rfl rfl) yc28_18 rfl rfl) yc28_19 rfl rfl) yc28_20 rfl rfl) yc28_21 rfl rfl) yc28_22 rfl rfl) yc28_23 rfl rfl) yc28_24 rfl rfl) yc28_25 rfl rfl) yc28_26 rfl rfl) yc28_27 rfl rfl) yc28_28 rfl rfl) yc28_29 rfl rfl) yc28_30 rfl rfl) yc28_31 rfl rfl) yc28_32 rfl rfl) yc28_33 rfl rfl) yc28_34 rfl rfl) yc28_35 rfl rfl) yc28_36 rfl rfl) yc28_37 rfl rfl) yc28_38 rfl rfl) yc28_39 rfl rfl) yc28_40 rfl rfl) yc28_41 rfl rfl) yc28_42 rfl rfl) yc28_43 rfl rfl) yc28_44 rfl rfl) yc28_45 rfl rfl) yc28_46 rfl rfl) yc28_47 rfl rfl) yc28_48 rfl rfl) yc28_49 rfl rfl) yc28_50 rfl rfl) yc28_51 rfl rfl) yc28_52 rfl rfl) yc28_53 rfl rfl) yc28_54 rfl rfl) yc28_55 rfl rfl) yc28_56 rfl rfl) yc28_57 rfl rfl) yc28_58 rfl rfl) yc28_59 rfl rfl) yc28_60 rfl rfl)
theorem yl28 : link 1026 true (flip 28) (read b28) yv28 ws angular28 = true :=
  linkFull yt28 yc28 (by decide +kernel)
theorem mid28 : intermediateOK angular28 = true := by decide +kernel
theorem yc125_0 : block (columnOK true (flip 125) yv28 ws angular125) 0 1 = true := by decide +kernel
theorem yc125_1 : block (columnOK true (flip 125) yv28 ws angular125) 1 1 = true := by decide +kernel
theorem yc125_2 : block (columnOK true (flip 125) yv28 ws angular125) 2 1 = true := by decide +kernel
theorem yc125_3 : block (columnOK true (flip 125) yv28 ws angular125) 3 1 = true := by decide +kernel
theorem yc125_4 : block (columnOK true (flip 125) yv28 ws angular125) 4 1 = true := by decide +kernel
theorem yc125_5 : block (columnOK true (flip 125) yv28 ws angular125) 5 1 = true := by decide +kernel
theorem yc125_6 : block (columnOK true (flip 125) yv28 ws angular125) 6 1 = true := by decide +kernel
theorem yc125_7 : block (columnOK true (flip 125) yv28 ws angular125) 7 1 = true := by decide +kernel
theorem yc125_8 : block (columnOK true (flip 125) yv28 ws angular125) 8 1 = true := by decide +kernel
theorem yc125_9 : block (columnOK true (flip 125) yv28 ws angular125) 9 1 = true := by decide +kernel
theorem yc125_10 : block (columnOK true (flip 125) yv28 ws angular125) 10 1 = true := by decide +kernel
theorem yc125_11 : block (columnOK true (flip 125) yv28 ws angular125) 11 1 = true := by decide +kernel
theorem yc125_12 : block (columnOK true (flip 125) yv28 ws angular125) 12 1 = true := by decide +kernel
theorem yc125_13 : block (columnOK true (flip 125) yv28 ws angular125) 13 1 = true := by decide +kernel
theorem yc125_14 : block (columnOK true (flip 125) yv28 ws angular125) 14 1 = true := by decide +kernel
theorem yc125_15 : block (columnOK true (flip 125) yv28 ws angular125) 15 1 = true := by decide +kernel
theorem yc125_16 : block (columnOK true (flip 125) yv28 ws angular125) 16 1 = true := by decide +kernel
theorem yc125_17 : block (columnOK true (flip 125) yv28 ws angular125) 17 1 = true := by decide +kernel
theorem yc125_18 : block (columnOK true (flip 125) yv28 ws angular125) 18 1 = true := by decide +kernel
theorem yc125_19 : block (columnOK true (flip 125) yv28 ws angular125) 19 1 = true := by decide +kernel
theorem yc125_20 : block (columnOK true (flip 125) yv28 ws angular125) 20 1 = true := by decide +kernel
theorem yc125_21 : block (columnOK true (flip 125) yv28 ws angular125) 21 1 = true := by decide +kernel
theorem yc125_22 : block (columnOK true (flip 125) yv28 ws angular125) 22 1 = true := by decide +kernel
theorem yc125_23 : block (columnOK true (flip 125) yv28 ws angular125) 23 1 = true := by decide +kernel
theorem yc125_24 : block (columnOK true (flip 125) yv28 ws angular125) 24 1 = true := by decide +kernel
theorem yc125_25 : block (columnOK true (flip 125) yv28 ws angular125) 25 1 = true := by decide +kernel
theorem yc125_26 : block (columnOK true (flip 125) yv28 ws angular125) 26 1 = true := by decide +kernel
theorem yc125_27 : block (columnOK true (flip 125) yv28 ws angular125) 27 1 = true := by decide +kernel
theorem yc125_28 : block (columnOK true (flip 125) yv28 ws angular125) 28 1 = true := by decide +kernel
theorem yc125_29 : block (columnOK true (flip 125) yv28 ws angular125) 29 1 = true := by decide +kernel
theorem yc125_30 : block (columnOK true (flip 125) yv28 ws angular125) 30 1 = true := by decide +kernel
theorem yc125_31 : block (columnOK true (flip 125) yv28 ws angular125) 31 1 = true := by decide +kernel
theorem yc125_32 : block (columnOK true (flip 125) yv28 ws angular125) 32 1 = true := by decide +kernel
theorem yc125_33 : block (columnOK true (flip 125) yv28 ws angular125) 33 1 = true := by decide +kernel
theorem yc125_34 : block (columnOK true (flip 125) yv28 ws angular125) 34 1 = true := by decide +kernel
theorem yc125_35 : block (columnOK true (flip 125) yv28 ws angular125) 35 1 = true := by decide +kernel
theorem yc125_36 : block (columnOK true (flip 125) yv28 ws angular125) 36 1 = true := by decide +kernel
theorem yc125_37 : block (columnOK true (flip 125) yv28 ws angular125) 37 1 = true := by decide +kernel
theorem yc125_38 : block (columnOK true (flip 125) yv28 ws angular125) 38 1 = true := by decide +kernel
theorem yc125_39 : block (columnOK true (flip 125) yv28 ws angular125) 39 1 = true := by decide +kernel
theorem yc125_40 : block (columnOK true (flip 125) yv28 ws angular125) 40 1 = true := by decide +kernel
theorem yc125_41 : block (columnOK true (flip 125) yv28 ws angular125) 41 1 = true := by decide +kernel
theorem yc125_42 : block (columnOK true (flip 125) yv28 ws angular125) 42 1 = true := by decide +kernel
theorem yc125_43 : block (columnOK true (flip 125) yv28 ws angular125) 43 1 = true := by decide +kernel
theorem yc125_44 : block (columnOK true (flip 125) yv28 ws angular125) 44 1 = true := by decide +kernel
theorem yc125_45 : block (columnOK true (flip 125) yv28 ws angular125) 45 1 = true := by decide +kernel
theorem yc125_46 : block (columnOK true (flip 125) yv28 ws angular125) 46 1 = true := by decide +kernel
theorem yc125_47 : block (columnOK true (flip 125) yv28 ws angular125) 47 1 = true := by decide +kernel
theorem yc125_48 : block (columnOK true (flip 125) yv28 ws angular125) 48 1 = true := by decide +kernel
theorem yc125_49 : block (columnOK true (flip 125) yv28 ws angular125) 49 1 = true := by decide +kernel
theorem yc125_50 : block (columnOK true (flip 125) yv28 ws angular125) 50 1 = true := by decide +kernel
theorem yc125_51 : block (columnOK true (flip 125) yv28 ws angular125) 51 1 = true := by decide +kernel
theorem yc125_52 : block (columnOK true (flip 125) yv28 ws angular125) 52 1 = true := by decide +kernel
theorem yc125_53 : block (columnOK true (flip 125) yv28 ws angular125) 53 1 = true := by decide +kernel
theorem yc125_54 : block (columnOK true (flip 125) yv28 ws angular125) 54 1 = true := by decide +kernel
theorem yc125_55 : block (columnOK true (flip 125) yv28 ws angular125) 55 1 = true := by decide +kernel
theorem yc125_56 : block (columnOK true (flip 125) yv28 ws angular125) 56 1 = true := by decide +kernel
theorem yc125_57 : block (columnOK true (flip 125) yv28 ws angular125) 57 1 = true := by decide +kernel
theorem yc125_58 : block (columnOK true (flip 125) yv28 ws angular125) 58 1 = true := by decide +kernel
theorem yc125_59 : block (columnOK true (flip 125) yv28 ws angular125) 59 1 = true := by decide +kernel
theorem yc125_60 : block (columnOK true (flip 125) yv28 ws angular125) 60 1 = true := by decide +kernel
theorem yc125 : every (columnOK true (flip 125) yv28 ws angular125) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc125_0 yc125_1 rfl rfl) yc125_2 rfl rfl) yc125_3 rfl rfl) yc125_4 rfl rfl) yc125_5 rfl rfl) yc125_6 rfl rfl) yc125_7 rfl rfl) yc125_8 rfl rfl) yc125_9 rfl rfl) yc125_10 rfl rfl) yc125_11 rfl rfl) yc125_12 rfl rfl) yc125_13 rfl rfl) yc125_14 rfl rfl) yc125_15 rfl rfl) yc125_16 rfl rfl) yc125_17 rfl rfl) yc125_18 rfl rfl) yc125_19 rfl rfl) yc125_20 rfl rfl) yc125_21 rfl rfl) yc125_22 rfl rfl) yc125_23 rfl rfl) yc125_24 rfl rfl) yc125_25 rfl rfl) yc125_26 rfl rfl) yc125_27 rfl rfl) yc125_28 rfl rfl) yc125_29 rfl rfl) yc125_30 rfl rfl) yc125_31 rfl rfl) yc125_32 rfl rfl) yc125_33 rfl rfl) yc125_34 rfl rfl) yc125_35 rfl rfl) yc125_36 rfl rfl) yc125_37 rfl rfl) yc125_38 rfl rfl) yc125_39 rfl rfl) yc125_40 rfl rfl) yc125_41 rfl rfl) yc125_42 rfl rfl) yc125_43 rfl rfl) yc125_44 rfl rfl) yc125_45 rfl rfl) yc125_46 rfl rfl) yc125_47 rfl rfl) yc125_48 rfl rfl) yc125_49 rfl rfl) yc125_50 rfl rfl) yc125_51 rfl rfl) yc125_52 rfl rfl) yc125_53 rfl rfl) yc125_54 rfl rfl) yc125_55 rfl rfl) yc125_56 rfl rfl) yc125_57 rfl rfl) yc125_58 rfl rfl) yc125_59 rfl rfl) yc125_60 rfl rfl)
theorem yl125 : link 1026 true (flip 125) (read b28) yv28 ws angular125 = true :=
  linkFull yt28 yc125 (by decide +kernel)
theorem mid125 : intermediateOK angular125 = true := by decide +kernel
