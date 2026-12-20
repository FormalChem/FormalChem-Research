import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a70 : Data := yReal 70
def b70 : Data := yImag 70
theorem yr70_0 : block (angChecks 70 a70 b70) 0 34 = true := angBlock_to_block 70 a70 b70 0 34 (by decide +kernel)
theorem yr70_1 : block (angChecks 70 a70 b70) 34 34 = true := angBlock_to_block 70 a70 b70 34 34 (by decide +kernel)
theorem yr70_2 : block (angChecks 70 a70 b70) 68 34 = true := angBlock_to_block 70 a70 b70 68 34 (by decide +kernel)
theorem yr70_3 : block (angChecks 70 a70 b70) 102 34 = true := angBlock_to_block 70 a70 b70 102 34 (by decide +kernel)
theorem yr70_4 : block (angChecks 70 a70 b70) 136 34 = true := angBlock_to_block 70 a70 b70 136 34 (by decide +kernel)
theorem yr70_5 : block (angChecks 70 a70 b70) 170 34 = true := angBlock_to_block 70 a70 b70 170 34 (by decide +kernel)
theorem yr70_6 : block (angChecks 70 a70 b70) 204 34 = true := angBlock_to_block 70 a70 b70 204 34 (by decide +kernel)
theorem yr70_7 : block (angChecks 70 a70 b70) 238 34 = true := angBlock_to_block 70 a70 b70 238 34 (by decide +kernel)
theorem yr70_8 : block (angChecks 70 a70 b70) 272 34 = true := angBlock_to_block 70 a70 b70 272 34 (by decide +kernel)
theorem yr70_9 : block (angChecks 70 a70 b70) 306 34 = true := angBlock_to_block 70 a70 b70 306 34 (by decide +kernel)
theorem yr70_10 : block (angChecks 70 a70 b70) 340 34 = true := angBlock_to_block 70 a70 b70 340 34 (by decide +kernel)
theorem yr70_11 : block (angChecks 70 a70 b70) 374 34 = true := angBlock_to_block 70 a70 b70 374 34 (by decide +kernel)
theorem yr70_12 : block (angChecks 70 a70 b70) 408 34 = true := angBlock_to_block 70 a70 b70 408 34 (by decide +kernel)
theorem yr70_13 : block (angChecks 70 a70 b70) 442 34 = true := angBlock_to_block 70 a70 b70 442 34 (by decide +kernel)
theorem yr70_14 : block (angChecks 70 a70 b70) 476 34 = true := angBlock_to_block 70 a70 b70 476 34 (by decide +kernel)
theorem yr70_15 : block (angChecks 70 a70 b70) 510 34 = true := angBlock_to_block 70 a70 b70 510 34 (by decide +kernel)
theorem yr70_16 : block (angChecks 70 a70 b70) 544 34 = true := angBlock_to_block 70 a70 b70 544 34 (by decide +kernel)
theorem yr70_17 : block (angChecks 70 a70 b70) 578 34 = true := angBlock_to_block 70 a70 b70 578 34 (by decide +kernel)
theorem yr70_18 : block (angChecks 70 a70 b70) 612 34 = true := angBlock_to_block 70 a70 b70 612 34 (by decide +kernel)
theorem yr70_19 : block (angChecks 70 a70 b70) 646 34 = true := angBlock_to_block 70 a70 b70 646 34 (by decide +kernel)
theorem yr70_20 : block (angChecks 70 a70 b70) 680 34 = true := angBlock_to_block 70 a70 b70 680 34 (by decide +kernel)
theorem yr70_21 : block (angChecks 70 a70 b70) 714 34 = true := angBlock_to_block 70 a70 b70 714 34 (by decide +kernel)
theorem yr70_22 : block (angChecks 70 a70 b70) 748 34 = true := angBlock_to_block 70 a70 b70 748 34 (by decide +kernel)
theorem yr70_23 : block (angChecks 70 a70 b70) 782 34 = true := angBlock_to_block 70 a70 b70 782 34 (by decide +kernel)
theorem yr70_24 : block (angChecks 70 a70 b70) 816 34 = true := angBlock_to_block 70 a70 b70 816 34 (by decide +kernel)
theorem yr70_25 : block (angChecks 70 a70 b70) 850 34 = true := angBlock_to_block 70 a70 b70 850 34 (by decide +kernel)
theorem yr70_26 : block (angChecks 70 a70 b70) 884 34 = true := angBlock_to_block 70 a70 b70 884 34 (by decide +kernel)
theorem yr70_27 : block (angChecks 70 a70 b70) 918 34 = true := angBlock_to_block 70 a70 b70 918 34 (by decide +kernel)
theorem yr70_28 : block (angChecks 70 a70 b70) 952 34 = true := angBlock_to_block 70 a70 b70 952 34 (by decide +kernel)
theorem yr70_29 : block (angChecks 70 a70 b70) 986 34 = true := angBlock_to_block 70 a70 b70 986 34 (by decide +kernel)
theorem yr70_30 : block (angChecks 70 a70 b70) 1020 6 = true := angBlock_to_block 70 a70 b70 1020 6 (by decide +kernel)
theorem yr70 : angularOK (ycell 70) (read a70) (read b70) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr70_0 yr70_1 rfl rfl) yr70_2 rfl rfl) yr70_3 rfl rfl) yr70_4 rfl rfl) yr70_5 rfl rfl) yr70_6 rfl rfl) yr70_7 rfl rfl) yr70_8 rfl rfl) yr70_9 rfl rfl) yr70_10 rfl rfl) yr70_11 rfl rfl) yr70_12 rfl rfl) yr70_13 rfl rfl) yr70_14 rfl rfl) yr70_15 rfl rfl) yr70_16 rfl rfl) yr70_17 rfl rfl) yr70_18 rfl rfl) yr70_19 rfl rfl) yr70_20 rfl rfl) yr70_21 rfl rfl) yr70_22 rfl rfl) yr70_23 rfl rfl) yr70_24 rfl rfl) yr70_25 rfl rfl) yr70_26 rfl rfl) yr70_27 rfl rfl) yr70_28 rfl rfl) yr70_29 rfl rfl) yr70_30 rfl rfl) (by decide +kernel)

def yv70 : PackedRows := yPacked 70
theorem yt70_0 : block (taylorOK (read b70) yv70) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 0 65 (by decide +kernel)
theorem yt70_1 : block (taylorOK (read b70) yv70) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 65 65 (by decide +kernel)
theorem yt70_2 : block (taylorOK (read b70) yv70) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 130 65 (by decide +kernel)
theorem yt70_3 : block (taylorOK (read b70) yv70) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 195 65 (by decide +kernel)
theorem yt70_4 : block (taylorOK (read b70) yv70) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 260 65 (by decide +kernel)
theorem yt70_5 : block (taylorOK (read b70) yv70) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 325 65 (by decide +kernel)
theorem yt70_6 : block (taylorOK (read b70) yv70) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 390 65 (by decide +kernel)
theorem yt70_7 : block (taylorOK (read b70) yv70) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 455 65 (by decide +kernel)
theorem yt70_8 : block (taylorOK (read b70) yv70) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 520 65 (by decide +kernel)
theorem yt70_9 : block (taylorOK (read b70) yv70) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 585 65 (by decide +kernel)
theorem yt70_10 : block (taylorOK (read b70) yv70) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 650 65 (by decide +kernel)
theorem yt70_11 : block (taylorOK (read b70) yv70) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 715 65 (by decide +kernel)
theorem yt70_12 : block (taylorOK (read b70) yv70) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 780 65 (by decide +kernel)
theorem yt70_13 : block (taylorOK (read b70) yv70) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 845 65 (by decide +kernel)
theorem yt70_14 : block (taylorOK (read b70) yv70) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 910 65 (by decide +kernel)
theorem yt70_15 : block (taylorOK (read b70) yv70) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b70 yv70 975 51 (by decide +kernel)
theorem yt70 : every (taylorOK (read b70) yv70) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt70_0 yt70_1 rfl rfl) yt70_2 rfl rfl) yt70_3 rfl rfl) yt70_4 rfl rfl) yt70_5 rfl rfl) yt70_6 rfl rfl) yt70_7 rfl rfl) yt70_8 rfl rfl) yt70_9 rfl rfl) yt70_10 rfl rfl) yt70_11 rfl rfl) yt70_12 rfl rfl) yt70_13 rfl rfl) yt70_14 rfl rfl) yt70_15 rfl rfl)
theorem yc70_0 : block (columnOK true (flip 70) yv70 ws angular70) 0 1 = true := by decide +kernel
theorem yc70_1 : block (columnOK true (flip 70) yv70 ws angular70) 1 1 = true := by decide +kernel
theorem yc70_2 : block (columnOK true (flip 70) yv70 ws angular70) 2 1 = true := by decide +kernel
theorem yc70_3 : block (columnOK true (flip 70) yv70 ws angular70) 3 1 = true := by decide +kernel
theorem yc70_4 : block (columnOK true (flip 70) yv70 ws angular70) 4 1 = true := by decide +kernel
theorem yc70_5 : block (columnOK true (flip 70) yv70 ws angular70) 5 1 = true := by decide +kernel
theorem yc70_6 : block (columnOK true (flip 70) yv70 ws angular70) 6 1 = true := by decide +kernel
theorem yc70_7 : block (columnOK true (flip 70) yv70 ws angular70) 7 1 = true := by decide +kernel
theorem yc70_8 : block (columnOK true (flip 70) yv70 ws angular70) 8 1 = true := by decide +kernel
theorem yc70_9 : block (columnOK true (flip 70) yv70 ws angular70) 9 1 = true := by decide +kernel
theorem yc70_10 : block (columnOK true (flip 70) yv70 ws angular70) 10 1 = true := by decide +kernel
theorem yc70_11 : block (columnOK true (flip 70) yv70 ws angular70) 11 1 = true := by decide +kernel
theorem yc70_12 : block (columnOK true (flip 70) yv70 ws angular70) 12 1 = true := by decide +kernel
theorem yc70_13 : block (columnOK true (flip 70) yv70 ws angular70) 13 1 = true := by decide +kernel
theorem yc70_14 : block (columnOK true (flip 70) yv70 ws angular70) 14 1 = true := by decide +kernel
theorem yc70_15 : block (columnOK true (flip 70) yv70 ws angular70) 15 1 = true := by decide +kernel
theorem yc70_16 : block (columnOK true (flip 70) yv70 ws angular70) 16 1 = true := by decide +kernel
theorem yc70_17 : block (columnOK true (flip 70) yv70 ws angular70) 17 1 = true := by decide +kernel
theorem yc70_18 : block (columnOK true (flip 70) yv70 ws angular70) 18 1 = true := by decide +kernel
theorem yc70_19 : block (columnOK true (flip 70) yv70 ws angular70) 19 1 = true := by decide +kernel
theorem yc70_20 : block (columnOK true (flip 70) yv70 ws angular70) 20 1 = true := by decide +kernel
theorem yc70_21 : block (columnOK true (flip 70) yv70 ws angular70) 21 1 = true := by decide +kernel
theorem yc70_22 : block (columnOK true (flip 70) yv70 ws angular70) 22 1 = true := by decide +kernel
theorem yc70_23 : block (columnOK true (flip 70) yv70 ws angular70) 23 1 = true := by decide +kernel
theorem yc70_24 : block (columnOK true (flip 70) yv70 ws angular70) 24 1 = true := by decide +kernel
theorem yc70_25 : block (columnOK true (flip 70) yv70 ws angular70) 25 1 = true := by decide +kernel
theorem yc70_26 : block (columnOK true (flip 70) yv70 ws angular70) 26 1 = true := by decide +kernel
theorem yc70_27 : block (columnOK true (flip 70) yv70 ws angular70) 27 1 = true := by decide +kernel
theorem yc70_28 : block (columnOK true (flip 70) yv70 ws angular70) 28 1 = true := by decide +kernel
theorem yc70_29 : block (columnOK true (flip 70) yv70 ws angular70) 29 1 = true := by decide +kernel
theorem yc70_30 : block (columnOK true (flip 70) yv70 ws angular70) 30 1 = true := by decide +kernel
theorem yc70_31 : block (columnOK true (flip 70) yv70 ws angular70) 31 1 = true := by decide +kernel
theorem yc70_32 : block (columnOK true (flip 70) yv70 ws angular70) 32 1 = true := by decide +kernel
theorem yc70_33 : block (columnOK true (flip 70) yv70 ws angular70) 33 1 = true := by decide +kernel
theorem yc70_34 : block (columnOK true (flip 70) yv70 ws angular70) 34 1 = true := by decide +kernel
theorem yc70_35 : block (columnOK true (flip 70) yv70 ws angular70) 35 1 = true := by decide +kernel
theorem yc70_36 : block (columnOK true (flip 70) yv70 ws angular70) 36 1 = true := by decide +kernel
theorem yc70_37 : block (columnOK true (flip 70) yv70 ws angular70) 37 1 = true := by decide +kernel
theorem yc70_38 : block (columnOK true (flip 70) yv70 ws angular70) 38 1 = true := by decide +kernel
theorem yc70_39 : block (columnOK true (flip 70) yv70 ws angular70) 39 1 = true := by decide +kernel
theorem yc70_40 : block (columnOK true (flip 70) yv70 ws angular70) 40 1 = true := by decide +kernel
theorem yc70_41 : block (columnOK true (flip 70) yv70 ws angular70) 41 1 = true := by decide +kernel
theorem yc70_42 : block (columnOK true (flip 70) yv70 ws angular70) 42 1 = true := by decide +kernel
theorem yc70_43 : block (columnOK true (flip 70) yv70 ws angular70) 43 1 = true := by decide +kernel
theorem yc70_44 : block (columnOK true (flip 70) yv70 ws angular70) 44 1 = true := by decide +kernel
theorem yc70_45 : block (columnOK true (flip 70) yv70 ws angular70) 45 1 = true := by decide +kernel
theorem yc70_46 : block (columnOK true (flip 70) yv70 ws angular70) 46 1 = true := by decide +kernel
theorem yc70_47 : block (columnOK true (flip 70) yv70 ws angular70) 47 1 = true := by decide +kernel
theorem yc70_48 : block (columnOK true (flip 70) yv70 ws angular70) 48 1 = true := by decide +kernel
theorem yc70_49 : block (columnOK true (flip 70) yv70 ws angular70) 49 1 = true := by decide +kernel
theorem yc70_50 : block (columnOK true (flip 70) yv70 ws angular70) 50 1 = true := by decide +kernel
theorem yc70_51 : block (columnOK true (flip 70) yv70 ws angular70) 51 1 = true := by decide +kernel
theorem yc70_52 : block (columnOK true (flip 70) yv70 ws angular70) 52 1 = true := by decide +kernel
theorem yc70_53 : block (columnOK true (flip 70) yv70 ws angular70) 53 1 = true := by decide +kernel
theorem yc70_54 : block (columnOK true (flip 70) yv70 ws angular70) 54 1 = true := by decide +kernel
theorem yc70_55 : block (columnOK true (flip 70) yv70 ws angular70) 55 1 = true := by decide +kernel
theorem yc70_56 : block (columnOK true (flip 70) yv70 ws angular70) 56 1 = true := by decide +kernel
theorem yc70_57 : block (columnOK true (flip 70) yv70 ws angular70) 57 1 = true := by decide +kernel
theorem yc70_58 : block (columnOK true (flip 70) yv70 ws angular70) 58 1 = true := by decide +kernel
theorem yc70_59 : block (columnOK true (flip 70) yv70 ws angular70) 59 1 = true := by decide +kernel
theorem yc70_60 : block (columnOK true (flip 70) yv70 ws angular70) 60 1 = true := by decide +kernel
theorem yc70 : every (columnOK true (flip 70) yv70 ws angular70) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc70_0 yc70_1 rfl rfl) yc70_2 rfl rfl) yc70_3 rfl rfl) yc70_4 rfl rfl) yc70_5 rfl rfl) yc70_6 rfl rfl) yc70_7 rfl rfl) yc70_8 rfl rfl) yc70_9 rfl rfl) yc70_10 rfl rfl) yc70_11 rfl rfl) yc70_12 rfl rfl) yc70_13 rfl rfl) yc70_14 rfl rfl) yc70_15 rfl rfl) yc70_16 rfl rfl) yc70_17 rfl rfl) yc70_18 rfl rfl) yc70_19 rfl rfl) yc70_20 rfl rfl) yc70_21 rfl rfl) yc70_22 rfl rfl) yc70_23 rfl rfl) yc70_24 rfl rfl) yc70_25 rfl rfl) yc70_26 rfl rfl) yc70_27 rfl rfl) yc70_28 rfl rfl) yc70_29 rfl rfl) yc70_30 rfl rfl) yc70_31 rfl rfl) yc70_32 rfl rfl) yc70_33 rfl rfl) yc70_34 rfl rfl) yc70_35 rfl rfl) yc70_36 rfl rfl) yc70_37 rfl rfl) yc70_38 rfl rfl) yc70_39 rfl rfl) yc70_40 rfl rfl) yc70_41 rfl rfl) yc70_42 rfl rfl) yc70_43 rfl rfl) yc70_44 rfl rfl) yc70_45 rfl rfl) yc70_46 rfl rfl) yc70_47 rfl rfl) yc70_48 rfl rfl) yc70_49 rfl rfl) yc70_50 rfl rfl) yc70_51 rfl rfl) yc70_52 rfl rfl) yc70_53 rfl rfl) yc70_54 rfl rfl) yc70_55 rfl rfl) yc70_56 rfl rfl) yc70_57 rfl rfl) yc70_58 rfl rfl) yc70_59 rfl rfl) yc70_60 rfl rfl)
theorem yl70 : link 1026 true (flip 70) (read b70) yv70 ws angular70 = true :=
  linkFull yt70 yc70 (by decide +kernel)
theorem mid70 : intermediateOK angular70 = true := by decide +kernel
theorem yc167_0 : block (columnOK true (flip 167) yv70 ws angular167) 0 1 = true := by decide +kernel
theorem yc167_1 : block (columnOK true (flip 167) yv70 ws angular167) 1 1 = true := by decide +kernel
theorem yc167_2 : block (columnOK true (flip 167) yv70 ws angular167) 2 1 = true := by decide +kernel
theorem yc167_3 : block (columnOK true (flip 167) yv70 ws angular167) 3 1 = true := by decide +kernel
theorem yc167_4 : block (columnOK true (flip 167) yv70 ws angular167) 4 1 = true := by decide +kernel
theorem yc167_5 : block (columnOK true (flip 167) yv70 ws angular167) 5 1 = true := by decide +kernel
theorem yc167_6 : block (columnOK true (flip 167) yv70 ws angular167) 6 1 = true := by decide +kernel
theorem yc167_7 : block (columnOK true (flip 167) yv70 ws angular167) 7 1 = true := by decide +kernel
theorem yc167_8 : block (columnOK true (flip 167) yv70 ws angular167) 8 1 = true := by decide +kernel
theorem yc167_9 : block (columnOK true (flip 167) yv70 ws angular167) 9 1 = true := by decide +kernel
theorem yc167_10 : block (columnOK true (flip 167) yv70 ws angular167) 10 1 = true := by decide +kernel
theorem yc167_11 : block (columnOK true (flip 167) yv70 ws angular167) 11 1 = true := by decide +kernel
theorem yc167_12 : block (columnOK true (flip 167) yv70 ws angular167) 12 1 = true := by decide +kernel
theorem yc167_13 : block (columnOK true (flip 167) yv70 ws angular167) 13 1 = true := by decide +kernel
theorem yc167_14 : block (columnOK true (flip 167) yv70 ws angular167) 14 1 = true := by decide +kernel
theorem yc167_15 : block (columnOK true (flip 167) yv70 ws angular167) 15 1 = true := by decide +kernel
theorem yc167_16 : block (columnOK true (flip 167) yv70 ws angular167) 16 1 = true := by decide +kernel
theorem yc167_17 : block (columnOK true (flip 167) yv70 ws angular167) 17 1 = true := by decide +kernel
theorem yc167_18 : block (columnOK true (flip 167) yv70 ws angular167) 18 1 = true := by decide +kernel
theorem yc167_19 : block (columnOK true (flip 167) yv70 ws angular167) 19 1 = true := by decide +kernel
theorem yc167_20 : block (columnOK true (flip 167) yv70 ws angular167) 20 1 = true := by decide +kernel
theorem yc167_21 : block (columnOK true (flip 167) yv70 ws angular167) 21 1 = true := by decide +kernel
theorem yc167_22 : block (columnOK true (flip 167) yv70 ws angular167) 22 1 = true := by decide +kernel
theorem yc167_23 : block (columnOK true (flip 167) yv70 ws angular167) 23 1 = true := by decide +kernel
theorem yc167_24 : block (columnOK true (flip 167) yv70 ws angular167) 24 1 = true := by decide +kernel
theorem yc167_25 : block (columnOK true (flip 167) yv70 ws angular167) 25 1 = true := by decide +kernel
theorem yc167_26 : block (columnOK true (flip 167) yv70 ws angular167) 26 1 = true := by decide +kernel
theorem yc167_27 : block (columnOK true (flip 167) yv70 ws angular167) 27 1 = true := by decide +kernel
theorem yc167_28 : block (columnOK true (flip 167) yv70 ws angular167) 28 1 = true := by decide +kernel
theorem yc167_29 : block (columnOK true (flip 167) yv70 ws angular167) 29 1 = true := by decide +kernel
theorem yc167_30 : block (columnOK true (flip 167) yv70 ws angular167) 30 1 = true := by decide +kernel
theorem yc167_31 : block (columnOK true (flip 167) yv70 ws angular167) 31 1 = true := by decide +kernel
theorem yc167_32 : block (columnOK true (flip 167) yv70 ws angular167) 32 1 = true := by decide +kernel
theorem yc167_33 : block (columnOK true (flip 167) yv70 ws angular167) 33 1 = true := by decide +kernel
theorem yc167_34 : block (columnOK true (flip 167) yv70 ws angular167) 34 1 = true := by decide +kernel
theorem yc167_35 : block (columnOK true (flip 167) yv70 ws angular167) 35 1 = true := by decide +kernel
theorem yc167_36 : block (columnOK true (flip 167) yv70 ws angular167) 36 1 = true := by decide +kernel
theorem yc167_37 : block (columnOK true (flip 167) yv70 ws angular167) 37 1 = true := by decide +kernel
theorem yc167_38 : block (columnOK true (flip 167) yv70 ws angular167) 38 1 = true := by decide +kernel
theorem yc167_39 : block (columnOK true (flip 167) yv70 ws angular167) 39 1 = true := by decide +kernel
theorem yc167_40 : block (columnOK true (flip 167) yv70 ws angular167) 40 1 = true := by decide +kernel
theorem yc167_41 : block (columnOK true (flip 167) yv70 ws angular167) 41 1 = true := by decide +kernel
theorem yc167_42 : block (columnOK true (flip 167) yv70 ws angular167) 42 1 = true := by decide +kernel
theorem yc167_43 : block (columnOK true (flip 167) yv70 ws angular167) 43 1 = true := by decide +kernel
theorem yc167_44 : block (columnOK true (flip 167) yv70 ws angular167) 44 1 = true := by decide +kernel
theorem yc167_45 : block (columnOK true (flip 167) yv70 ws angular167) 45 1 = true := by decide +kernel
theorem yc167_46 : block (columnOK true (flip 167) yv70 ws angular167) 46 1 = true := by decide +kernel
theorem yc167_47 : block (columnOK true (flip 167) yv70 ws angular167) 47 1 = true := by decide +kernel
theorem yc167_48 : block (columnOK true (flip 167) yv70 ws angular167) 48 1 = true := by decide +kernel
theorem yc167_49 : block (columnOK true (flip 167) yv70 ws angular167) 49 1 = true := by decide +kernel
theorem yc167_50 : block (columnOK true (flip 167) yv70 ws angular167) 50 1 = true := by decide +kernel
theorem yc167_51 : block (columnOK true (flip 167) yv70 ws angular167) 51 1 = true := by decide +kernel
theorem yc167_52 : block (columnOK true (flip 167) yv70 ws angular167) 52 1 = true := by decide +kernel
theorem yc167_53 : block (columnOK true (flip 167) yv70 ws angular167) 53 1 = true := by decide +kernel
theorem yc167_54 : block (columnOK true (flip 167) yv70 ws angular167) 54 1 = true := by decide +kernel
theorem yc167_55 : block (columnOK true (flip 167) yv70 ws angular167) 55 1 = true := by decide +kernel
theorem yc167_56 : block (columnOK true (flip 167) yv70 ws angular167) 56 1 = true := by decide +kernel
theorem yc167_57 : block (columnOK true (flip 167) yv70 ws angular167) 57 1 = true := by decide +kernel
theorem yc167_58 : block (columnOK true (flip 167) yv70 ws angular167) 58 1 = true := by decide +kernel
theorem yc167_59 : block (columnOK true (flip 167) yv70 ws angular167) 59 1 = true := by decide +kernel
theorem yc167_60 : block (columnOK true (flip 167) yv70 ws angular167) 60 1 = true := by decide +kernel
theorem yc167 : every (columnOK true (flip 167) yv70 ws angular167) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc167_0 yc167_1 rfl rfl) yc167_2 rfl rfl) yc167_3 rfl rfl) yc167_4 rfl rfl) yc167_5 rfl rfl) yc167_6 rfl rfl) yc167_7 rfl rfl) yc167_8 rfl rfl) yc167_9 rfl rfl) yc167_10 rfl rfl) yc167_11 rfl rfl) yc167_12 rfl rfl) yc167_13 rfl rfl) yc167_14 rfl rfl) yc167_15 rfl rfl) yc167_16 rfl rfl) yc167_17 rfl rfl) yc167_18 rfl rfl) yc167_19 rfl rfl) yc167_20 rfl rfl) yc167_21 rfl rfl) yc167_22 rfl rfl) yc167_23 rfl rfl) yc167_24 rfl rfl) yc167_25 rfl rfl) yc167_26 rfl rfl) yc167_27 rfl rfl) yc167_28 rfl rfl) yc167_29 rfl rfl) yc167_30 rfl rfl) yc167_31 rfl rfl) yc167_32 rfl rfl) yc167_33 rfl rfl) yc167_34 rfl rfl) yc167_35 rfl rfl) yc167_36 rfl rfl) yc167_37 rfl rfl) yc167_38 rfl rfl) yc167_39 rfl rfl) yc167_40 rfl rfl) yc167_41 rfl rfl) yc167_42 rfl rfl) yc167_43 rfl rfl) yc167_44 rfl rfl) yc167_45 rfl rfl) yc167_46 rfl rfl) yc167_47 rfl rfl) yc167_48 rfl rfl) yc167_49 rfl rfl) yc167_50 rfl rfl) yc167_51 rfl rfl) yc167_52 rfl rfl) yc167_53 rfl rfl) yc167_54 rfl rfl) yc167_55 rfl rfl) yc167_56 rfl rfl) yc167_57 rfl rfl) yc167_58 rfl rfl) yc167_59 rfl rfl) yc167_60 rfl rfl)
theorem yl167 : link 1026 true (flip 167) (read b70) yv70 ws angular167 = true :=
  linkFull yt70 yc167 (by decide +kernel)
theorem mid167 : intermediateOK angular167 = true := by decide +kernel
