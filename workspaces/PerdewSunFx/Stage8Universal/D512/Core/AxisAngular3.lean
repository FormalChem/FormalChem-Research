import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a3 : Data := yReal 3
def b3 : Data := yImag 3
theorem yr3_0 : block (angChecks 3 a3 b3) 0 34 = true := angBlock_to_block 3 a3 b3 0 34 (by decide +kernel)
theorem yr3_1 : block (angChecks 3 a3 b3) 34 34 = true := angBlock_to_block 3 a3 b3 34 34 (by decide +kernel)
theorem yr3_2 : block (angChecks 3 a3 b3) 68 34 = true := angBlock_to_block 3 a3 b3 68 34 (by decide +kernel)
theorem yr3_3 : block (angChecks 3 a3 b3) 102 34 = true := angBlock_to_block 3 a3 b3 102 34 (by decide +kernel)
theorem yr3_4 : block (angChecks 3 a3 b3) 136 34 = true := angBlock_to_block 3 a3 b3 136 34 (by decide +kernel)
theorem yr3_5 : block (angChecks 3 a3 b3) 170 34 = true := angBlock_to_block 3 a3 b3 170 34 (by decide +kernel)
theorem yr3_6 : block (angChecks 3 a3 b3) 204 34 = true := angBlock_to_block 3 a3 b3 204 34 (by decide +kernel)
theorem yr3_7 : block (angChecks 3 a3 b3) 238 34 = true := angBlock_to_block 3 a3 b3 238 34 (by decide +kernel)
theorem yr3_8 : block (angChecks 3 a3 b3) 272 34 = true := angBlock_to_block 3 a3 b3 272 34 (by decide +kernel)
theorem yr3_9 : block (angChecks 3 a3 b3) 306 34 = true := angBlock_to_block 3 a3 b3 306 34 (by decide +kernel)
theorem yr3_10 : block (angChecks 3 a3 b3) 340 34 = true := angBlock_to_block 3 a3 b3 340 34 (by decide +kernel)
theorem yr3_11 : block (angChecks 3 a3 b3) 374 34 = true := angBlock_to_block 3 a3 b3 374 34 (by decide +kernel)
theorem yr3_12 : block (angChecks 3 a3 b3) 408 34 = true := angBlock_to_block 3 a3 b3 408 34 (by decide +kernel)
theorem yr3_13 : block (angChecks 3 a3 b3) 442 34 = true := angBlock_to_block 3 a3 b3 442 34 (by decide +kernel)
theorem yr3_14 : block (angChecks 3 a3 b3) 476 34 = true := angBlock_to_block 3 a3 b3 476 34 (by decide +kernel)
theorem yr3_15 : block (angChecks 3 a3 b3) 510 34 = true := angBlock_to_block 3 a3 b3 510 34 (by decide +kernel)
theorem yr3_16 : block (angChecks 3 a3 b3) 544 34 = true := angBlock_to_block 3 a3 b3 544 34 (by decide +kernel)
theorem yr3_17 : block (angChecks 3 a3 b3) 578 34 = true := angBlock_to_block 3 a3 b3 578 34 (by decide +kernel)
theorem yr3_18 : block (angChecks 3 a3 b3) 612 34 = true := angBlock_to_block 3 a3 b3 612 34 (by decide +kernel)
theorem yr3_19 : block (angChecks 3 a3 b3) 646 34 = true := angBlock_to_block 3 a3 b3 646 34 (by decide +kernel)
theorem yr3_20 : block (angChecks 3 a3 b3) 680 34 = true := angBlock_to_block 3 a3 b3 680 34 (by decide +kernel)
theorem yr3_21 : block (angChecks 3 a3 b3) 714 34 = true := angBlock_to_block 3 a3 b3 714 34 (by decide +kernel)
theorem yr3_22 : block (angChecks 3 a3 b3) 748 34 = true := angBlock_to_block 3 a3 b3 748 34 (by decide +kernel)
theorem yr3_23 : block (angChecks 3 a3 b3) 782 34 = true := angBlock_to_block 3 a3 b3 782 34 (by decide +kernel)
theorem yr3_24 : block (angChecks 3 a3 b3) 816 34 = true := angBlock_to_block 3 a3 b3 816 34 (by decide +kernel)
theorem yr3_25 : block (angChecks 3 a3 b3) 850 34 = true := angBlock_to_block 3 a3 b3 850 34 (by decide +kernel)
theorem yr3_26 : block (angChecks 3 a3 b3) 884 34 = true := angBlock_to_block 3 a3 b3 884 34 (by decide +kernel)
theorem yr3_27 : block (angChecks 3 a3 b3) 918 34 = true := angBlock_to_block 3 a3 b3 918 34 (by decide +kernel)
theorem yr3_28 : block (angChecks 3 a3 b3) 952 34 = true := angBlock_to_block 3 a3 b3 952 34 (by decide +kernel)
theorem yr3_29 : block (angChecks 3 a3 b3) 986 34 = true := angBlock_to_block 3 a3 b3 986 34 (by decide +kernel)
theorem yr3_30 : block (angChecks 3 a3 b3) 1020 6 = true := angBlock_to_block 3 a3 b3 1020 6 (by decide +kernel)
theorem yr3 : angularOK (ycell 3) (read a3) (read b3) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr3_0 yr3_1 rfl rfl) yr3_2 rfl rfl) yr3_3 rfl rfl) yr3_4 rfl rfl) yr3_5 rfl rfl) yr3_6 rfl rfl) yr3_7 rfl rfl) yr3_8 rfl rfl) yr3_9 rfl rfl) yr3_10 rfl rfl) yr3_11 rfl rfl) yr3_12 rfl rfl) yr3_13 rfl rfl) yr3_14 rfl rfl) yr3_15 rfl rfl) yr3_16 rfl rfl) yr3_17 rfl rfl) yr3_18 rfl rfl) yr3_19 rfl rfl) yr3_20 rfl rfl) yr3_21 rfl rfl) yr3_22 rfl rfl) yr3_23 rfl rfl) yr3_24 rfl rfl) yr3_25 rfl rfl) yr3_26 rfl rfl) yr3_27 rfl rfl) yr3_28 rfl rfl) yr3_29 rfl rfl) yr3_30 rfl rfl) (by decide +kernel)

def yv3 : PackedRows := yPacked 3
theorem yt3_0 : block (taylorOK (read b3) yv3) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 0 65 (by decide +kernel)
theorem yt3_1 : block (taylorOK (read b3) yv3) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 65 65 (by decide +kernel)
theorem yt3_2 : block (taylorOK (read b3) yv3) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 130 65 (by decide +kernel)
theorem yt3_3 : block (taylorOK (read b3) yv3) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 195 65 (by decide +kernel)
theorem yt3_4 : block (taylorOK (read b3) yv3) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 260 65 (by decide +kernel)
theorem yt3_5 : block (taylorOK (read b3) yv3) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 325 65 (by decide +kernel)
theorem yt3_6 : block (taylorOK (read b3) yv3) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 390 65 (by decide +kernel)
theorem yt3_7 : block (taylorOK (read b3) yv3) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 455 65 (by decide +kernel)
theorem yt3_8 : block (taylorOK (read b3) yv3) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 520 65 (by decide +kernel)
theorem yt3_9 : block (taylorOK (read b3) yv3) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 585 65 (by decide +kernel)
theorem yt3_10 : block (taylorOK (read b3) yv3) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 650 65 (by decide +kernel)
theorem yt3_11 : block (taylorOK (read b3) yv3) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 715 65 (by decide +kernel)
theorem yt3_12 : block (taylorOK (read b3) yv3) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 780 65 (by decide +kernel)
theorem yt3_13 : block (taylorOK (read b3) yv3) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 845 65 (by decide +kernel)
theorem yt3_14 : block (taylorOK (read b3) yv3) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 910 65 (by decide +kernel)
theorem yt3_15 : block (taylorOK (read b3) yv3) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b3 yv3 975 51 (by decide +kernel)
theorem yt3 : every (taylorOK (read b3) yv3) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt3_0 yt3_1 rfl rfl) yt3_2 rfl rfl) yt3_3 rfl rfl) yt3_4 rfl rfl) yt3_5 rfl rfl) yt3_6 rfl rfl) yt3_7 rfl rfl) yt3_8 rfl rfl) yt3_9 rfl rfl) yt3_10 rfl rfl) yt3_11 rfl rfl) yt3_12 rfl rfl) yt3_13 rfl rfl) yt3_14 rfl rfl) yt3_15 rfl rfl)
theorem yc3_0 : block (columnOK true (flip 3) yv3 ws angular3) 0 1 = true := by decide +kernel
theorem yc3_1 : block (columnOK true (flip 3) yv3 ws angular3) 1 1 = true := by decide +kernel
theorem yc3_2 : block (columnOK true (flip 3) yv3 ws angular3) 2 1 = true := by decide +kernel
theorem yc3_3 : block (columnOK true (flip 3) yv3 ws angular3) 3 1 = true := by decide +kernel
theorem yc3_4 : block (columnOK true (flip 3) yv3 ws angular3) 4 1 = true := by decide +kernel
theorem yc3_5 : block (columnOK true (flip 3) yv3 ws angular3) 5 1 = true := by decide +kernel
theorem yc3_6 : block (columnOK true (flip 3) yv3 ws angular3) 6 1 = true := by decide +kernel
theorem yc3_7 : block (columnOK true (flip 3) yv3 ws angular3) 7 1 = true := by decide +kernel
theorem yc3_8 : block (columnOK true (flip 3) yv3 ws angular3) 8 1 = true := by decide +kernel
theorem yc3_9 : block (columnOK true (flip 3) yv3 ws angular3) 9 1 = true := by decide +kernel
theorem yc3_10 : block (columnOK true (flip 3) yv3 ws angular3) 10 1 = true := by decide +kernel
theorem yc3_11 : block (columnOK true (flip 3) yv3 ws angular3) 11 1 = true := by decide +kernel
theorem yc3_12 : block (columnOK true (flip 3) yv3 ws angular3) 12 1 = true := by decide +kernel
theorem yc3_13 : block (columnOK true (flip 3) yv3 ws angular3) 13 1 = true := by decide +kernel
theorem yc3_14 : block (columnOK true (flip 3) yv3 ws angular3) 14 1 = true := by decide +kernel
theorem yc3_15 : block (columnOK true (flip 3) yv3 ws angular3) 15 1 = true := by decide +kernel
theorem yc3_16 : block (columnOK true (flip 3) yv3 ws angular3) 16 1 = true := by decide +kernel
theorem yc3_17 : block (columnOK true (flip 3) yv3 ws angular3) 17 1 = true := by decide +kernel
theorem yc3_18 : block (columnOK true (flip 3) yv3 ws angular3) 18 1 = true := by decide +kernel
theorem yc3_19 : block (columnOK true (flip 3) yv3 ws angular3) 19 1 = true := by decide +kernel
theorem yc3_20 : block (columnOK true (flip 3) yv3 ws angular3) 20 1 = true := by decide +kernel
theorem yc3_21 : block (columnOK true (flip 3) yv3 ws angular3) 21 1 = true := by decide +kernel
theorem yc3_22 : block (columnOK true (flip 3) yv3 ws angular3) 22 1 = true := by decide +kernel
theorem yc3_23 : block (columnOK true (flip 3) yv3 ws angular3) 23 1 = true := by decide +kernel
theorem yc3_24 : block (columnOK true (flip 3) yv3 ws angular3) 24 1 = true := by decide +kernel
theorem yc3_25 : block (columnOK true (flip 3) yv3 ws angular3) 25 1 = true := by decide +kernel
theorem yc3_26 : block (columnOK true (flip 3) yv3 ws angular3) 26 1 = true := by decide +kernel
theorem yc3_27 : block (columnOK true (flip 3) yv3 ws angular3) 27 1 = true := by decide +kernel
theorem yc3_28 : block (columnOK true (flip 3) yv3 ws angular3) 28 1 = true := by decide +kernel
theorem yc3_29 : block (columnOK true (flip 3) yv3 ws angular3) 29 1 = true := by decide +kernel
theorem yc3_30 : block (columnOK true (flip 3) yv3 ws angular3) 30 1 = true := by decide +kernel
theorem yc3_31 : block (columnOK true (flip 3) yv3 ws angular3) 31 1 = true := by decide +kernel
theorem yc3_32 : block (columnOK true (flip 3) yv3 ws angular3) 32 1 = true := by decide +kernel
theorem yc3_33 : block (columnOK true (flip 3) yv3 ws angular3) 33 1 = true := by decide +kernel
theorem yc3_34 : block (columnOK true (flip 3) yv3 ws angular3) 34 1 = true := by decide +kernel
theorem yc3_35 : block (columnOK true (flip 3) yv3 ws angular3) 35 1 = true := by decide +kernel
theorem yc3_36 : block (columnOK true (flip 3) yv3 ws angular3) 36 1 = true := by decide +kernel
theorem yc3_37 : block (columnOK true (flip 3) yv3 ws angular3) 37 1 = true := by decide +kernel
theorem yc3_38 : block (columnOK true (flip 3) yv3 ws angular3) 38 1 = true := by decide +kernel
theorem yc3_39 : block (columnOK true (flip 3) yv3 ws angular3) 39 1 = true := by decide +kernel
theorem yc3_40 : block (columnOK true (flip 3) yv3 ws angular3) 40 1 = true := by decide +kernel
theorem yc3_41 : block (columnOK true (flip 3) yv3 ws angular3) 41 1 = true := by decide +kernel
theorem yc3_42 : block (columnOK true (flip 3) yv3 ws angular3) 42 1 = true := by decide +kernel
theorem yc3_43 : block (columnOK true (flip 3) yv3 ws angular3) 43 1 = true := by decide +kernel
theorem yc3_44 : block (columnOK true (flip 3) yv3 ws angular3) 44 1 = true := by decide +kernel
theorem yc3_45 : block (columnOK true (flip 3) yv3 ws angular3) 45 1 = true := by decide +kernel
theorem yc3_46 : block (columnOK true (flip 3) yv3 ws angular3) 46 1 = true := by decide +kernel
theorem yc3_47 : block (columnOK true (flip 3) yv3 ws angular3) 47 1 = true := by decide +kernel
theorem yc3_48 : block (columnOK true (flip 3) yv3 ws angular3) 48 1 = true := by decide +kernel
theorem yc3_49 : block (columnOK true (flip 3) yv3 ws angular3) 49 1 = true := by decide +kernel
theorem yc3_50 : block (columnOK true (flip 3) yv3 ws angular3) 50 1 = true := by decide +kernel
theorem yc3_51 : block (columnOK true (flip 3) yv3 ws angular3) 51 1 = true := by decide +kernel
theorem yc3_52 : block (columnOK true (flip 3) yv3 ws angular3) 52 1 = true := by decide +kernel
theorem yc3_53 : block (columnOK true (flip 3) yv3 ws angular3) 53 1 = true := by decide +kernel
theorem yc3_54 : block (columnOK true (flip 3) yv3 ws angular3) 54 1 = true := by decide +kernel
theorem yc3_55 : block (columnOK true (flip 3) yv3 ws angular3) 55 1 = true := by decide +kernel
theorem yc3_56 : block (columnOK true (flip 3) yv3 ws angular3) 56 1 = true := by decide +kernel
theorem yc3_57 : block (columnOK true (flip 3) yv3 ws angular3) 57 1 = true := by decide +kernel
theorem yc3_58 : block (columnOK true (flip 3) yv3 ws angular3) 58 1 = true := by decide +kernel
theorem yc3_59 : block (columnOK true (flip 3) yv3 ws angular3) 59 1 = true := by decide +kernel
theorem yc3_60 : block (columnOK true (flip 3) yv3 ws angular3) 60 1 = true := by decide +kernel
theorem yc3 : every (columnOK true (flip 3) yv3 ws angular3) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc3_0 yc3_1 rfl rfl) yc3_2 rfl rfl) yc3_3 rfl rfl) yc3_4 rfl rfl) yc3_5 rfl rfl) yc3_6 rfl rfl) yc3_7 rfl rfl) yc3_8 rfl rfl) yc3_9 rfl rfl) yc3_10 rfl rfl) yc3_11 rfl rfl) yc3_12 rfl rfl) yc3_13 rfl rfl) yc3_14 rfl rfl) yc3_15 rfl rfl) yc3_16 rfl rfl) yc3_17 rfl rfl) yc3_18 rfl rfl) yc3_19 rfl rfl) yc3_20 rfl rfl) yc3_21 rfl rfl) yc3_22 rfl rfl) yc3_23 rfl rfl) yc3_24 rfl rfl) yc3_25 rfl rfl) yc3_26 rfl rfl) yc3_27 rfl rfl) yc3_28 rfl rfl) yc3_29 rfl rfl) yc3_30 rfl rfl) yc3_31 rfl rfl) yc3_32 rfl rfl) yc3_33 rfl rfl) yc3_34 rfl rfl) yc3_35 rfl rfl) yc3_36 rfl rfl) yc3_37 rfl rfl) yc3_38 rfl rfl) yc3_39 rfl rfl) yc3_40 rfl rfl) yc3_41 rfl rfl) yc3_42 rfl rfl) yc3_43 rfl rfl) yc3_44 rfl rfl) yc3_45 rfl rfl) yc3_46 rfl rfl) yc3_47 rfl rfl) yc3_48 rfl rfl) yc3_49 rfl rfl) yc3_50 rfl rfl) yc3_51 rfl rfl) yc3_52 rfl rfl) yc3_53 rfl rfl) yc3_54 rfl rfl) yc3_55 rfl rfl) yc3_56 rfl rfl) yc3_57 rfl rfl) yc3_58 rfl rfl) yc3_59 rfl rfl) yc3_60 rfl rfl)
theorem yl3 : link 1026 true (flip 3) (read b3) yv3 ws angular3 = true :=
  linkFull yt3 yc3 (by decide +kernel)
theorem mid3 : intermediateOK angular3 = true := by decide +kernel
theorem yc100_0 : block (columnOK true (flip 100) yv3 ws angular100) 0 1 = true := by decide +kernel
theorem yc100_1 : block (columnOK true (flip 100) yv3 ws angular100) 1 1 = true := by decide +kernel
theorem yc100_2 : block (columnOK true (flip 100) yv3 ws angular100) 2 1 = true := by decide +kernel
theorem yc100_3 : block (columnOK true (flip 100) yv3 ws angular100) 3 1 = true := by decide +kernel
theorem yc100_4 : block (columnOK true (flip 100) yv3 ws angular100) 4 1 = true := by decide +kernel
theorem yc100_5 : block (columnOK true (flip 100) yv3 ws angular100) 5 1 = true := by decide +kernel
theorem yc100_6 : block (columnOK true (flip 100) yv3 ws angular100) 6 1 = true := by decide +kernel
theorem yc100_7 : block (columnOK true (flip 100) yv3 ws angular100) 7 1 = true := by decide +kernel
theorem yc100_8 : block (columnOK true (flip 100) yv3 ws angular100) 8 1 = true := by decide +kernel
theorem yc100_9 : block (columnOK true (flip 100) yv3 ws angular100) 9 1 = true := by decide +kernel
theorem yc100_10 : block (columnOK true (flip 100) yv3 ws angular100) 10 1 = true := by decide +kernel
theorem yc100_11 : block (columnOK true (flip 100) yv3 ws angular100) 11 1 = true := by decide +kernel
theorem yc100_12 : block (columnOK true (flip 100) yv3 ws angular100) 12 1 = true := by decide +kernel
theorem yc100_13 : block (columnOK true (flip 100) yv3 ws angular100) 13 1 = true := by decide +kernel
theorem yc100_14 : block (columnOK true (flip 100) yv3 ws angular100) 14 1 = true := by decide +kernel
theorem yc100_15 : block (columnOK true (flip 100) yv3 ws angular100) 15 1 = true := by decide +kernel
theorem yc100_16 : block (columnOK true (flip 100) yv3 ws angular100) 16 1 = true := by decide +kernel
theorem yc100_17 : block (columnOK true (flip 100) yv3 ws angular100) 17 1 = true := by decide +kernel
theorem yc100_18 : block (columnOK true (flip 100) yv3 ws angular100) 18 1 = true := by decide +kernel
theorem yc100_19 : block (columnOK true (flip 100) yv3 ws angular100) 19 1 = true := by decide +kernel
theorem yc100_20 : block (columnOK true (flip 100) yv3 ws angular100) 20 1 = true := by decide +kernel
theorem yc100_21 : block (columnOK true (flip 100) yv3 ws angular100) 21 1 = true := by decide +kernel
theorem yc100_22 : block (columnOK true (flip 100) yv3 ws angular100) 22 1 = true := by decide +kernel
theorem yc100_23 : block (columnOK true (flip 100) yv3 ws angular100) 23 1 = true := by decide +kernel
theorem yc100_24 : block (columnOK true (flip 100) yv3 ws angular100) 24 1 = true := by decide +kernel
theorem yc100_25 : block (columnOK true (flip 100) yv3 ws angular100) 25 1 = true := by decide +kernel
theorem yc100_26 : block (columnOK true (flip 100) yv3 ws angular100) 26 1 = true := by decide +kernel
theorem yc100_27 : block (columnOK true (flip 100) yv3 ws angular100) 27 1 = true := by decide +kernel
theorem yc100_28 : block (columnOK true (flip 100) yv3 ws angular100) 28 1 = true := by decide +kernel
theorem yc100_29 : block (columnOK true (flip 100) yv3 ws angular100) 29 1 = true := by decide +kernel
theorem yc100_30 : block (columnOK true (flip 100) yv3 ws angular100) 30 1 = true := by decide +kernel
theorem yc100_31 : block (columnOK true (flip 100) yv3 ws angular100) 31 1 = true := by decide +kernel
theorem yc100_32 : block (columnOK true (flip 100) yv3 ws angular100) 32 1 = true := by decide +kernel
theorem yc100_33 : block (columnOK true (flip 100) yv3 ws angular100) 33 1 = true := by decide +kernel
theorem yc100_34 : block (columnOK true (flip 100) yv3 ws angular100) 34 1 = true := by decide +kernel
theorem yc100_35 : block (columnOK true (flip 100) yv3 ws angular100) 35 1 = true := by decide +kernel
theorem yc100_36 : block (columnOK true (flip 100) yv3 ws angular100) 36 1 = true := by decide +kernel
theorem yc100_37 : block (columnOK true (flip 100) yv3 ws angular100) 37 1 = true := by decide +kernel
theorem yc100_38 : block (columnOK true (flip 100) yv3 ws angular100) 38 1 = true := by decide +kernel
theorem yc100_39 : block (columnOK true (flip 100) yv3 ws angular100) 39 1 = true := by decide +kernel
theorem yc100_40 : block (columnOK true (flip 100) yv3 ws angular100) 40 1 = true := by decide +kernel
theorem yc100_41 : block (columnOK true (flip 100) yv3 ws angular100) 41 1 = true := by decide +kernel
theorem yc100_42 : block (columnOK true (flip 100) yv3 ws angular100) 42 1 = true := by decide +kernel
theorem yc100_43 : block (columnOK true (flip 100) yv3 ws angular100) 43 1 = true := by decide +kernel
theorem yc100_44 : block (columnOK true (flip 100) yv3 ws angular100) 44 1 = true := by decide +kernel
theorem yc100_45 : block (columnOK true (flip 100) yv3 ws angular100) 45 1 = true := by decide +kernel
theorem yc100_46 : block (columnOK true (flip 100) yv3 ws angular100) 46 1 = true := by decide +kernel
theorem yc100_47 : block (columnOK true (flip 100) yv3 ws angular100) 47 1 = true := by decide +kernel
theorem yc100_48 : block (columnOK true (flip 100) yv3 ws angular100) 48 1 = true := by decide +kernel
theorem yc100_49 : block (columnOK true (flip 100) yv3 ws angular100) 49 1 = true := by decide +kernel
theorem yc100_50 : block (columnOK true (flip 100) yv3 ws angular100) 50 1 = true := by decide +kernel
theorem yc100_51 : block (columnOK true (flip 100) yv3 ws angular100) 51 1 = true := by decide +kernel
theorem yc100_52 : block (columnOK true (flip 100) yv3 ws angular100) 52 1 = true := by decide +kernel
theorem yc100_53 : block (columnOK true (flip 100) yv3 ws angular100) 53 1 = true := by decide +kernel
theorem yc100_54 : block (columnOK true (flip 100) yv3 ws angular100) 54 1 = true := by decide +kernel
theorem yc100_55 : block (columnOK true (flip 100) yv3 ws angular100) 55 1 = true := by decide +kernel
theorem yc100_56 : block (columnOK true (flip 100) yv3 ws angular100) 56 1 = true := by decide +kernel
theorem yc100_57 : block (columnOK true (flip 100) yv3 ws angular100) 57 1 = true := by decide +kernel
theorem yc100_58 : block (columnOK true (flip 100) yv3 ws angular100) 58 1 = true := by decide +kernel
theorem yc100_59 : block (columnOK true (flip 100) yv3 ws angular100) 59 1 = true := by decide +kernel
theorem yc100_60 : block (columnOK true (flip 100) yv3 ws angular100) 60 1 = true := by decide +kernel
theorem yc100 : every (columnOK true (flip 100) yv3 ws angular100) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc100_0 yc100_1 rfl rfl) yc100_2 rfl rfl) yc100_3 rfl rfl) yc100_4 rfl rfl) yc100_5 rfl rfl) yc100_6 rfl rfl) yc100_7 rfl rfl) yc100_8 rfl rfl) yc100_9 rfl rfl) yc100_10 rfl rfl) yc100_11 rfl rfl) yc100_12 rfl rfl) yc100_13 rfl rfl) yc100_14 rfl rfl) yc100_15 rfl rfl) yc100_16 rfl rfl) yc100_17 rfl rfl) yc100_18 rfl rfl) yc100_19 rfl rfl) yc100_20 rfl rfl) yc100_21 rfl rfl) yc100_22 rfl rfl) yc100_23 rfl rfl) yc100_24 rfl rfl) yc100_25 rfl rfl) yc100_26 rfl rfl) yc100_27 rfl rfl) yc100_28 rfl rfl) yc100_29 rfl rfl) yc100_30 rfl rfl) yc100_31 rfl rfl) yc100_32 rfl rfl) yc100_33 rfl rfl) yc100_34 rfl rfl) yc100_35 rfl rfl) yc100_36 rfl rfl) yc100_37 rfl rfl) yc100_38 rfl rfl) yc100_39 rfl rfl) yc100_40 rfl rfl) yc100_41 rfl rfl) yc100_42 rfl rfl) yc100_43 rfl rfl) yc100_44 rfl rfl) yc100_45 rfl rfl) yc100_46 rfl rfl) yc100_47 rfl rfl) yc100_48 rfl rfl) yc100_49 rfl rfl) yc100_50 rfl rfl) yc100_51 rfl rfl) yc100_52 rfl rfl) yc100_53 rfl rfl) yc100_54 rfl rfl) yc100_55 rfl rfl) yc100_56 rfl rfl) yc100_57 rfl rfl) yc100_58 rfl rfl) yc100_59 rfl rfl) yc100_60 rfl rfl)
theorem yl100 : link 1026 true (flip 100) (read b3) yv3 ws angular100 = true :=
  linkFull yt3 yc100 (by decide +kernel)
theorem mid100 : intermediateOK angular100 = true := by decide +kernel
