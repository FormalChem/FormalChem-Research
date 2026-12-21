import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a83 : Data := yReal 83
def b83 : Data := yImag 83
theorem yr83_0 : block (angChecks 83 a83 b83) 0 34 = true := angBlock_to_block 83 a83 b83 0 34 (by decide +kernel)
theorem yr83_1 : block (angChecks 83 a83 b83) 34 34 = true := angBlock_to_block 83 a83 b83 34 34 (by decide +kernel)
theorem yr83_2 : block (angChecks 83 a83 b83) 68 34 = true := angBlock_to_block 83 a83 b83 68 34 (by decide +kernel)
theorem yr83_3 : block (angChecks 83 a83 b83) 102 34 = true := angBlock_to_block 83 a83 b83 102 34 (by decide +kernel)
theorem yr83_4 : block (angChecks 83 a83 b83) 136 34 = true := angBlock_to_block 83 a83 b83 136 34 (by decide +kernel)
theorem yr83_5 : block (angChecks 83 a83 b83) 170 34 = true := angBlock_to_block 83 a83 b83 170 34 (by decide +kernel)
theorem yr83_6 : block (angChecks 83 a83 b83) 204 34 = true := angBlock_to_block 83 a83 b83 204 34 (by decide +kernel)
theorem yr83_7 : block (angChecks 83 a83 b83) 238 34 = true := angBlock_to_block 83 a83 b83 238 34 (by decide +kernel)
theorem yr83_8 : block (angChecks 83 a83 b83) 272 34 = true := angBlock_to_block 83 a83 b83 272 34 (by decide +kernel)
theorem yr83_9 : block (angChecks 83 a83 b83) 306 34 = true := angBlock_to_block 83 a83 b83 306 34 (by decide +kernel)
theorem yr83_10 : block (angChecks 83 a83 b83) 340 34 = true := angBlock_to_block 83 a83 b83 340 34 (by decide +kernel)
theorem yr83_11 : block (angChecks 83 a83 b83) 374 34 = true := angBlock_to_block 83 a83 b83 374 34 (by decide +kernel)
theorem yr83_12 : block (angChecks 83 a83 b83) 408 34 = true := angBlock_to_block 83 a83 b83 408 34 (by decide +kernel)
theorem yr83_13 : block (angChecks 83 a83 b83) 442 34 = true := angBlock_to_block 83 a83 b83 442 34 (by decide +kernel)
theorem yr83_14 : block (angChecks 83 a83 b83) 476 34 = true := angBlock_to_block 83 a83 b83 476 34 (by decide +kernel)
theorem yr83_15 : block (angChecks 83 a83 b83) 510 34 = true := angBlock_to_block 83 a83 b83 510 34 (by decide +kernel)
theorem yr83_16 : block (angChecks 83 a83 b83) 544 34 = true := angBlock_to_block 83 a83 b83 544 34 (by decide +kernel)
theorem yr83_17 : block (angChecks 83 a83 b83) 578 34 = true := angBlock_to_block 83 a83 b83 578 34 (by decide +kernel)
theorem yr83_18 : block (angChecks 83 a83 b83) 612 34 = true := angBlock_to_block 83 a83 b83 612 34 (by decide +kernel)
theorem yr83_19 : block (angChecks 83 a83 b83) 646 34 = true := angBlock_to_block 83 a83 b83 646 34 (by decide +kernel)
theorem yr83_20 : block (angChecks 83 a83 b83) 680 34 = true := angBlock_to_block 83 a83 b83 680 34 (by decide +kernel)
theorem yr83_21 : block (angChecks 83 a83 b83) 714 34 = true := angBlock_to_block 83 a83 b83 714 34 (by decide +kernel)
theorem yr83_22 : block (angChecks 83 a83 b83) 748 34 = true := angBlock_to_block 83 a83 b83 748 34 (by decide +kernel)
theorem yr83_23 : block (angChecks 83 a83 b83) 782 34 = true := angBlock_to_block 83 a83 b83 782 34 (by decide +kernel)
theorem yr83_24 : block (angChecks 83 a83 b83) 816 34 = true := angBlock_to_block 83 a83 b83 816 34 (by decide +kernel)
theorem yr83_25 : block (angChecks 83 a83 b83) 850 34 = true := angBlock_to_block 83 a83 b83 850 34 (by decide +kernel)
theorem yr83_26 : block (angChecks 83 a83 b83) 884 34 = true := angBlock_to_block 83 a83 b83 884 34 (by decide +kernel)
theorem yr83_27 : block (angChecks 83 a83 b83) 918 34 = true := angBlock_to_block 83 a83 b83 918 34 (by decide +kernel)
theorem yr83_28 : block (angChecks 83 a83 b83) 952 34 = true := angBlock_to_block 83 a83 b83 952 34 (by decide +kernel)
theorem yr83_29 : block (angChecks 83 a83 b83) 986 34 = true := angBlock_to_block 83 a83 b83 986 34 (by decide +kernel)
theorem yr83_30 : block (angChecks 83 a83 b83) 1020 6 = true := angBlock_to_block 83 a83 b83 1020 6 (by decide +kernel)
theorem yr83 : angularOK (ycell 83) (read a83) (read b83) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr83_0 yr83_1 rfl rfl) yr83_2 rfl rfl) yr83_3 rfl rfl) yr83_4 rfl rfl) yr83_5 rfl rfl) yr83_6 rfl rfl) yr83_7 rfl rfl) yr83_8 rfl rfl) yr83_9 rfl rfl) yr83_10 rfl rfl) yr83_11 rfl rfl) yr83_12 rfl rfl) yr83_13 rfl rfl) yr83_14 rfl rfl) yr83_15 rfl rfl) yr83_16 rfl rfl) yr83_17 rfl rfl) yr83_18 rfl rfl) yr83_19 rfl rfl) yr83_20 rfl rfl) yr83_21 rfl rfl) yr83_22 rfl rfl) yr83_23 rfl rfl) yr83_24 rfl rfl) yr83_25 rfl rfl) yr83_26 rfl rfl) yr83_27 rfl rfl) yr83_28 rfl rfl) yr83_29 rfl rfl) yr83_30 rfl rfl) (by decide +kernel)

def yv83 : PackedRows := yPacked 83
theorem yt83_0 : block (taylorOK (read b83) yv83) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 0 65 (by decide +kernel)
theorem yt83_1 : block (taylorOK (read b83) yv83) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 65 65 (by decide +kernel)
theorem yt83_2 : block (taylorOK (read b83) yv83) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 130 65 (by decide +kernel)
theorem yt83_3 : block (taylorOK (read b83) yv83) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 195 65 (by decide +kernel)
theorem yt83_4 : block (taylorOK (read b83) yv83) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 260 65 (by decide +kernel)
theorem yt83_5 : block (taylorOK (read b83) yv83) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 325 65 (by decide +kernel)
theorem yt83_6 : block (taylorOK (read b83) yv83) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 390 65 (by decide +kernel)
theorem yt83_7 : block (taylorOK (read b83) yv83) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 455 65 (by decide +kernel)
theorem yt83_8 : block (taylorOK (read b83) yv83) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 520 65 (by decide +kernel)
theorem yt83_9 : block (taylorOK (read b83) yv83) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 585 65 (by decide +kernel)
theorem yt83_10 : block (taylorOK (read b83) yv83) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 650 65 (by decide +kernel)
theorem yt83_11 : block (taylorOK (read b83) yv83) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 715 65 (by decide +kernel)
theorem yt83_12 : block (taylorOK (read b83) yv83) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 780 65 (by decide +kernel)
theorem yt83_13 : block (taylorOK (read b83) yv83) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 845 65 (by decide +kernel)
theorem yt83_14 : block (taylorOK (read b83) yv83) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 910 65 (by decide +kernel)
theorem yt83_15 : block (taylorOK (read b83) yv83) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b83 yv83 975 51 (by decide +kernel)
theorem yt83 : every (taylorOK (read b83) yv83) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt83_0 yt83_1 rfl rfl) yt83_2 rfl rfl) yt83_3 rfl rfl) yt83_4 rfl rfl) yt83_5 rfl rfl) yt83_6 rfl rfl) yt83_7 rfl rfl) yt83_8 rfl rfl) yt83_9 rfl rfl) yt83_10 rfl rfl) yt83_11 rfl rfl) yt83_12 rfl rfl) yt83_13 rfl rfl) yt83_14 rfl rfl) yt83_15 rfl rfl)
theorem yc83_0 : block (columnOK true (flip 83) yv83 ws angular83) 0 1 = true := by decide +kernel
theorem yc83_1 : block (columnOK true (flip 83) yv83 ws angular83) 1 1 = true := by decide +kernel
theorem yc83_2 : block (columnOK true (flip 83) yv83 ws angular83) 2 1 = true := by decide +kernel
theorem yc83_3 : block (columnOK true (flip 83) yv83 ws angular83) 3 1 = true := by decide +kernel
theorem yc83_4 : block (columnOK true (flip 83) yv83 ws angular83) 4 1 = true := by decide +kernel
theorem yc83_5 : block (columnOK true (flip 83) yv83 ws angular83) 5 1 = true := by decide +kernel
theorem yc83_6 : block (columnOK true (flip 83) yv83 ws angular83) 6 1 = true := by decide +kernel
theorem yc83_7 : block (columnOK true (flip 83) yv83 ws angular83) 7 1 = true := by decide +kernel
theorem yc83_8 : block (columnOK true (flip 83) yv83 ws angular83) 8 1 = true := by decide +kernel
theorem yc83_9 : block (columnOK true (flip 83) yv83 ws angular83) 9 1 = true := by decide +kernel
theorem yc83_10 : block (columnOK true (flip 83) yv83 ws angular83) 10 1 = true := by decide +kernel
theorem yc83_11 : block (columnOK true (flip 83) yv83 ws angular83) 11 1 = true := by decide +kernel
theorem yc83_12 : block (columnOK true (flip 83) yv83 ws angular83) 12 1 = true := by decide +kernel
theorem yc83_13 : block (columnOK true (flip 83) yv83 ws angular83) 13 1 = true := by decide +kernel
theorem yc83_14 : block (columnOK true (flip 83) yv83 ws angular83) 14 1 = true := by decide +kernel
theorem yc83_15 : block (columnOK true (flip 83) yv83 ws angular83) 15 1 = true := by decide +kernel
theorem yc83_16 : block (columnOK true (flip 83) yv83 ws angular83) 16 1 = true := by decide +kernel
theorem yc83_17 : block (columnOK true (flip 83) yv83 ws angular83) 17 1 = true := by decide +kernel
theorem yc83_18 : block (columnOK true (flip 83) yv83 ws angular83) 18 1 = true := by decide +kernel
theorem yc83_19 : block (columnOK true (flip 83) yv83 ws angular83) 19 1 = true := by decide +kernel
theorem yc83_20 : block (columnOK true (flip 83) yv83 ws angular83) 20 1 = true := by decide +kernel
theorem yc83_21 : block (columnOK true (flip 83) yv83 ws angular83) 21 1 = true := by decide +kernel
theorem yc83_22 : block (columnOK true (flip 83) yv83 ws angular83) 22 1 = true := by decide +kernel
theorem yc83_23 : block (columnOK true (flip 83) yv83 ws angular83) 23 1 = true := by decide +kernel
theorem yc83_24 : block (columnOK true (flip 83) yv83 ws angular83) 24 1 = true := by decide +kernel
theorem yc83_25 : block (columnOK true (flip 83) yv83 ws angular83) 25 1 = true := by decide +kernel
theorem yc83_26 : block (columnOK true (flip 83) yv83 ws angular83) 26 1 = true := by decide +kernel
theorem yc83_27 : block (columnOK true (flip 83) yv83 ws angular83) 27 1 = true := by decide +kernel
theorem yc83_28 : block (columnOK true (flip 83) yv83 ws angular83) 28 1 = true := by decide +kernel
theorem yc83_29 : block (columnOK true (flip 83) yv83 ws angular83) 29 1 = true := by decide +kernel
theorem yc83_30 : block (columnOK true (flip 83) yv83 ws angular83) 30 1 = true := by decide +kernel
theorem yc83_31 : block (columnOK true (flip 83) yv83 ws angular83) 31 1 = true := by decide +kernel
theorem yc83_32 : block (columnOK true (flip 83) yv83 ws angular83) 32 1 = true := by decide +kernel
theorem yc83_33 : block (columnOK true (flip 83) yv83 ws angular83) 33 1 = true := by decide +kernel
theorem yc83_34 : block (columnOK true (flip 83) yv83 ws angular83) 34 1 = true := by decide +kernel
theorem yc83_35 : block (columnOK true (flip 83) yv83 ws angular83) 35 1 = true := by decide +kernel
theorem yc83_36 : block (columnOK true (flip 83) yv83 ws angular83) 36 1 = true := by decide +kernel
theorem yc83_37 : block (columnOK true (flip 83) yv83 ws angular83) 37 1 = true := by decide +kernel
theorem yc83_38 : block (columnOK true (flip 83) yv83 ws angular83) 38 1 = true := by decide +kernel
theorem yc83_39 : block (columnOK true (flip 83) yv83 ws angular83) 39 1 = true := by decide +kernel
theorem yc83_40 : block (columnOK true (flip 83) yv83 ws angular83) 40 1 = true := by decide +kernel
theorem yc83_41 : block (columnOK true (flip 83) yv83 ws angular83) 41 1 = true := by decide +kernel
theorem yc83_42 : block (columnOK true (flip 83) yv83 ws angular83) 42 1 = true := by decide +kernel
theorem yc83_43 : block (columnOK true (flip 83) yv83 ws angular83) 43 1 = true := by decide +kernel
theorem yc83_44 : block (columnOK true (flip 83) yv83 ws angular83) 44 1 = true := by decide +kernel
theorem yc83_45 : block (columnOK true (flip 83) yv83 ws angular83) 45 1 = true := by decide +kernel
theorem yc83_46 : block (columnOK true (flip 83) yv83 ws angular83) 46 1 = true := by decide +kernel
theorem yc83_47 : block (columnOK true (flip 83) yv83 ws angular83) 47 1 = true := by decide +kernel
theorem yc83_48 : block (columnOK true (flip 83) yv83 ws angular83) 48 1 = true := by decide +kernel
theorem yc83_49 : block (columnOK true (flip 83) yv83 ws angular83) 49 1 = true := by decide +kernel
theorem yc83_50 : block (columnOK true (flip 83) yv83 ws angular83) 50 1 = true := by decide +kernel
theorem yc83_51 : block (columnOK true (flip 83) yv83 ws angular83) 51 1 = true := by decide +kernel
theorem yc83_52 : block (columnOK true (flip 83) yv83 ws angular83) 52 1 = true := by decide +kernel
theorem yc83_53 : block (columnOK true (flip 83) yv83 ws angular83) 53 1 = true := by decide +kernel
theorem yc83_54 : block (columnOK true (flip 83) yv83 ws angular83) 54 1 = true := by decide +kernel
theorem yc83_55 : block (columnOK true (flip 83) yv83 ws angular83) 55 1 = true := by decide +kernel
theorem yc83_56 : block (columnOK true (flip 83) yv83 ws angular83) 56 1 = true := by decide +kernel
theorem yc83_57 : block (columnOK true (flip 83) yv83 ws angular83) 57 1 = true := by decide +kernel
theorem yc83_58 : block (columnOK true (flip 83) yv83 ws angular83) 58 1 = true := by decide +kernel
theorem yc83_59 : block (columnOK true (flip 83) yv83 ws angular83) 59 1 = true := by decide +kernel
theorem yc83_60 : block (columnOK true (flip 83) yv83 ws angular83) 60 1 = true := by decide +kernel
theorem yc83 : every (columnOK true (flip 83) yv83 ws angular83) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc83_0 yc83_1 rfl rfl) yc83_2 rfl rfl) yc83_3 rfl rfl) yc83_4 rfl rfl) yc83_5 rfl rfl) yc83_6 rfl rfl) yc83_7 rfl rfl) yc83_8 rfl rfl) yc83_9 rfl rfl) yc83_10 rfl rfl) yc83_11 rfl rfl) yc83_12 rfl rfl) yc83_13 rfl rfl) yc83_14 rfl rfl) yc83_15 rfl rfl) yc83_16 rfl rfl) yc83_17 rfl rfl) yc83_18 rfl rfl) yc83_19 rfl rfl) yc83_20 rfl rfl) yc83_21 rfl rfl) yc83_22 rfl rfl) yc83_23 rfl rfl) yc83_24 rfl rfl) yc83_25 rfl rfl) yc83_26 rfl rfl) yc83_27 rfl rfl) yc83_28 rfl rfl) yc83_29 rfl rfl) yc83_30 rfl rfl) yc83_31 rfl rfl) yc83_32 rfl rfl) yc83_33 rfl rfl) yc83_34 rfl rfl) yc83_35 rfl rfl) yc83_36 rfl rfl) yc83_37 rfl rfl) yc83_38 rfl rfl) yc83_39 rfl rfl) yc83_40 rfl rfl) yc83_41 rfl rfl) yc83_42 rfl rfl) yc83_43 rfl rfl) yc83_44 rfl rfl) yc83_45 rfl rfl) yc83_46 rfl rfl) yc83_47 rfl rfl) yc83_48 rfl rfl) yc83_49 rfl rfl) yc83_50 rfl rfl) yc83_51 rfl rfl) yc83_52 rfl rfl) yc83_53 rfl rfl) yc83_54 rfl rfl) yc83_55 rfl rfl) yc83_56 rfl rfl) yc83_57 rfl rfl) yc83_58 rfl rfl) yc83_59 rfl rfl) yc83_60 rfl rfl)
theorem yl83 : link 1026 true (flip 83) (read b83) yv83 ws angular83 = true :=
  linkFull yt83 yc83 (by decide +kernel)
theorem mid83 : intermediateOK angular83 = true := by decide +kernel
theorem yc180_0 : block (columnOK true (flip 180) yv83 ws angular180) 0 1 = true := by decide +kernel
theorem yc180_1 : block (columnOK true (flip 180) yv83 ws angular180) 1 1 = true := by decide +kernel
theorem yc180_2 : block (columnOK true (flip 180) yv83 ws angular180) 2 1 = true := by decide +kernel
theorem yc180_3 : block (columnOK true (flip 180) yv83 ws angular180) 3 1 = true := by decide +kernel
theorem yc180_4 : block (columnOK true (flip 180) yv83 ws angular180) 4 1 = true := by decide +kernel
theorem yc180_5 : block (columnOK true (flip 180) yv83 ws angular180) 5 1 = true := by decide +kernel
theorem yc180_6 : block (columnOK true (flip 180) yv83 ws angular180) 6 1 = true := by decide +kernel
theorem yc180_7 : block (columnOK true (flip 180) yv83 ws angular180) 7 1 = true := by decide +kernel
theorem yc180_8 : block (columnOK true (flip 180) yv83 ws angular180) 8 1 = true := by decide +kernel
theorem yc180_9 : block (columnOK true (flip 180) yv83 ws angular180) 9 1 = true := by decide +kernel
theorem yc180_10 : block (columnOK true (flip 180) yv83 ws angular180) 10 1 = true := by decide +kernel
theorem yc180_11 : block (columnOK true (flip 180) yv83 ws angular180) 11 1 = true := by decide +kernel
theorem yc180_12 : block (columnOK true (flip 180) yv83 ws angular180) 12 1 = true := by decide +kernel
theorem yc180_13 : block (columnOK true (flip 180) yv83 ws angular180) 13 1 = true := by decide +kernel
theorem yc180_14 : block (columnOK true (flip 180) yv83 ws angular180) 14 1 = true := by decide +kernel
theorem yc180_15 : block (columnOK true (flip 180) yv83 ws angular180) 15 1 = true := by decide +kernel
theorem yc180_16 : block (columnOK true (flip 180) yv83 ws angular180) 16 1 = true := by decide +kernel
theorem yc180_17 : block (columnOK true (flip 180) yv83 ws angular180) 17 1 = true := by decide +kernel
theorem yc180_18 : block (columnOK true (flip 180) yv83 ws angular180) 18 1 = true := by decide +kernel
theorem yc180_19 : block (columnOK true (flip 180) yv83 ws angular180) 19 1 = true := by decide +kernel
theorem yc180_20 : block (columnOK true (flip 180) yv83 ws angular180) 20 1 = true := by decide +kernel
theorem yc180_21 : block (columnOK true (flip 180) yv83 ws angular180) 21 1 = true := by decide +kernel
theorem yc180_22 : block (columnOK true (flip 180) yv83 ws angular180) 22 1 = true := by decide +kernel
theorem yc180_23 : block (columnOK true (flip 180) yv83 ws angular180) 23 1 = true := by decide +kernel
theorem yc180_24 : block (columnOK true (flip 180) yv83 ws angular180) 24 1 = true := by decide +kernel
theorem yc180_25 : block (columnOK true (flip 180) yv83 ws angular180) 25 1 = true := by decide +kernel
theorem yc180_26 : block (columnOK true (flip 180) yv83 ws angular180) 26 1 = true := by decide +kernel
theorem yc180_27 : block (columnOK true (flip 180) yv83 ws angular180) 27 1 = true := by decide +kernel
theorem yc180_28 : block (columnOK true (flip 180) yv83 ws angular180) 28 1 = true := by decide +kernel
theorem yc180_29 : block (columnOK true (flip 180) yv83 ws angular180) 29 1 = true := by decide +kernel
theorem yc180_30 : block (columnOK true (flip 180) yv83 ws angular180) 30 1 = true := by decide +kernel
theorem yc180_31 : block (columnOK true (flip 180) yv83 ws angular180) 31 1 = true := by decide +kernel
theorem yc180_32 : block (columnOK true (flip 180) yv83 ws angular180) 32 1 = true := by decide +kernel
theorem yc180_33 : block (columnOK true (flip 180) yv83 ws angular180) 33 1 = true := by decide +kernel
theorem yc180_34 : block (columnOK true (flip 180) yv83 ws angular180) 34 1 = true := by decide +kernel
theorem yc180_35 : block (columnOK true (flip 180) yv83 ws angular180) 35 1 = true := by decide +kernel
theorem yc180_36 : block (columnOK true (flip 180) yv83 ws angular180) 36 1 = true := by decide +kernel
theorem yc180_37 : block (columnOK true (flip 180) yv83 ws angular180) 37 1 = true := by decide +kernel
theorem yc180_38 : block (columnOK true (flip 180) yv83 ws angular180) 38 1 = true := by decide +kernel
theorem yc180_39 : block (columnOK true (flip 180) yv83 ws angular180) 39 1 = true := by decide +kernel
theorem yc180_40 : block (columnOK true (flip 180) yv83 ws angular180) 40 1 = true := by decide +kernel
theorem yc180_41 : block (columnOK true (flip 180) yv83 ws angular180) 41 1 = true := by decide +kernel
theorem yc180_42 : block (columnOK true (flip 180) yv83 ws angular180) 42 1 = true := by decide +kernel
theorem yc180_43 : block (columnOK true (flip 180) yv83 ws angular180) 43 1 = true := by decide +kernel
theorem yc180_44 : block (columnOK true (flip 180) yv83 ws angular180) 44 1 = true := by decide +kernel
theorem yc180_45 : block (columnOK true (flip 180) yv83 ws angular180) 45 1 = true := by decide +kernel
theorem yc180_46 : block (columnOK true (flip 180) yv83 ws angular180) 46 1 = true := by decide +kernel
theorem yc180_47 : block (columnOK true (flip 180) yv83 ws angular180) 47 1 = true := by decide +kernel
theorem yc180_48 : block (columnOK true (flip 180) yv83 ws angular180) 48 1 = true := by decide +kernel
theorem yc180_49 : block (columnOK true (flip 180) yv83 ws angular180) 49 1 = true := by decide +kernel
theorem yc180_50 : block (columnOK true (flip 180) yv83 ws angular180) 50 1 = true := by decide +kernel
theorem yc180_51 : block (columnOK true (flip 180) yv83 ws angular180) 51 1 = true := by decide +kernel
theorem yc180_52 : block (columnOK true (flip 180) yv83 ws angular180) 52 1 = true := by decide +kernel
theorem yc180_53 : block (columnOK true (flip 180) yv83 ws angular180) 53 1 = true := by decide +kernel
theorem yc180_54 : block (columnOK true (flip 180) yv83 ws angular180) 54 1 = true := by decide +kernel
theorem yc180_55 : block (columnOK true (flip 180) yv83 ws angular180) 55 1 = true := by decide +kernel
theorem yc180_56 : block (columnOK true (flip 180) yv83 ws angular180) 56 1 = true := by decide +kernel
theorem yc180_57 : block (columnOK true (flip 180) yv83 ws angular180) 57 1 = true := by decide +kernel
theorem yc180_58 : block (columnOK true (flip 180) yv83 ws angular180) 58 1 = true := by decide +kernel
theorem yc180_59 : block (columnOK true (flip 180) yv83 ws angular180) 59 1 = true := by decide +kernel
theorem yc180_60 : block (columnOK true (flip 180) yv83 ws angular180) 60 1 = true := by decide +kernel
theorem yc180 : every (columnOK true (flip 180) yv83 ws angular180) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc180_0 yc180_1 rfl rfl) yc180_2 rfl rfl) yc180_3 rfl rfl) yc180_4 rfl rfl) yc180_5 rfl rfl) yc180_6 rfl rfl) yc180_7 rfl rfl) yc180_8 rfl rfl) yc180_9 rfl rfl) yc180_10 rfl rfl) yc180_11 rfl rfl) yc180_12 rfl rfl) yc180_13 rfl rfl) yc180_14 rfl rfl) yc180_15 rfl rfl) yc180_16 rfl rfl) yc180_17 rfl rfl) yc180_18 rfl rfl) yc180_19 rfl rfl) yc180_20 rfl rfl) yc180_21 rfl rfl) yc180_22 rfl rfl) yc180_23 rfl rfl) yc180_24 rfl rfl) yc180_25 rfl rfl) yc180_26 rfl rfl) yc180_27 rfl rfl) yc180_28 rfl rfl) yc180_29 rfl rfl) yc180_30 rfl rfl) yc180_31 rfl rfl) yc180_32 rfl rfl) yc180_33 rfl rfl) yc180_34 rfl rfl) yc180_35 rfl rfl) yc180_36 rfl rfl) yc180_37 rfl rfl) yc180_38 rfl rfl) yc180_39 rfl rfl) yc180_40 rfl rfl) yc180_41 rfl rfl) yc180_42 rfl rfl) yc180_43 rfl rfl) yc180_44 rfl rfl) yc180_45 rfl rfl) yc180_46 rfl rfl) yc180_47 rfl rfl) yc180_48 rfl rfl) yc180_49 rfl rfl) yc180_50 rfl rfl) yc180_51 rfl rfl) yc180_52 rfl rfl) yc180_53 rfl rfl) yc180_54 rfl rfl) yc180_55 rfl rfl) yc180_56 rfl rfl) yc180_57 rfl rfl) yc180_58 rfl rfl) yc180_59 rfl rfl) yc180_60 rfl rfl)
theorem yl180 : link 1026 true (flip 180) (read b83) yv83 ws angular180 = true :=
  linkFull yt83 yc180 (by decide +kernel)
theorem mid180 : intermediateOK angular180 = true := by decide +kernel
