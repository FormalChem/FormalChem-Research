import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a35 : Data := yReal 35
def b35 : Data := yImag 35
theorem yr35_0 : block (angChecks 35 a35 b35) 0 34 = true := angBlock_to_block 35 a35 b35 0 34 (by decide +kernel)
theorem yr35_1 : block (angChecks 35 a35 b35) 34 34 = true := angBlock_to_block 35 a35 b35 34 34 (by decide +kernel)
theorem yr35_2 : block (angChecks 35 a35 b35) 68 34 = true := angBlock_to_block 35 a35 b35 68 34 (by decide +kernel)
theorem yr35_3 : block (angChecks 35 a35 b35) 102 34 = true := angBlock_to_block 35 a35 b35 102 34 (by decide +kernel)
theorem yr35_4 : block (angChecks 35 a35 b35) 136 34 = true := angBlock_to_block 35 a35 b35 136 34 (by decide +kernel)
theorem yr35_5 : block (angChecks 35 a35 b35) 170 34 = true := angBlock_to_block 35 a35 b35 170 34 (by decide +kernel)
theorem yr35_6 : block (angChecks 35 a35 b35) 204 34 = true := angBlock_to_block 35 a35 b35 204 34 (by decide +kernel)
theorem yr35_7 : block (angChecks 35 a35 b35) 238 34 = true := angBlock_to_block 35 a35 b35 238 34 (by decide +kernel)
theorem yr35_8 : block (angChecks 35 a35 b35) 272 34 = true := angBlock_to_block 35 a35 b35 272 34 (by decide +kernel)
theorem yr35_9 : block (angChecks 35 a35 b35) 306 34 = true := angBlock_to_block 35 a35 b35 306 34 (by decide +kernel)
theorem yr35_10 : block (angChecks 35 a35 b35) 340 34 = true := angBlock_to_block 35 a35 b35 340 34 (by decide +kernel)
theorem yr35_11 : block (angChecks 35 a35 b35) 374 34 = true := angBlock_to_block 35 a35 b35 374 34 (by decide +kernel)
theorem yr35_12 : block (angChecks 35 a35 b35) 408 34 = true := angBlock_to_block 35 a35 b35 408 34 (by decide +kernel)
theorem yr35_13 : block (angChecks 35 a35 b35) 442 34 = true := angBlock_to_block 35 a35 b35 442 34 (by decide +kernel)
theorem yr35_14 : block (angChecks 35 a35 b35) 476 34 = true := angBlock_to_block 35 a35 b35 476 34 (by decide +kernel)
theorem yr35_15 : block (angChecks 35 a35 b35) 510 34 = true := angBlock_to_block 35 a35 b35 510 34 (by decide +kernel)
theorem yr35_16 : block (angChecks 35 a35 b35) 544 34 = true := angBlock_to_block 35 a35 b35 544 34 (by decide +kernel)
theorem yr35_17 : block (angChecks 35 a35 b35) 578 34 = true := angBlock_to_block 35 a35 b35 578 34 (by decide +kernel)
theorem yr35_18 : block (angChecks 35 a35 b35) 612 34 = true := angBlock_to_block 35 a35 b35 612 34 (by decide +kernel)
theorem yr35_19 : block (angChecks 35 a35 b35) 646 34 = true := angBlock_to_block 35 a35 b35 646 34 (by decide +kernel)
theorem yr35_20 : block (angChecks 35 a35 b35) 680 34 = true := angBlock_to_block 35 a35 b35 680 34 (by decide +kernel)
theorem yr35_21 : block (angChecks 35 a35 b35) 714 34 = true := angBlock_to_block 35 a35 b35 714 34 (by decide +kernel)
theorem yr35_22 : block (angChecks 35 a35 b35) 748 34 = true := angBlock_to_block 35 a35 b35 748 34 (by decide +kernel)
theorem yr35_23 : block (angChecks 35 a35 b35) 782 34 = true := angBlock_to_block 35 a35 b35 782 34 (by decide +kernel)
theorem yr35_24 : block (angChecks 35 a35 b35) 816 34 = true := angBlock_to_block 35 a35 b35 816 34 (by decide +kernel)
theorem yr35_25 : block (angChecks 35 a35 b35) 850 34 = true := angBlock_to_block 35 a35 b35 850 34 (by decide +kernel)
theorem yr35_26 : block (angChecks 35 a35 b35) 884 34 = true := angBlock_to_block 35 a35 b35 884 34 (by decide +kernel)
theorem yr35_27 : block (angChecks 35 a35 b35) 918 34 = true := angBlock_to_block 35 a35 b35 918 34 (by decide +kernel)
theorem yr35_28 : block (angChecks 35 a35 b35) 952 34 = true := angBlock_to_block 35 a35 b35 952 34 (by decide +kernel)
theorem yr35_29 : block (angChecks 35 a35 b35) 986 34 = true := angBlock_to_block 35 a35 b35 986 34 (by decide +kernel)
theorem yr35_30 : block (angChecks 35 a35 b35) 1020 6 = true := angBlock_to_block 35 a35 b35 1020 6 (by decide +kernel)
theorem yr35 : angularOK (ycell 35) (read a35) (read b35) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr35_0 yr35_1 rfl rfl) yr35_2 rfl rfl) yr35_3 rfl rfl) yr35_4 rfl rfl) yr35_5 rfl rfl) yr35_6 rfl rfl) yr35_7 rfl rfl) yr35_8 rfl rfl) yr35_9 rfl rfl) yr35_10 rfl rfl) yr35_11 rfl rfl) yr35_12 rfl rfl) yr35_13 rfl rfl) yr35_14 rfl rfl) yr35_15 rfl rfl) yr35_16 rfl rfl) yr35_17 rfl rfl) yr35_18 rfl rfl) yr35_19 rfl rfl) yr35_20 rfl rfl) yr35_21 rfl rfl) yr35_22 rfl rfl) yr35_23 rfl rfl) yr35_24 rfl rfl) yr35_25 rfl rfl) yr35_26 rfl rfl) yr35_27 rfl rfl) yr35_28 rfl rfl) yr35_29 rfl rfl) yr35_30 rfl rfl) (by decide +kernel)

def yv35 : PackedRows := yPacked 35
theorem yt35_0 : block (taylorOK (read b35) yv35) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 0 65 (by decide +kernel)
theorem yt35_1 : block (taylorOK (read b35) yv35) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 65 65 (by decide +kernel)
theorem yt35_2 : block (taylorOK (read b35) yv35) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 130 65 (by decide +kernel)
theorem yt35_3 : block (taylorOK (read b35) yv35) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 195 65 (by decide +kernel)
theorem yt35_4 : block (taylorOK (read b35) yv35) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 260 65 (by decide +kernel)
theorem yt35_5 : block (taylorOK (read b35) yv35) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 325 65 (by decide +kernel)
theorem yt35_6 : block (taylorOK (read b35) yv35) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 390 65 (by decide +kernel)
theorem yt35_7 : block (taylorOK (read b35) yv35) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 455 65 (by decide +kernel)
theorem yt35_8 : block (taylorOK (read b35) yv35) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 520 65 (by decide +kernel)
theorem yt35_9 : block (taylorOK (read b35) yv35) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 585 65 (by decide +kernel)
theorem yt35_10 : block (taylorOK (read b35) yv35) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 650 65 (by decide +kernel)
theorem yt35_11 : block (taylorOK (read b35) yv35) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 715 65 (by decide +kernel)
theorem yt35_12 : block (taylorOK (read b35) yv35) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 780 65 (by decide +kernel)
theorem yt35_13 : block (taylorOK (read b35) yv35) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 845 65 (by decide +kernel)
theorem yt35_14 : block (taylorOK (read b35) yv35) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 910 65 (by decide +kernel)
theorem yt35_15 : block (taylorOK (read b35) yv35) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b35 yv35 975 51 (by decide +kernel)
theorem yt35 : every (taylorOK (read b35) yv35) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt35_0 yt35_1 rfl rfl) yt35_2 rfl rfl) yt35_3 rfl rfl) yt35_4 rfl rfl) yt35_5 rfl rfl) yt35_6 rfl rfl) yt35_7 rfl rfl) yt35_8 rfl rfl) yt35_9 rfl rfl) yt35_10 rfl rfl) yt35_11 rfl rfl) yt35_12 rfl rfl) yt35_13 rfl rfl) yt35_14 rfl rfl) yt35_15 rfl rfl)
theorem yc35_0 : block (columnOK true (flip 35) yv35 ws angular35) 0 1 = true := by decide +kernel
theorem yc35_1 : block (columnOK true (flip 35) yv35 ws angular35) 1 1 = true := by decide +kernel
theorem yc35_2 : block (columnOK true (flip 35) yv35 ws angular35) 2 1 = true := by decide +kernel
theorem yc35_3 : block (columnOK true (flip 35) yv35 ws angular35) 3 1 = true := by decide +kernel
theorem yc35_4 : block (columnOK true (flip 35) yv35 ws angular35) 4 1 = true := by decide +kernel
theorem yc35_5 : block (columnOK true (flip 35) yv35 ws angular35) 5 1 = true := by decide +kernel
theorem yc35_6 : block (columnOK true (flip 35) yv35 ws angular35) 6 1 = true := by decide +kernel
theorem yc35_7 : block (columnOK true (flip 35) yv35 ws angular35) 7 1 = true := by decide +kernel
theorem yc35_8 : block (columnOK true (flip 35) yv35 ws angular35) 8 1 = true := by decide +kernel
theorem yc35_9 : block (columnOK true (flip 35) yv35 ws angular35) 9 1 = true := by decide +kernel
theorem yc35_10 : block (columnOK true (flip 35) yv35 ws angular35) 10 1 = true := by decide +kernel
theorem yc35_11 : block (columnOK true (flip 35) yv35 ws angular35) 11 1 = true := by decide +kernel
theorem yc35_12 : block (columnOK true (flip 35) yv35 ws angular35) 12 1 = true := by decide +kernel
theorem yc35_13 : block (columnOK true (flip 35) yv35 ws angular35) 13 1 = true := by decide +kernel
theorem yc35_14 : block (columnOK true (flip 35) yv35 ws angular35) 14 1 = true := by decide +kernel
theorem yc35_15 : block (columnOK true (flip 35) yv35 ws angular35) 15 1 = true := by decide +kernel
theorem yc35_16 : block (columnOK true (flip 35) yv35 ws angular35) 16 1 = true := by decide +kernel
theorem yc35_17 : block (columnOK true (flip 35) yv35 ws angular35) 17 1 = true := by decide +kernel
theorem yc35_18 : block (columnOK true (flip 35) yv35 ws angular35) 18 1 = true := by decide +kernel
theorem yc35_19 : block (columnOK true (flip 35) yv35 ws angular35) 19 1 = true := by decide +kernel
theorem yc35_20 : block (columnOK true (flip 35) yv35 ws angular35) 20 1 = true := by decide +kernel
theorem yc35_21 : block (columnOK true (flip 35) yv35 ws angular35) 21 1 = true := by decide +kernel
theorem yc35_22 : block (columnOK true (flip 35) yv35 ws angular35) 22 1 = true := by decide +kernel
theorem yc35_23 : block (columnOK true (flip 35) yv35 ws angular35) 23 1 = true := by decide +kernel
theorem yc35_24 : block (columnOK true (flip 35) yv35 ws angular35) 24 1 = true := by decide +kernel
theorem yc35_25 : block (columnOK true (flip 35) yv35 ws angular35) 25 1 = true := by decide +kernel
theorem yc35_26 : block (columnOK true (flip 35) yv35 ws angular35) 26 1 = true := by decide +kernel
theorem yc35_27 : block (columnOK true (flip 35) yv35 ws angular35) 27 1 = true := by decide +kernel
theorem yc35_28 : block (columnOK true (flip 35) yv35 ws angular35) 28 1 = true := by decide +kernel
theorem yc35_29 : block (columnOK true (flip 35) yv35 ws angular35) 29 1 = true := by decide +kernel
theorem yc35_30 : block (columnOK true (flip 35) yv35 ws angular35) 30 1 = true := by decide +kernel
theorem yc35_31 : block (columnOK true (flip 35) yv35 ws angular35) 31 1 = true := by decide +kernel
theorem yc35_32 : block (columnOK true (flip 35) yv35 ws angular35) 32 1 = true := by decide +kernel
theorem yc35_33 : block (columnOK true (flip 35) yv35 ws angular35) 33 1 = true := by decide +kernel
theorem yc35_34 : block (columnOK true (flip 35) yv35 ws angular35) 34 1 = true := by decide +kernel
theorem yc35_35 : block (columnOK true (flip 35) yv35 ws angular35) 35 1 = true := by decide +kernel
theorem yc35_36 : block (columnOK true (flip 35) yv35 ws angular35) 36 1 = true := by decide +kernel
theorem yc35_37 : block (columnOK true (flip 35) yv35 ws angular35) 37 1 = true := by decide +kernel
theorem yc35_38 : block (columnOK true (flip 35) yv35 ws angular35) 38 1 = true := by decide +kernel
theorem yc35_39 : block (columnOK true (flip 35) yv35 ws angular35) 39 1 = true := by decide +kernel
theorem yc35_40 : block (columnOK true (flip 35) yv35 ws angular35) 40 1 = true := by decide +kernel
theorem yc35_41 : block (columnOK true (flip 35) yv35 ws angular35) 41 1 = true := by decide +kernel
theorem yc35_42 : block (columnOK true (flip 35) yv35 ws angular35) 42 1 = true := by decide +kernel
theorem yc35_43 : block (columnOK true (flip 35) yv35 ws angular35) 43 1 = true := by decide +kernel
theorem yc35_44 : block (columnOK true (flip 35) yv35 ws angular35) 44 1 = true := by decide +kernel
theorem yc35_45 : block (columnOK true (flip 35) yv35 ws angular35) 45 1 = true := by decide +kernel
theorem yc35_46 : block (columnOK true (flip 35) yv35 ws angular35) 46 1 = true := by decide +kernel
theorem yc35_47 : block (columnOK true (flip 35) yv35 ws angular35) 47 1 = true := by decide +kernel
theorem yc35_48 : block (columnOK true (flip 35) yv35 ws angular35) 48 1 = true := by decide +kernel
theorem yc35_49 : block (columnOK true (flip 35) yv35 ws angular35) 49 1 = true := by decide +kernel
theorem yc35_50 : block (columnOK true (flip 35) yv35 ws angular35) 50 1 = true := by decide +kernel
theorem yc35_51 : block (columnOK true (flip 35) yv35 ws angular35) 51 1 = true := by decide +kernel
theorem yc35_52 : block (columnOK true (flip 35) yv35 ws angular35) 52 1 = true := by decide +kernel
theorem yc35_53 : block (columnOK true (flip 35) yv35 ws angular35) 53 1 = true := by decide +kernel
theorem yc35_54 : block (columnOK true (flip 35) yv35 ws angular35) 54 1 = true := by decide +kernel
theorem yc35_55 : block (columnOK true (flip 35) yv35 ws angular35) 55 1 = true := by decide +kernel
theorem yc35_56 : block (columnOK true (flip 35) yv35 ws angular35) 56 1 = true := by decide +kernel
theorem yc35_57 : block (columnOK true (flip 35) yv35 ws angular35) 57 1 = true := by decide +kernel
theorem yc35_58 : block (columnOK true (flip 35) yv35 ws angular35) 58 1 = true := by decide +kernel
theorem yc35_59 : block (columnOK true (flip 35) yv35 ws angular35) 59 1 = true := by decide +kernel
theorem yc35_60 : block (columnOK true (flip 35) yv35 ws angular35) 60 1 = true := by decide +kernel
theorem yc35 : every (columnOK true (flip 35) yv35 ws angular35) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc35_0 yc35_1 rfl rfl) yc35_2 rfl rfl) yc35_3 rfl rfl) yc35_4 rfl rfl) yc35_5 rfl rfl) yc35_6 rfl rfl) yc35_7 rfl rfl) yc35_8 rfl rfl) yc35_9 rfl rfl) yc35_10 rfl rfl) yc35_11 rfl rfl) yc35_12 rfl rfl) yc35_13 rfl rfl) yc35_14 rfl rfl) yc35_15 rfl rfl) yc35_16 rfl rfl) yc35_17 rfl rfl) yc35_18 rfl rfl) yc35_19 rfl rfl) yc35_20 rfl rfl) yc35_21 rfl rfl) yc35_22 rfl rfl) yc35_23 rfl rfl) yc35_24 rfl rfl) yc35_25 rfl rfl) yc35_26 rfl rfl) yc35_27 rfl rfl) yc35_28 rfl rfl) yc35_29 rfl rfl) yc35_30 rfl rfl) yc35_31 rfl rfl) yc35_32 rfl rfl) yc35_33 rfl rfl) yc35_34 rfl rfl) yc35_35 rfl rfl) yc35_36 rfl rfl) yc35_37 rfl rfl) yc35_38 rfl rfl) yc35_39 rfl rfl) yc35_40 rfl rfl) yc35_41 rfl rfl) yc35_42 rfl rfl) yc35_43 rfl rfl) yc35_44 rfl rfl) yc35_45 rfl rfl) yc35_46 rfl rfl) yc35_47 rfl rfl) yc35_48 rfl rfl) yc35_49 rfl rfl) yc35_50 rfl rfl) yc35_51 rfl rfl) yc35_52 rfl rfl) yc35_53 rfl rfl) yc35_54 rfl rfl) yc35_55 rfl rfl) yc35_56 rfl rfl) yc35_57 rfl rfl) yc35_58 rfl rfl) yc35_59 rfl rfl) yc35_60 rfl rfl)
theorem yl35 : link 1026 true (flip 35) (read b35) yv35 ws angular35 = true :=
  linkFull yt35 yc35 (by decide +kernel)
theorem mid35 : intermediateOK angular35 = true := by decide +kernel
theorem yc132_0 : block (columnOK true (flip 132) yv35 ws angular132) 0 1 = true := by decide +kernel
theorem yc132_1 : block (columnOK true (flip 132) yv35 ws angular132) 1 1 = true := by decide +kernel
theorem yc132_2 : block (columnOK true (flip 132) yv35 ws angular132) 2 1 = true := by decide +kernel
theorem yc132_3 : block (columnOK true (flip 132) yv35 ws angular132) 3 1 = true := by decide +kernel
theorem yc132_4 : block (columnOK true (flip 132) yv35 ws angular132) 4 1 = true := by decide +kernel
theorem yc132_5 : block (columnOK true (flip 132) yv35 ws angular132) 5 1 = true := by decide +kernel
theorem yc132_6 : block (columnOK true (flip 132) yv35 ws angular132) 6 1 = true := by decide +kernel
theorem yc132_7 : block (columnOK true (flip 132) yv35 ws angular132) 7 1 = true := by decide +kernel
theorem yc132_8 : block (columnOK true (flip 132) yv35 ws angular132) 8 1 = true := by decide +kernel
theorem yc132_9 : block (columnOK true (flip 132) yv35 ws angular132) 9 1 = true := by decide +kernel
theorem yc132_10 : block (columnOK true (flip 132) yv35 ws angular132) 10 1 = true := by decide +kernel
theorem yc132_11 : block (columnOK true (flip 132) yv35 ws angular132) 11 1 = true := by decide +kernel
theorem yc132_12 : block (columnOK true (flip 132) yv35 ws angular132) 12 1 = true := by decide +kernel
theorem yc132_13 : block (columnOK true (flip 132) yv35 ws angular132) 13 1 = true := by decide +kernel
theorem yc132_14 : block (columnOK true (flip 132) yv35 ws angular132) 14 1 = true := by decide +kernel
theorem yc132_15 : block (columnOK true (flip 132) yv35 ws angular132) 15 1 = true := by decide +kernel
theorem yc132_16 : block (columnOK true (flip 132) yv35 ws angular132) 16 1 = true := by decide +kernel
theorem yc132_17 : block (columnOK true (flip 132) yv35 ws angular132) 17 1 = true := by decide +kernel
theorem yc132_18 : block (columnOK true (flip 132) yv35 ws angular132) 18 1 = true := by decide +kernel
theorem yc132_19 : block (columnOK true (flip 132) yv35 ws angular132) 19 1 = true := by decide +kernel
theorem yc132_20 : block (columnOK true (flip 132) yv35 ws angular132) 20 1 = true := by decide +kernel
theorem yc132_21 : block (columnOK true (flip 132) yv35 ws angular132) 21 1 = true := by decide +kernel
theorem yc132_22 : block (columnOK true (flip 132) yv35 ws angular132) 22 1 = true := by decide +kernel
theorem yc132_23 : block (columnOK true (flip 132) yv35 ws angular132) 23 1 = true := by decide +kernel
theorem yc132_24 : block (columnOK true (flip 132) yv35 ws angular132) 24 1 = true := by decide +kernel
theorem yc132_25 : block (columnOK true (flip 132) yv35 ws angular132) 25 1 = true := by decide +kernel
theorem yc132_26 : block (columnOK true (flip 132) yv35 ws angular132) 26 1 = true := by decide +kernel
theorem yc132_27 : block (columnOK true (flip 132) yv35 ws angular132) 27 1 = true := by decide +kernel
theorem yc132_28 : block (columnOK true (flip 132) yv35 ws angular132) 28 1 = true := by decide +kernel
theorem yc132_29 : block (columnOK true (flip 132) yv35 ws angular132) 29 1 = true := by decide +kernel
theorem yc132_30 : block (columnOK true (flip 132) yv35 ws angular132) 30 1 = true := by decide +kernel
theorem yc132_31 : block (columnOK true (flip 132) yv35 ws angular132) 31 1 = true := by decide +kernel
theorem yc132_32 : block (columnOK true (flip 132) yv35 ws angular132) 32 1 = true := by decide +kernel
theorem yc132_33 : block (columnOK true (flip 132) yv35 ws angular132) 33 1 = true := by decide +kernel
theorem yc132_34 : block (columnOK true (flip 132) yv35 ws angular132) 34 1 = true := by decide +kernel
theorem yc132_35 : block (columnOK true (flip 132) yv35 ws angular132) 35 1 = true := by decide +kernel
theorem yc132_36 : block (columnOK true (flip 132) yv35 ws angular132) 36 1 = true := by decide +kernel
theorem yc132_37 : block (columnOK true (flip 132) yv35 ws angular132) 37 1 = true := by decide +kernel
theorem yc132_38 : block (columnOK true (flip 132) yv35 ws angular132) 38 1 = true := by decide +kernel
theorem yc132_39 : block (columnOK true (flip 132) yv35 ws angular132) 39 1 = true := by decide +kernel
theorem yc132_40 : block (columnOK true (flip 132) yv35 ws angular132) 40 1 = true := by decide +kernel
theorem yc132_41 : block (columnOK true (flip 132) yv35 ws angular132) 41 1 = true := by decide +kernel
theorem yc132_42 : block (columnOK true (flip 132) yv35 ws angular132) 42 1 = true := by decide +kernel
theorem yc132_43 : block (columnOK true (flip 132) yv35 ws angular132) 43 1 = true := by decide +kernel
theorem yc132_44 : block (columnOK true (flip 132) yv35 ws angular132) 44 1 = true := by decide +kernel
theorem yc132_45 : block (columnOK true (flip 132) yv35 ws angular132) 45 1 = true := by decide +kernel
theorem yc132_46 : block (columnOK true (flip 132) yv35 ws angular132) 46 1 = true := by decide +kernel
theorem yc132_47 : block (columnOK true (flip 132) yv35 ws angular132) 47 1 = true := by decide +kernel
theorem yc132_48 : block (columnOK true (flip 132) yv35 ws angular132) 48 1 = true := by decide +kernel
theorem yc132_49 : block (columnOK true (flip 132) yv35 ws angular132) 49 1 = true := by decide +kernel
theorem yc132_50 : block (columnOK true (flip 132) yv35 ws angular132) 50 1 = true := by decide +kernel
theorem yc132_51 : block (columnOK true (flip 132) yv35 ws angular132) 51 1 = true := by decide +kernel
theorem yc132_52 : block (columnOK true (flip 132) yv35 ws angular132) 52 1 = true := by decide +kernel
theorem yc132_53 : block (columnOK true (flip 132) yv35 ws angular132) 53 1 = true := by decide +kernel
theorem yc132_54 : block (columnOK true (flip 132) yv35 ws angular132) 54 1 = true := by decide +kernel
theorem yc132_55 : block (columnOK true (flip 132) yv35 ws angular132) 55 1 = true := by decide +kernel
theorem yc132_56 : block (columnOK true (flip 132) yv35 ws angular132) 56 1 = true := by decide +kernel
theorem yc132_57 : block (columnOK true (flip 132) yv35 ws angular132) 57 1 = true := by decide +kernel
theorem yc132_58 : block (columnOK true (flip 132) yv35 ws angular132) 58 1 = true := by decide +kernel
theorem yc132_59 : block (columnOK true (flip 132) yv35 ws angular132) 59 1 = true := by decide +kernel
theorem yc132_60 : block (columnOK true (flip 132) yv35 ws angular132) 60 1 = true := by decide +kernel
theorem yc132 : every (columnOK true (flip 132) yv35 ws angular132) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc132_0 yc132_1 rfl rfl) yc132_2 rfl rfl) yc132_3 rfl rfl) yc132_4 rfl rfl) yc132_5 rfl rfl) yc132_6 rfl rfl) yc132_7 rfl rfl) yc132_8 rfl rfl) yc132_9 rfl rfl) yc132_10 rfl rfl) yc132_11 rfl rfl) yc132_12 rfl rfl) yc132_13 rfl rfl) yc132_14 rfl rfl) yc132_15 rfl rfl) yc132_16 rfl rfl) yc132_17 rfl rfl) yc132_18 rfl rfl) yc132_19 rfl rfl) yc132_20 rfl rfl) yc132_21 rfl rfl) yc132_22 rfl rfl) yc132_23 rfl rfl) yc132_24 rfl rfl) yc132_25 rfl rfl) yc132_26 rfl rfl) yc132_27 rfl rfl) yc132_28 rfl rfl) yc132_29 rfl rfl) yc132_30 rfl rfl) yc132_31 rfl rfl) yc132_32 rfl rfl) yc132_33 rfl rfl) yc132_34 rfl rfl) yc132_35 rfl rfl) yc132_36 rfl rfl) yc132_37 rfl rfl) yc132_38 rfl rfl) yc132_39 rfl rfl) yc132_40 rfl rfl) yc132_41 rfl rfl) yc132_42 rfl rfl) yc132_43 rfl rfl) yc132_44 rfl rfl) yc132_45 rfl rfl) yc132_46 rfl rfl) yc132_47 rfl rfl) yc132_48 rfl rfl) yc132_49 rfl rfl) yc132_50 rfl rfl) yc132_51 rfl rfl) yc132_52 rfl rfl) yc132_53 rfl rfl) yc132_54 rfl rfl) yc132_55 rfl rfl) yc132_56 rfl rfl) yc132_57 rfl rfl) yc132_58 rfl rfl) yc132_59 rfl rfl) yc132_60 rfl rfl)
theorem yl132 : link 1026 true (flip 132) (read b35) yv35 ws angular132 = true :=
  linkFull yt35 yc132 (by decide +kernel)
theorem mid132 : intermediateOK angular132 = true := by decide +kernel
