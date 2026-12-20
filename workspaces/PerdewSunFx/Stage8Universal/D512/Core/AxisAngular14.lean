import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a14 : Data := yReal 14
def b14 : Data := yImag 14
theorem yr14_0 : block (angChecks 14 a14 b14) 0 34 = true := angBlock_to_block 14 a14 b14 0 34 (by decide +kernel)
theorem yr14_1 : block (angChecks 14 a14 b14) 34 34 = true := angBlock_to_block 14 a14 b14 34 34 (by decide +kernel)
theorem yr14_2 : block (angChecks 14 a14 b14) 68 34 = true := angBlock_to_block 14 a14 b14 68 34 (by decide +kernel)
theorem yr14_3 : block (angChecks 14 a14 b14) 102 34 = true := angBlock_to_block 14 a14 b14 102 34 (by decide +kernel)
theorem yr14_4 : block (angChecks 14 a14 b14) 136 34 = true := angBlock_to_block 14 a14 b14 136 34 (by decide +kernel)
theorem yr14_5 : block (angChecks 14 a14 b14) 170 34 = true := angBlock_to_block 14 a14 b14 170 34 (by decide +kernel)
theorem yr14_6 : block (angChecks 14 a14 b14) 204 34 = true := angBlock_to_block 14 a14 b14 204 34 (by decide +kernel)
theorem yr14_7 : block (angChecks 14 a14 b14) 238 34 = true := angBlock_to_block 14 a14 b14 238 34 (by decide +kernel)
theorem yr14_8 : block (angChecks 14 a14 b14) 272 34 = true := angBlock_to_block 14 a14 b14 272 34 (by decide +kernel)
theorem yr14_9 : block (angChecks 14 a14 b14) 306 34 = true := angBlock_to_block 14 a14 b14 306 34 (by decide +kernel)
theorem yr14_10 : block (angChecks 14 a14 b14) 340 34 = true := angBlock_to_block 14 a14 b14 340 34 (by decide +kernel)
theorem yr14_11 : block (angChecks 14 a14 b14) 374 34 = true := angBlock_to_block 14 a14 b14 374 34 (by decide +kernel)
theorem yr14_12 : block (angChecks 14 a14 b14) 408 34 = true := angBlock_to_block 14 a14 b14 408 34 (by decide +kernel)
theorem yr14_13 : block (angChecks 14 a14 b14) 442 34 = true := angBlock_to_block 14 a14 b14 442 34 (by decide +kernel)
theorem yr14_14 : block (angChecks 14 a14 b14) 476 34 = true := angBlock_to_block 14 a14 b14 476 34 (by decide +kernel)
theorem yr14_15 : block (angChecks 14 a14 b14) 510 34 = true := angBlock_to_block 14 a14 b14 510 34 (by decide +kernel)
theorem yr14_16 : block (angChecks 14 a14 b14) 544 34 = true := angBlock_to_block 14 a14 b14 544 34 (by decide +kernel)
theorem yr14_17 : block (angChecks 14 a14 b14) 578 34 = true := angBlock_to_block 14 a14 b14 578 34 (by decide +kernel)
theorem yr14_18 : block (angChecks 14 a14 b14) 612 34 = true := angBlock_to_block 14 a14 b14 612 34 (by decide +kernel)
theorem yr14_19 : block (angChecks 14 a14 b14) 646 34 = true := angBlock_to_block 14 a14 b14 646 34 (by decide +kernel)
theorem yr14_20 : block (angChecks 14 a14 b14) 680 34 = true := angBlock_to_block 14 a14 b14 680 34 (by decide +kernel)
theorem yr14_21 : block (angChecks 14 a14 b14) 714 34 = true := angBlock_to_block 14 a14 b14 714 34 (by decide +kernel)
theorem yr14_22 : block (angChecks 14 a14 b14) 748 34 = true := angBlock_to_block 14 a14 b14 748 34 (by decide +kernel)
theorem yr14_23 : block (angChecks 14 a14 b14) 782 34 = true := angBlock_to_block 14 a14 b14 782 34 (by decide +kernel)
theorem yr14_24 : block (angChecks 14 a14 b14) 816 34 = true := angBlock_to_block 14 a14 b14 816 34 (by decide +kernel)
theorem yr14_25 : block (angChecks 14 a14 b14) 850 34 = true := angBlock_to_block 14 a14 b14 850 34 (by decide +kernel)
theorem yr14_26 : block (angChecks 14 a14 b14) 884 34 = true := angBlock_to_block 14 a14 b14 884 34 (by decide +kernel)
theorem yr14_27 : block (angChecks 14 a14 b14) 918 34 = true := angBlock_to_block 14 a14 b14 918 34 (by decide +kernel)
theorem yr14_28 : block (angChecks 14 a14 b14) 952 34 = true := angBlock_to_block 14 a14 b14 952 34 (by decide +kernel)
theorem yr14_29 : block (angChecks 14 a14 b14) 986 34 = true := angBlock_to_block 14 a14 b14 986 34 (by decide +kernel)
theorem yr14_30 : block (angChecks 14 a14 b14) 1020 6 = true := angBlock_to_block 14 a14 b14 1020 6 (by decide +kernel)
theorem yr14 : angularOK (ycell 14) (read a14) (read b14) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr14_0 yr14_1 rfl rfl) yr14_2 rfl rfl) yr14_3 rfl rfl) yr14_4 rfl rfl) yr14_5 rfl rfl) yr14_6 rfl rfl) yr14_7 rfl rfl) yr14_8 rfl rfl) yr14_9 rfl rfl) yr14_10 rfl rfl) yr14_11 rfl rfl) yr14_12 rfl rfl) yr14_13 rfl rfl) yr14_14 rfl rfl) yr14_15 rfl rfl) yr14_16 rfl rfl) yr14_17 rfl rfl) yr14_18 rfl rfl) yr14_19 rfl rfl) yr14_20 rfl rfl) yr14_21 rfl rfl) yr14_22 rfl rfl) yr14_23 rfl rfl) yr14_24 rfl rfl) yr14_25 rfl rfl) yr14_26 rfl rfl) yr14_27 rfl rfl) yr14_28 rfl rfl) yr14_29 rfl rfl) yr14_30 rfl rfl) (by decide +kernel)

def yv14 : PackedRows := yPacked 14
theorem yt14_0 : block (taylorOK (read b14) yv14) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 0 65 (by decide +kernel)
theorem yt14_1 : block (taylorOK (read b14) yv14) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 65 65 (by decide +kernel)
theorem yt14_2 : block (taylorOK (read b14) yv14) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 130 65 (by decide +kernel)
theorem yt14_3 : block (taylorOK (read b14) yv14) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 195 65 (by decide +kernel)
theorem yt14_4 : block (taylorOK (read b14) yv14) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 260 65 (by decide +kernel)
theorem yt14_5 : block (taylorOK (read b14) yv14) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 325 65 (by decide +kernel)
theorem yt14_6 : block (taylorOK (read b14) yv14) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 390 65 (by decide +kernel)
theorem yt14_7 : block (taylorOK (read b14) yv14) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 455 65 (by decide +kernel)
theorem yt14_8 : block (taylorOK (read b14) yv14) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 520 65 (by decide +kernel)
theorem yt14_9 : block (taylorOK (read b14) yv14) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 585 65 (by decide +kernel)
theorem yt14_10 : block (taylorOK (read b14) yv14) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 650 65 (by decide +kernel)
theorem yt14_11 : block (taylorOK (read b14) yv14) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 715 65 (by decide +kernel)
theorem yt14_12 : block (taylorOK (read b14) yv14) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 780 65 (by decide +kernel)
theorem yt14_13 : block (taylorOK (read b14) yv14) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 845 65 (by decide +kernel)
theorem yt14_14 : block (taylorOK (read b14) yv14) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 910 65 (by decide +kernel)
theorem yt14_15 : block (taylorOK (read b14) yv14) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b14 yv14 975 51 (by decide +kernel)
theorem yt14 : every (taylorOK (read b14) yv14) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt14_0 yt14_1 rfl rfl) yt14_2 rfl rfl) yt14_3 rfl rfl) yt14_4 rfl rfl) yt14_5 rfl rfl) yt14_6 rfl rfl) yt14_7 rfl rfl) yt14_8 rfl rfl) yt14_9 rfl rfl) yt14_10 rfl rfl) yt14_11 rfl rfl) yt14_12 rfl rfl) yt14_13 rfl rfl) yt14_14 rfl rfl) yt14_15 rfl rfl)
theorem yc14_0 : block (columnOK true (flip 14) yv14 ws angular14) 0 1 = true := by decide +kernel
theorem yc14_1 : block (columnOK true (flip 14) yv14 ws angular14) 1 1 = true := by decide +kernel
theorem yc14_2 : block (columnOK true (flip 14) yv14 ws angular14) 2 1 = true := by decide +kernel
theorem yc14_3 : block (columnOK true (flip 14) yv14 ws angular14) 3 1 = true := by decide +kernel
theorem yc14_4 : block (columnOK true (flip 14) yv14 ws angular14) 4 1 = true := by decide +kernel
theorem yc14_5 : block (columnOK true (flip 14) yv14 ws angular14) 5 1 = true := by decide +kernel
theorem yc14_6 : block (columnOK true (flip 14) yv14 ws angular14) 6 1 = true := by decide +kernel
theorem yc14_7 : block (columnOK true (flip 14) yv14 ws angular14) 7 1 = true := by decide +kernel
theorem yc14_8 : block (columnOK true (flip 14) yv14 ws angular14) 8 1 = true := by decide +kernel
theorem yc14_9 : block (columnOK true (flip 14) yv14 ws angular14) 9 1 = true := by decide +kernel
theorem yc14_10 : block (columnOK true (flip 14) yv14 ws angular14) 10 1 = true := by decide +kernel
theorem yc14_11 : block (columnOK true (flip 14) yv14 ws angular14) 11 1 = true := by decide +kernel
theorem yc14_12 : block (columnOK true (flip 14) yv14 ws angular14) 12 1 = true := by decide +kernel
theorem yc14_13 : block (columnOK true (flip 14) yv14 ws angular14) 13 1 = true := by decide +kernel
theorem yc14_14 : block (columnOK true (flip 14) yv14 ws angular14) 14 1 = true := by decide +kernel
theorem yc14_15 : block (columnOK true (flip 14) yv14 ws angular14) 15 1 = true := by decide +kernel
theorem yc14_16 : block (columnOK true (flip 14) yv14 ws angular14) 16 1 = true := by decide +kernel
theorem yc14_17 : block (columnOK true (flip 14) yv14 ws angular14) 17 1 = true := by decide +kernel
theorem yc14_18 : block (columnOK true (flip 14) yv14 ws angular14) 18 1 = true := by decide +kernel
theorem yc14_19 : block (columnOK true (flip 14) yv14 ws angular14) 19 1 = true := by decide +kernel
theorem yc14_20 : block (columnOK true (flip 14) yv14 ws angular14) 20 1 = true := by decide +kernel
theorem yc14_21 : block (columnOK true (flip 14) yv14 ws angular14) 21 1 = true := by decide +kernel
theorem yc14_22 : block (columnOK true (flip 14) yv14 ws angular14) 22 1 = true := by decide +kernel
theorem yc14_23 : block (columnOK true (flip 14) yv14 ws angular14) 23 1 = true := by decide +kernel
theorem yc14_24 : block (columnOK true (flip 14) yv14 ws angular14) 24 1 = true := by decide +kernel
theorem yc14_25 : block (columnOK true (flip 14) yv14 ws angular14) 25 1 = true := by decide +kernel
theorem yc14_26 : block (columnOK true (flip 14) yv14 ws angular14) 26 1 = true := by decide +kernel
theorem yc14_27 : block (columnOK true (flip 14) yv14 ws angular14) 27 1 = true := by decide +kernel
theorem yc14_28 : block (columnOK true (flip 14) yv14 ws angular14) 28 1 = true := by decide +kernel
theorem yc14_29 : block (columnOK true (flip 14) yv14 ws angular14) 29 1 = true := by decide +kernel
theorem yc14_30 : block (columnOK true (flip 14) yv14 ws angular14) 30 1 = true := by decide +kernel
theorem yc14_31 : block (columnOK true (flip 14) yv14 ws angular14) 31 1 = true := by decide +kernel
theorem yc14_32 : block (columnOK true (flip 14) yv14 ws angular14) 32 1 = true := by decide +kernel
theorem yc14_33 : block (columnOK true (flip 14) yv14 ws angular14) 33 1 = true := by decide +kernel
theorem yc14_34 : block (columnOK true (flip 14) yv14 ws angular14) 34 1 = true := by decide +kernel
theorem yc14_35 : block (columnOK true (flip 14) yv14 ws angular14) 35 1 = true := by decide +kernel
theorem yc14_36 : block (columnOK true (flip 14) yv14 ws angular14) 36 1 = true := by decide +kernel
theorem yc14_37 : block (columnOK true (flip 14) yv14 ws angular14) 37 1 = true := by decide +kernel
theorem yc14_38 : block (columnOK true (flip 14) yv14 ws angular14) 38 1 = true := by decide +kernel
theorem yc14_39 : block (columnOK true (flip 14) yv14 ws angular14) 39 1 = true := by decide +kernel
theorem yc14_40 : block (columnOK true (flip 14) yv14 ws angular14) 40 1 = true := by decide +kernel
theorem yc14_41 : block (columnOK true (flip 14) yv14 ws angular14) 41 1 = true := by decide +kernel
theorem yc14_42 : block (columnOK true (flip 14) yv14 ws angular14) 42 1 = true := by decide +kernel
theorem yc14_43 : block (columnOK true (flip 14) yv14 ws angular14) 43 1 = true := by decide +kernel
theorem yc14_44 : block (columnOK true (flip 14) yv14 ws angular14) 44 1 = true := by decide +kernel
theorem yc14_45 : block (columnOK true (flip 14) yv14 ws angular14) 45 1 = true := by decide +kernel
theorem yc14_46 : block (columnOK true (flip 14) yv14 ws angular14) 46 1 = true := by decide +kernel
theorem yc14_47 : block (columnOK true (flip 14) yv14 ws angular14) 47 1 = true := by decide +kernel
theorem yc14_48 : block (columnOK true (flip 14) yv14 ws angular14) 48 1 = true := by decide +kernel
theorem yc14_49 : block (columnOK true (flip 14) yv14 ws angular14) 49 1 = true := by decide +kernel
theorem yc14_50 : block (columnOK true (flip 14) yv14 ws angular14) 50 1 = true := by decide +kernel
theorem yc14_51 : block (columnOK true (flip 14) yv14 ws angular14) 51 1 = true := by decide +kernel
theorem yc14_52 : block (columnOK true (flip 14) yv14 ws angular14) 52 1 = true := by decide +kernel
theorem yc14_53 : block (columnOK true (flip 14) yv14 ws angular14) 53 1 = true := by decide +kernel
theorem yc14_54 : block (columnOK true (flip 14) yv14 ws angular14) 54 1 = true := by decide +kernel
theorem yc14_55 : block (columnOK true (flip 14) yv14 ws angular14) 55 1 = true := by decide +kernel
theorem yc14_56 : block (columnOK true (flip 14) yv14 ws angular14) 56 1 = true := by decide +kernel
theorem yc14_57 : block (columnOK true (flip 14) yv14 ws angular14) 57 1 = true := by decide +kernel
theorem yc14_58 : block (columnOK true (flip 14) yv14 ws angular14) 58 1 = true := by decide +kernel
theorem yc14_59 : block (columnOK true (flip 14) yv14 ws angular14) 59 1 = true := by decide +kernel
theorem yc14_60 : block (columnOK true (flip 14) yv14 ws angular14) 60 1 = true := by decide +kernel
theorem yc14 : every (columnOK true (flip 14) yv14 ws angular14) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc14_0 yc14_1 rfl rfl) yc14_2 rfl rfl) yc14_3 rfl rfl) yc14_4 rfl rfl) yc14_5 rfl rfl) yc14_6 rfl rfl) yc14_7 rfl rfl) yc14_8 rfl rfl) yc14_9 rfl rfl) yc14_10 rfl rfl) yc14_11 rfl rfl) yc14_12 rfl rfl) yc14_13 rfl rfl) yc14_14 rfl rfl) yc14_15 rfl rfl) yc14_16 rfl rfl) yc14_17 rfl rfl) yc14_18 rfl rfl) yc14_19 rfl rfl) yc14_20 rfl rfl) yc14_21 rfl rfl) yc14_22 rfl rfl) yc14_23 rfl rfl) yc14_24 rfl rfl) yc14_25 rfl rfl) yc14_26 rfl rfl) yc14_27 rfl rfl) yc14_28 rfl rfl) yc14_29 rfl rfl) yc14_30 rfl rfl) yc14_31 rfl rfl) yc14_32 rfl rfl) yc14_33 rfl rfl) yc14_34 rfl rfl) yc14_35 rfl rfl) yc14_36 rfl rfl) yc14_37 rfl rfl) yc14_38 rfl rfl) yc14_39 rfl rfl) yc14_40 rfl rfl) yc14_41 rfl rfl) yc14_42 rfl rfl) yc14_43 rfl rfl) yc14_44 rfl rfl) yc14_45 rfl rfl) yc14_46 rfl rfl) yc14_47 rfl rfl) yc14_48 rfl rfl) yc14_49 rfl rfl) yc14_50 rfl rfl) yc14_51 rfl rfl) yc14_52 rfl rfl) yc14_53 rfl rfl) yc14_54 rfl rfl) yc14_55 rfl rfl) yc14_56 rfl rfl) yc14_57 rfl rfl) yc14_58 rfl rfl) yc14_59 rfl rfl) yc14_60 rfl rfl)
theorem yl14 : link 1026 true (flip 14) (read b14) yv14 ws angular14 = true :=
  linkFull yt14 yc14 (by decide +kernel)
theorem mid14 : intermediateOK angular14 = true := by decide +kernel
theorem yc111_0 : block (columnOK true (flip 111) yv14 ws angular111) 0 1 = true := by decide +kernel
theorem yc111_1 : block (columnOK true (flip 111) yv14 ws angular111) 1 1 = true := by decide +kernel
theorem yc111_2 : block (columnOK true (flip 111) yv14 ws angular111) 2 1 = true := by decide +kernel
theorem yc111_3 : block (columnOK true (flip 111) yv14 ws angular111) 3 1 = true := by decide +kernel
theorem yc111_4 : block (columnOK true (flip 111) yv14 ws angular111) 4 1 = true := by decide +kernel
theorem yc111_5 : block (columnOK true (flip 111) yv14 ws angular111) 5 1 = true := by decide +kernel
theorem yc111_6 : block (columnOK true (flip 111) yv14 ws angular111) 6 1 = true := by decide +kernel
theorem yc111_7 : block (columnOK true (flip 111) yv14 ws angular111) 7 1 = true := by decide +kernel
theorem yc111_8 : block (columnOK true (flip 111) yv14 ws angular111) 8 1 = true := by decide +kernel
theorem yc111_9 : block (columnOK true (flip 111) yv14 ws angular111) 9 1 = true := by decide +kernel
theorem yc111_10 : block (columnOK true (flip 111) yv14 ws angular111) 10 1 = true := by decide +kernel
theorem yc111_11 : block (columnOK true (flip 111) yv14 ws angular111) 11 1 = true := by decide +kernel
theorem yc111_12 : block (columnOK true (flip 111) yv14 ws angular111) 12 1 = true := by decide +kernel
theorem yc111_13 : block (columnOK true (flip 111) yv14 ws angular111) 13 1 = true := by decide +kernel
theorem yc111_14 : block (columnOK true (flip 111) yv14 ws angular111) 14 1 = true := by decide +kernel
theorem yc111_15 : block (columnOK true (flip 111) yv14 ws angular111) 15 1 = true := by decide +kernel
theorem yc111_16 : block (columnOK true (flip 111) yv14 ws angular111) 16 1 = true := by decide +kernel
theorem yc111_17 : block (columnOK true (flip 111) yv14 ws angular111) 17 1 = true := by decide +kernel
theorem yc111_18 : block (columnOK true (flip 111) yv14 ws angular111) 18 1 = true := by decide +kernel
theorem yc111_19 : block (columnOK true (flip 111) yv14 ws angular111) 19 1 = true := by decide +kernel
theorem yc111_20 : block (columnOK true (flip 111) yv14 ws angular111) 20 1 = true := by decide +kernel
theorem yc111_21 : block (columnOK true (flip 111) yv14 ws angular111) 21 1 = true := by decide +kernel
theorem yc111_22 : block (columnOK true (flip 111) yv14 ws angular111) 22 1 = true := by decide +kernel
theorem yc111_23 : block (columnOK true (flip 111) yv14 ws angular111) 23 1 = true := by decide +kernel
theorem yc111_24 : block (columnOK true (flip 111) yv14 ws angular111) 24 1 = true := by decide +kernel
theorem yc111_25 : block (columnOK true (flip 111) yv14 ws angular111) 25 1 = true := by decide +kernel
theorem yc111_26 : block (columnOK true (flip 111) yv14 ws angular111) 26 1 = true := by decide +kernel
theorem yc111_27 : block (columnOK true (flip 111) yv14 ws angular111) 27 1 = true := by decide +kernel
theorem yc111_28 : block (columnOK true (flip 111) yv14 ws angular111) 28 1 = true := by decide +kernel
theorem yc111_29 : block (columnOK true (flip 111) yv14 ws angular111) 29 1 = true := by decide +kernel
theorem yc111_30 : block (columnOK true (flip 111) yv14 ws angular111) 30 1 = true := by decide +kernel
theorem yc111_31 : block (columnOK true (flip 111) yv14 ws angular111) 31 1 = true := by decide +kernel
theorem yc111_32 : block (columnOK true (flip 111) yv14 ws angular111) 32 1 = true := by decide +kernel
theorem yc111_33 : block (columnOK true (flip 111) yv14 ws angular111) 33 1 = true := by decide +kernel
theorem yc111_34 : block (columnOK true (flip 111) yv14 ws angular111) 34 1 = true := by decide +kernel
theorem yc111_35 : block (columnOK true (flip 111) yv14 ws angular111) 35 1 = true := by decide +kernel
theorem yc111_36 : block (columnOK true (flip 111) yv14 ws angular111) 36 1 = true := by decide +kernel
theorem yc111_37 : block (columnOK true (flip 111) yv14 ws angular111) 37 1 = true := by decide +kernel
theorem yc111_38 : block (columnOK true (flip 111) yv14 ws angular111) 38 1 = true := by decide +kernel
theorem yc111_39 : block (columnOK true (flip 111) yv14 ws angular111) 39 1 = true := by decide +kernel
theorem yc111_40 : block (columnOK true (flip 111) yv14 ws angular111) 40 1 = true := by decide +kernel
theorem yc111_41 : block (columnOK true (flip 111) yv14 ws angular111) 41 1 = true := by decide +kernel
theorem yc111_42 : block (columnOK true (flip 111) yv14 ws angular111) 42 1 = true := by decide +kernel
theorem yc111_43 : block (columnOK true (flip 111) yv14 ws angular111) 43 1 = true := by decide +kernel
theorem yc111_44 : block (columnOK true (flip 111) yv14 ws angular111) 44 1 = true := by decide +kernel
theorem yc111_45 : block (columnOK true (flip 111) yv14 ws angular111) 45 1 = true := by decide +kernel
theorem yc111_46 : block (columnOK true (flip 111) yv14 ws angular111) 46 1 = true := by decide +kernel
theorem yc111_47 : block (columnOK true (flip 111) yv14 ws angular111) 47 1 = true := by decide +kernel
theorem yc111_48 : block (columnOK true (flip 111) yv14 ws angular111) 48 1 = true := by decide +kernel
theorem yc111_49 : block (columnOK true (flip 111) yv14 ws angular111) 49 1 = true := by decide +kernel
theorem yc111_50 : block (columnOK true (flip 111) yv14 ws angular111) 50 1 = true := by decide +kernel
theorem yc111_51 : block (columnOK true (flip 111) yv14 ws angular111) 51 1 = true := by decide +kernel
theorem yc111_52 : block (columnOK true (flip 111) yv14 ws angular111) 52 1 = true := by decide +kernel
theorem yc111_53 : block (columnOK true (flip 111) yv14 ws angular111) 53 1 = true := by decide +kernel
theorem yc111_54 : block (columnOK true (flip 111) yv14 ws angular111) 54 1 = true := by decide +kernel
theorem yc111_55 : block (columnOK true (flip 111) yv14 ws angular111) 55 1 = true := by decide +kernel
theorem yc111_56 : block (columnOK true (flip 111) yv14 ws angular111) 56 1 = true := by decide +kernel
theorem yc111_57 : block (columnOK true (flip 111) yv14 ws angular111) 57 1 = true := by decide +kernel
theorem yc111_58 : block (columnOK true (flip 111) yv14 ws angular111) 58 1 = true := by decide +kernel
theorem yc111_59 : block (columnOK true (flip 111) yv14 ws angular111) 59 1 = true := by decide +kernel
theorem yc111_60 : block (columnOK true (flip 111) yv14 ws angular111) 60 1 = true := by decide +kernel
theorem yc111 : every (columnOK true (flip 111) yv14 ws angular111) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc111_0 yc111_1 rfl rfl) yc111_2 rfl rfl) yc111_3 rfl rfl) yc111_4 rfl rfl) yc111_5 rfl rfl) yc111_6 rfl rfl) yc111_7 rfl rfl) yc111_8 rfl rfl) yc111_9 rfl rfl) yc111_10 rfl rfl) yc111_11 rfl rfl) yc111_12 rfl rfl) yc111_13 rfl rfl) yc111_14 rfl rfl) yc111_15 rfl rfl) yc111_16 rfl rfl) yc111_17 rfl rfl) yc111_18 rfl rfl) yc111_19 rfl rfl) yc111_20 rfl rfl) yc111_21 rfl rfl) yc111_22 rfl rfl) yc111_23 rfl rfl) yc111_24 rfl rfl) yc111_25 rfl rfl) yc111_26 rfl rfl) yc111_27 rfl rfl) yc111_28 rfl rfl) yc111_29 rfl rfl) yc111_30 rfl rfl) yc111_31 rfl rfl) yc111_32 rfl rfl) yc111_33 rfl rfl) yc111_34 rfl rfl) yc111_35 rfl rfl) yc111_36 rfl rfl) yc111_37 rfl rfl) yc111_38 rfl rfl) yc111_39 rfl rfl) yc111_40 rfl rfl) yc111_41 rfl rfl) yc111_42 rfl rfl) yc111_43 rfl rfl) yc111_44 rfl rfl) yc111_45 rfl rfl) yc111_46 rfl rfl) yc111_47 rfl rfl) yc111_48 rfl rfl) yc111_49 rfl rfl) yc111_50 rfl rfl) yc111_51 rfl rfl) yc111_52 rfl rfl) yc111_53 rfl rfl) yc111_54 rfl rfl) yc111_55 rfl rfl) yc111_56 rfl rfl) yc111_57 rfl rfl) yc111_58 rfl rfl) yc111_59 rfl rfl) yc111_60 rfl rfl)
theorem yl111 : link 1026 true (flip 111) (read b14) yv14 ws angular111 = true :=
  linkFull yt14 yc111 (by decide +kernel)
theorem mid111 : intermediateOK angular111 = true := by decide +kernel
