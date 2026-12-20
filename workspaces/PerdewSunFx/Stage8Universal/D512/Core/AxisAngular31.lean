import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a31 : Data := yReal 31
def b31 : Data := yImag 31
theorem yr31_0 : block (angChecks 31 a31 b31) 0 34 = true := angBlock_to_block 31 a31 b31 0 34 (by decide +kernel)
theorem yr31_1 : block (angChecks 31 a31 b31) 34 34 = true := angBlock_to_block 31 a31 b31 34 34 (by decide +kernel)
theorem yr31_2 : block (angChecks 31 a31 b31) 68 34 = true := angBlock_to_block 31 a31 b31 68 34 (by decide +kernel)
theorem yr31_3 : block (angChecks 31 a31 b31) 102 34 = true := angBlock_to_block 31 a31 b31 102 34 (by decide +kernel)
theorem yr31_4 : block (angChecks 31 a31 b31) 136 34 = true := angBlock_to_block 31 a31 b31 136 34 (by decide +kernel)
theorem yr31_5 : block (angChecks 31 a31 b31) 170 34 = true := angBlock_to_block 31 a31 b31 170 34 (by decide +kernel)
theorem yr31_6 : block (angChecks 31 a31 b31) 204 34 = true := angBlock_to_block 31 a31 b31 204 34 (by decide +kernel)
theorem yr31_7 : block (angChecks 31 a31 b31) 238 34 = true := angBlock_to_block 31 a31 b31 238 34 (by decide +kernel)
theorem yr31_8 : block (angChecks 31 a31 b31) 272 34 = true := angBlock_to_block 31 a31 b31 272 34 (by decide +kernel)
theorem yr31_9 : block (angChecks 31 a31 b31) 306 34 = true := angBlock_to_block 31 a31 b31 306 34 (by decide +kernel)
theorem yr31_10 : block (angChecks 31 a31 b31) 340 34 = true := angBlock_to_block 31 a31 b31 340 34 (by decide +kernel)
theorem yr31_11 : block (angChecks 31 a31 b31) 374 34 = true := angBlock_to_block 31 a31 b31 374 34 (by decide +kernel)
theorem yr31_12 : block (angChecks 31 a31 b31) 408 34 = true := angBlock_to_block 31 a31 b31 408 34 (by decide +kernel)
theorem yr31_13 : block (angChecks 31 a31 b31) 442 34 = true := angBlock_to_block 31 a31 b31 442 34 (by decide +kernel)
theorem yr31_14 : block (angChecks 31 a31 b31) 476 34 = true := angBlock_to_block 31 a31 b31 476 34 (by decide +kernel)
theorem yr31_15 : block (angChecks 31 a31 b31) 510 34 = true := angBlock_to_block 31 a31 b31 510 34 (by decide +kernel)
theorem yr31_16 : block (angChecks 31 a31 b31) 544 34 = true := angBlock_to_block 31 a31 b31 544 34 (by decide +kernel)
theorem yr31_17 : block (angChecks 31 a31 b31) 578 34 = true := angBlock_to_block 31 a31 b31 578 34 (by decide +kernel)
theorem yr31_18 : block (angChecks 31 a31 b31) 612 34 = true := angBlock_to_block 31 a31 b31 612 34 (by decide +kernel)
theorem yr31_19 : block (angChecks 31 a31 b31) 646 34 = true := angBlock_to_block 31 a31 b31 646 34 (by decide +kernel)
theorem yr31_20 : block (angChecks 31 a31 b31) 680 34 = true := angBlock_to_block 31 a31 b31 680 34 (by decide +kernel)
theorem yr31_21 : block (angChecks 31 a31 b31) 714 34 = true := angBlock_to_block 31 a31 b31 714 34 (by decide +kernel)
theorem yr31_22 : block (angChecks 31 a31 b31) 748 34 = true := angBlock_to_block 31 a31 b31 748 34 (by decide +kernel)
theorem yr31_23 : block (angChecks 31 a31 b31) 782 34 = true := angBlock_to_block 31 a31 b31 782 34 (by decide +kernel)
theorem yr31_24 : block (angChecks 31 a31 b31) 816 34 = true := angBlock_to_block 31 a31 b31 816 34 (by decide +kernel)
theorem yr31_25 : block (angChecks 31 a31 b31) 850 34 = true := angBlock_to_block 31 a31 b31 850 34 (by decide +kernel)
theorem yr31_26 : block (angChecks 31 a31 b31) 884 34 = true := angBlock_to_block 31 a31 b31 884 34 (by decide +kernel)
theorem yr31_27 : block (angChecks 31 a31 b31) 918 34 = true := angBlock_to_block 31 a31 b31 918 34 (by decide +kernel)
theorem yr31_28 : block (angChecks 31 a31 b31) 952 34 = true := angBlock_to_block 31 a31 b31 952 34 (by decide +kernel)
theorem yr31_29 : block (angChecks 31 a31 b31) 986 34 = true := angBlock_to_block 31 a31 b31 986 34 (by decide +kernel)
theorem yr31_30 : block (angChecks 31 a31 b31) 1020 6 = true := angBlock_to_block 31 a31 b31 1020 6 (by decide +kernel)
theorem yr31 : angularOK (ycell 31) (read a31) (read b31) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr31_0 yr31_1 rfl rfl) yr31_2 rfl rfl) yr31_3 rfl rfl) yr31_4 rfl rfl) yr31_5 rfl rfl) yr31_6 rfl rfl) yr31_7 rfl rfl) yr31_8 rfl rfl) yr31_9 rfl rfl) yr31_10 rfl rfl) yr31_11 rfl rfl) yr31_12 rfl rfl) yr31_13 rfl rfl) yr31_14 rfl rfl) yr31_15 rfl rfl) yr31_16 rfl rfl) yr31_17 rfl rfl) yr31_18 rfl rfl) yr31_19 rfl rfl) yr31_20 rfl rfl) yr31_21 rfl rfl) yr31_22 rfl rfl) yr31_23 rfl rfl) yr31_24 rfl rfl) yr31_25 rfl rfl) yr31_26 rfl rfl) yr31_27 rfl rfl) yr31_28 rfl rfl) yr31_29 rfl rfl) yr31_30 rfl rfl) (by decide +kernel)

def yv31 : PackedRows := yPacked 31
theorem yt31_0 : block (taylorOK (read b31) yv31) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 0 65 (by decide +kernel)
theorem yt31_1 : block (taylorOK (read b31) yv31) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 65 65 (by decide +kernel)
theorem yt31_2 : block (taylorOK (read b31) yv31) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 130 65 (by decide +kernel)
theorem yt31_3 : block (taylorOK (read b31) yv31) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 195 65 (by decide +kernel)
theorem yt31_4 : block (taylorOK (read b31) yv31) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 260 65 (by decide +kernel)
theorem yt31_5 : block (taylorOK (read b31) yv31) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 325 65 (by decide +kernel)
theorem yt31_6 : block (taylorOK (read b31) yv31) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 390 65 (by decide +kernel)
theorem yt31_7 : block (taylorOK (read b31) yv31) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 455 65 (by decide +kernel)
theorem yt31_8 : block (taylorOK (read b31) yv31) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 520 65 (by decide +kernel)
theorem yt31_9 : block (taylorOK (read b31) yv31) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 585 65 (by decide +kernel)
theorem yt31_10 : block (taylorOK (read b31) yv31) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 650 65 (by decide +kernel)
theorem yt31_11 : block (taylorOK (read b31) yv31) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 715 65 (by decide +kernel)
theorem yt31_12 : block (taylorOK (read b31) yv31) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 780 65 (by decide +kernel)
theorem yt31_13 : block (taylorOK (read b31) yv31) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 845 65 (by decide +kernel)
theorem yt31_14 : block (taylorOK (read b31) yv31) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 910 65 (by decide +kernel)
theorem yt31_15 : block (taylorOK (read b31) yv31) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b31 yv31 975 51 (by decide +kernel)
theorem yt31 : every (taylorOK (read b31) yv31) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt31_0 yt31_1 rfl rfl) yt31_2 rfl rfl) yt31_3 rfl rfl) yt31_4 rfl rfl) yt31_5 rfl rfl) yt31_6 rfl rfl) yt31_7 rfl rfl) yt31_8 rfl rfl) yt31_9 rfl rfl) yt31_10 rfl rfl) yt31_11 rfl rfl) yt31_12 rfl rfl) yt31_13 rfl rfl) yt31_14 rfl rfl) yt31_15 rfl rfl)
theorem yc31_0 : block (columnOK true (flip 31) yv31 ws angular31) 0 1 = true := by decide +kernel
theorem yc31_1 : block (columnOK true (flip 31) yv31 ws angular31) 1 1 = true := by decide +kernel
theorem yc31_2 : block (columnOK true (flip 31) yv31 ws angular31) 2 1 = true := by decide +kernel
theorem yc31_3 : block (columnOK true (flip 31) yv31 ws angular31) 3 1 = true := by decide +kernel
theorem yc31_4 : block (columnOK true (flip 31) yv31 ws angular31) 4 1 = true := by decide +kernel
theorem yc31_5 : block (columnOK true (flip 31) yv31 ws angular31) 5 1 = true := by decide +kernel
theorem yc31_6 : block (columnOK true (flip 31) yv31 ws angular31) 6 1 = true := by decide +kernel
theorem yc31_7 : block (columnOK true (flip 31) yv31 ws angular31) 7 1 = true := by decide +kernel
theorem yc31_8 : block (columnOK true (flip 31) yv31 ws angular31) 8 1 = true := by decide +kernel
theorem yc31_9 : block (columnOK true (flip 31) yv31 ws angular31) 9 1 = true := by decide +kernel
theorem yc31_10 : block (columnOK true (flip 31) yv31 ws angular31) 10 1 = true := by decide +kernel
theorem yc31_11 : block (columnOK true (flip 31) yv31 ws angular31) 11 1 = true := by decide +kernel
theorem yc31_12 : block (columnOK true (flip 31) yv31 ws angular31) 12 1 = true := by decide +kernel
theorem yc31_13 : block (columnOK true (flip 31) yv31 ws angular31) 13 1 = true := by decide +kernel
theorem yc31_14 : block (columnOK true (flip 31) yv31 ws angular31) 14 1 = true := by decide +kernel
theorem yc31_15 : block (columnOK true (flip 31) yv31 ws angular31) 15 1 = true := by decide +kernel
theorem yc31_16 : block (columnOK true (flip 31) yv31 ws angular31) 16 1 = true := by decide +kernel
theorem yc31_17 : block (columnOK true (flip 31) yv31 ws angular31) 17 1 = true := by decide +kernel
theorem yc31_18 : block (columnOK true (flip 31) yv31 ws angular31) 18 1 = true := by decide +kernel
theorem yc31_19 : block (columnOK true (flip 31) yv31 ws angular31) 19 1 = true := by decide +kernel
theorem yc31_20 : block (columnOK true (flip 31) yv31 ws angular31) 20 1 = true := by decide +kernel
theorem yc31_21 : block (columnOK true (flip 31) yv31 ws angular31) 21 1 = true := by decide +kernel
theorem yc31_22 : block (columnOK true (flip 31) yv31 ws angular31) 22 1 = true := by decide +kernel
theorem yc31_23 : block (columnOK true (flip 31) yv31 ws angular31) 23 1 = true := by decide +kernel
theorem yc31_24 : block (columnOK true (flip 31) yv31 ws angular31) 24 1 = true := by decide +kernel
theorem yc31_25 : block (columnOK true (flip 31) yv31 ws angular31) 25 1 = true := by decide +kernel
theorem yc31_26 : block (columnOK true (flip 31) yv31 ws angular31) 26 1 = true := by decide +kernel
theorem yc31_27 : block (columnOK true (flip 31) yv31 ws angular31) 27 1 = true := by decide +kernel
theorem yc31_28 : block (columnOK true (flip 31) yv31 ws angular31) 28 1 = true := by decide +kernel
theorem yc31_29 : block (columnOK true (flip 31) yv31 ws angular31) 29 1 = true := by decide +kernel
theorem yc31_30 : block (columnOK true (flip 31) yv31 ws angular31) 30 1 = true := by decide +kernel
theorem yc31_31 : block (columnOK true (flip 31) yv31 ws angular31) 31 1 = true := by decide +kernel
theorem yc31_32 : block (columnOK true (flip 31) yv31 ws angular31) 32 1 = true := by decide +kernel
theorem yc31_33 : block (columnOK true (flip 31) yv31 ws angular31) 33 1 = true := by decide +kernel
theorem yc31_34 : block (columnOK true (flip 31) yv31 ws angular31) 34 1 = true := by decide +kernel
theorem yc31_35 : block (columnOK true (flip 31) yv31 ws angular31) 35 1 = true := by decide +kernel
theorem yc31_36 : block (columnOK true (flip 31) yv31 ws angular31) 36 1 = true := by decide +kernel
theorem yc31_37 : block (columnOK true (flip 31) yv31 ws angular31) 37 1 = true := by decide +kernel
theorem yc31_38 : block (columnOK true (flip 31) yv31 ws angular31) 38 1 = true := by decide +kernel
theorem yc31_39 : block (columnOK true (flip 31) yv31 ws angular31) 39 1 = true := by decide +kernel
theorem yc31_40 : block (columnOK true (flip 31) yv31 ws angular31) 40 1 = true := by decide +kernel
theorem yc31_41 : block (columnOK true (flip 31) yv31 ws angular31) 41 1 = true := by decide +kernel
theorem yc31_42 : block (columnOK true (flip 31) yv31 ws angular31) 42 1 = true := by decide +kernel
theorem yc31_43 : block (columnOK true (flip 31) yv31 ws angular31) 43 1 = true := by decide +kernel
theorem yc31_44 : block (columnOK true (flip 31) yv31 ws angular31) 44 1 = true := by decide +kernel
theorem yc31_45 : block (columnOK true (flip 31) yv31 ws angular31) 45 1 = true := by decide +kernel
theorem yc31_46 : block (columnOK true (flip 31) yv31 ws angular31) 46 1 = true := by decide +kernel
theorem yc31_47 : block (columnOK true (flip 31) yv31 ws angular31) 47 1 = true := by decide +kernel
theorem yc31_48 : block (columnOK true (flip 31) yv31 ws angular31) 48 1 = true := by decide +kernel
theorem yc31_49 : block (columnOK true (flip 31) yv31 ws angular31) 49 1 = true := by decide +kernel
theorem yc31_50 : block (columnOK true (flip 31) yv31 ws angular31) 50 1 = true := by decide +kernel
theorem yc31_51 : block (columnOK true (flip 31) yv31 ws angular31) 51 1 = true := by decide +kernel
theorem yc31_52 : block (columnOK true (flip 31) yv31 ws angular31) 52 1 = true := by decide +kernel
theorem yc31_53 : block (columnOK true (flip 31) yv31 ws angular31) 53 1 = true := by decide +kernel
theorem yc31_54 : block (columnOK true (flip 31) yv31 ws angular31) 54 1 = true := by decide +kernel
theorem yc31_55 : block (columnOK true (flip 31) yv31 ws angular31) 55 1 = true := by decide +kernel
theorem yc31_56 : block (columnOK true (flip 31) yv31 ws angular31) 56 1 = true := by decide +kernel
theorem yc31_57 : block (columnOK true (flip 31) yv31 ws angular31) 57 1 = true := by decide +kernel
theorem yc31_58 : block (columnOK true (flip 31) yv31 ws angular31) 58 1 = true := by decide +kernel
theorem yc31_59 : block (columnOK true (flip 31) yv31 ws angular31) 59 1 = true := by decide +kernel
theorem yc31_60 : block (columnOK true (flip 31) yv31 ws angular31) 60 1 = true := by decide +kernel
theorem yc31 : every (columnOK true (flip 31) yv31 ws angular31) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc31_0 yc31_1 rfl rfl) yc31_2 rfl rfl) yc31_3 rfl rfl) yc31_4 rfl rfl) yc31_5 rfl rfl) yc31_6 rfl rfl) yc31_7 rfl rfl) yc31_8 rfl rfl) yc31_9 rfl rfl) yc31_10 rfl rfl) yc31_11 rfl rfl) yc31_12 rfl rfl) yc31_13 rfl rfl) yc31_14 rfl rfl) yc31_15 rfl rfl) yc31_16 rfl rfl) yc31_17 rfl rfl) yc31_18 rfl rfl) yc31_19 rfl rfl) yc31_20 rfl rfl) yc31_21 rfl rfl) yc31_22 rfl rfl) yc31_23 rfl rfl) yc31_24 rfl rfl) yc31_25 rfl rfl) yc31_26 rfl rfl) yc31_27 rfl rfl) yc31_28 rfl rfl) yc31_29 rfl rfl) yc31_30 rfl rfl) yc31_31 rfl rfl) yc31_32 rfl rfl) yc31_33 rfl rfl) yc31_34 rfl rfl) yc31_35 rfl rfl) yc31_36 rfl rfl) yc31_37 rfl rfl) yc31_38 rfl rfl) yc31_39 rfl rfl) yc31_40 rfl rfl) yc31_41 rfl rfl) yc31_42 rfl rfl) yc31_43 rfl rfl) yc31_44 rfl rfl) yc31_45 rfl rfl) yc31_46 rfl rfl) yc31_47 rfl rfl) yc31_48 rfl rfl) yc31_49 rfl rfl) yc31_50 rfl rfl) yc31_51 rfl rfl) yc31_52 rfl rfl) yc31_53 rfl rfl) yc31_54 rfl rfl) yc31_55 rfl rfl) yc31_56 rfl rfl) yc31_57 rfl rfl) yc31_58 rfl rfl) yc31_59 rfl rfl) yc31_60 rfl rfl)
theorem yl31 : link 1026 true (flip 31) (read b31) yv31 ws angular31 = true :=
  linkFull yt31 yc31 (by decide +kernel)
theorem mid31 : intermediateOK angular31 = true := by decide +kernel
theorem yc128_0 : block (columnOK true (flip 128) yv31 ws angular128) 0 1 = true := by decide +kernel
theorem yc128_1 : block (columnOK true (flip 128) yv31 ws angular128) 1 1 = true := by decide +kernel
theorem yc128_2 : block (columnOK true (flip 128) yv31 ws angular128) 2 1 = true := by decide +kernel
theorem yc128_3 : block (columnOK true (flip 128) yv31 ws angular128) 3 1 = true := by decide +kernel
theorem yc128_4 : block (columnOK true (flip 128) yv31 ws angular128) 4 1 = true := by decide +kernel
theorem yc128_5 : block (columnOK true (flip 128) yv31 ws angular128) 5 1 = true := by decide +kernel
theorem yc128_6 : block (columnOK true (flip 128) yv31 ws angular128) 6 1 = true := by decide +kernel
theorem yc128_7 : block (columnOK true (flip 128) yv31 ws angular128) 7 1 = true := by decide +kernel
theorem yc128_8 : block (columnOK true (flip 128) yv31 ws angular128) 8 1 = true := by decide +kernel
theorem yc128_9 : block (columnOK true (flip 128) yv31 ws angular128) 9 1 = true := by decide +kernel
theorem yc128_10 : block (columnOK true (flip 128) yv31 ws angular128) 10 1 = true := by decide +kernel
theorem yc128_11 : block (columnOK true (flip 128) yv31 ws angular128) 11 1 = true := by decide +kernel
theorem yc128_12 : block (columnOK true (flip 128) yv31 ws angular128) 12 1 = true := by decide +kernel
theorem yc128_13 : block (columnOK true (flip 128) yv31 ws angular128) 13 1 = true := by decide +kernel
theorem yc128_14 : block (columnOK true (flip 128) yv31 ws angular128) 14 1 = true := by decide +kernel
theorem yc128_15 : block (columnOK true (flip 128) yv31 ws angular128) 15 1 = true := by decide +kernel
theorem yc128_16 : block (columnOK true (flip 128) yv31 ws angular128) 16 1 = true := by decide +kernel
theorem yc128_17 : block (columnOK true (flip 128) yv31 ws angular128) 17 1 = true := by decide +kernel
theorem yc128_18 : block (columnOK true (flip 128) yv31 ws angular128) 18 1 = true := by decide +kernel
theorem yc128_19 : block (columnOK true (flip 128) yv31 ws angular128) 19 1 = true := by decide +kernel
theorem yc128_20 : block (columnOK true (flip 128) yv31 ws angular128) 20 1 = true := by decide +kernel
theorem yc128_21 : block (columnOK true (flip 128) yv31 ws angular128) 21 1 = true := by decide +kernel
theorem yc128_22 : block (columnOK true (flip 128) yv31 ws angular128) 22 1 = true := by decide +kernel
theorem yc128_23 : block (columnOK true (flip 128) yv31 ws angular128) 23 1 = true := by decide +kernel
theorem yc128_24 : block (columnOK true (flip 128) yv31 ws angular128) 24 1 = true := by decide +kernel
theorem yc128_25 : block (columnOK true (flip 128) yv31 ws angular128) 25 1 = true := by decide +kernel
theorem yc128_26 : block (columnOK true (flip 128) yv31 ws angular128) 26 1 = true := by decide +kernel
theorem yc128_27 : block (columnOK true (flip 128) yv31 ws angular128) 27 1 = true := by decide +kernel
theorem yc128_28 : block (columnOK true (flip 128) yv31 ws angular128) 28 1 = true := by decide +kernel
theorem yc128_29 : block (columnOK true (flip 128) yv31 ws angular128) 29 1 = true := by decide +kernel
theorem yc128_30 : block (columnOK true (flip 128) yv31 ws angular128) 30 1 = true := by decide +kernel
theorem yc128_31 : block (columnOK true (flip 128) yv31 ws angular128) 31 1 = true := by decide +kernel
theorem yc128_32 : block (columnOK true (flip 128) yv31 ws angular128) 32 1 = true := by decide +kernel
theorem yc128_33 : block (columnOK true (flip 128) yv31 ws angular128) 33 1 = true := by decide +kernel
theorem yc128_34 : block (columnOK true (flip 128) yv31 ws angular128) 34 1 = true := by decide +kernel
theorem yc128_35 : block (columnOK true (flip 128) yv31 ws angular128) 35 1 = true := by decide +kernel
theorem yc128_36 : block (columnOK true (flip 128) yv31 ws angular128) 36 1 = true := by decide +kernel
theorem yc128_37 : block (columnOK true (flip 128) yv31 ws angular128) 37 1 = true := by decide +kernel
theorem yc128_38 : block (columnOK true (flip 128) yv31 ws angular128) 38 1 = true := by decide +kernel
theorem yc128_39 : block (columnOK true (flip 128) yv31 ws angular128) 39 1 = true := by decide +kernel
theorem yc128_40 : block (columnOK true (flip 128) yv31 ws angular128) 40 1 = true := by decide +kernel
theorem yc128_41 : block (columnOK true (flip 128) yv31 ws angular128) 41 1 = true := by decide +kernel
theorem yc128_42 : block (columnOK true (flip 128) yv31 ws angular128) 42 1 = true := by decide +kernel
theorem yc128_43 : block (columnOK true (flip 128) yv31 ws angular128) 43 1 = true := by decide +kernel
theorem yc128_44 : block (columnOK true (flip 128) yv31 ws angular128) 44 1 = true := by decide +kernel
theorem yc128_45 : block (columnOK true (flip 128) yv31 ws angular128) 45 1 = true := by decide +kernel
theorem yc128_46 : block (columnOK true (flip 128) yv31 ws angular128) 46 1 = true := by decide +kernel
theorem yc128_47 : block (columnOK true (flip 128) yv31 ws angular128) 47 1 = true := by decide +kernel
theorem yc128_48 : block (columnOK true (flip 128) yv31 ws angular128) 48 1 = true := by decide +kernel
theorem yc128_49 : block (columnOK true (flip 128) yv31 ws angular128) 49 1 = true := by decide +kernel
theorem yc128_50 : block (columnOK true (flip 128) yv31 ws angular128) 50 1 = true := by decide +kernel
theorem yc128_51 : block (columnOK true (flip 128) yv31 ws angular128) 51 1 = true := by decide +kernel
theorem yc128_52 : block (columnOK true (flip 128) yv31 ws angular128) 52 1 = true := by decide +kernel
theorem yc128_53 : block (columnOK true (flip 128) yv31 ws angular128) 53 1 = true := by decide +kernel
theorem yc128_54 : block (columnOK true (flip 128) yv31 ws angular128) 54 1 = true := by decide +kernel
theorem yc128_55 : block (columnOK true (flip 128) yv31 ws angular128) 55 1 = true := by decide +kernel
theorem yc128_56 : block (columnOK true (flip 128) yv31 ws angular128) 56 1 = true := by decide +kernel
theorem yc128_57 : block (columnOK true (flip 128) yv31 ws angular128) 57 1 = true := by decide +kernel
theorem yc128_58 : block (columnOK true (flip 128) yv31 ws angular128) 58 1 = true := by decide +kernel
theorem yc128_59 : block (columnOK true (flip 128) yv31 ws angular128) 59 1 = true := by decide +kernel
theorem yc128_60 : block (columnOK true (flip 128) yv31 ws angular128) 60 1 = true := by decide +kernel
theorem yc128 : every (columnOK true (flip 128) yv31 ws angular128) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc128_0 yc128_1 rfl rfl) yc128_2 rfl rfl) yc128_3 rfl rfl) yc128_4 rfl rfl) yc128_5 rfl rfl) yc128_6 rfl rfl) yc128_7 rfl rfl) yc128_8 rfl rfl) yc128_9 rfl rfl) yc128_10 rfl rfl) yc128_11 rfl rfl) yc128_12 rfl rfl) yc128_13 rfl rfl) yc128_14 rfl rfl) yc128_15 rfl rfl) yc128_16 rfl rfl) yc128_17 rfl rfl) yc128_18 rfl rfl) yc128_19 rfl rfl) yc128_20 rfl rfl) yc128_21 rfl rfl) yc128_22 rfl rfl) yc128_23 rfl rfl) yc128_24 rfl rfl) yc128_25 rfl rfl) yc128_26 rfl rfl) yc128_27 rfl rfl) yc128_28 rfl rfl) yc128_29 rfl rfl) yc128_30 rfl rfl) yc128_31 rfl rfl) yc128_32 rfl rfl) yc128_33 rfl rfl) yc128_34 rfl rfl) yc128_35 rfl rfl) yc128_36 rfl rfl) yc128_37 rfl rfl) yc128_38 rfl rfl) yc128_39 rfl rfl) yc128_40 rfl rfl) yc128_41 rfl rfl) yc128_42 rfl rfl) yc128_43 rfl rfl) yc128_44 rfl rfl) yc128_45 rfl rfl) yc128_46 rfl rfl) yc128_47 rfl rfl) yc128_48 rfl rfl) yc128_49 rfl rfl) yc128_50 rfl rfl) yc128_51 rfl rfl) yc128_52 rfl rfl) yc128_53 rfl rfl) yc128_54 rfl rfl) yc128_55 rfl rfl) yc128_56 rfl rfl) yc128_57 rfl rfl) yc128_58 rfl rfl) yc128_59 rfl rfl) yc128_60 rfl rfl)
theorem yl128 : link 1026 true (flip 128) (read b31) yv31 ws angular128 = true :=
  linkFull yt31 yc128 (by decide +kernel)
theorem mid128 : intermediateOK angular128 = true := by decide +kernel
