import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a25 : Data := yReal 25
def b25 : Data := yImag 25
theorem yr25_0 : block (angChecks 25 a25 b25) 0 34 = true := angBlock_to_block 25 a25 b25 0 34 (by decide +kernel)
theorem yr25_1 : block (angChecks 25 a25 b25) 34 34 = true := angBlock_to_block 25 a25 b25 34 34 (by decide +kernel)
theorem yr25_2 : block (angChecks 25 a25 b25) 68 34 = true := angBlock_to_block 25 a25 b25 68 34 (by decide +kernel)
theorem yr25_3 : block (angChecks 25 a25 b25) 102 34 = true := angBlock_to_block 25 a25 b25 102 34 (by decide +kernel)
theorem yr25_4 : block (angChecks 25 a25 b25) 136 34 = true := angBlock_to_block 25 a25 b25 136 34 (by decide +kernel)
theorem yr25_5 : block (angChecks 25 a25 b25) 170 34 = true := angBlock_to_block 25 a25 b25 170 34 (by decide +kernel)
theorem yr25_6 : block (angChecks 25 a25 b25) 204 34 = true := angBlock_to_block 25 a25 b25 204 34 (by decide +kernel)
theorem yr25_7 : block (angChecks 25 a25 b25) 238 34 = true := angBlock_to_block 25 a25 b25 238 34 (by decide +kernel)
theorem yr25_8 : block (angChecks 25 a25 b25) 272 34 = true := angBlock_to_block 25 a25 b25 272 34 (by decide +kernel)
theorem yr25_9 : block (angChecks 25 a25 b25) 306 34 = true := angBlock_to_block 25 a25 b25 306 34 (by decide +kernel)
theorem yr25_10 : block (angChecks 25 a25 b25) 340 34 = true := angBlock_to_block 25 a25 b25 340 34 (by decide +kernel)
theorem yr25_11 : block (angChecks 25 a25 b25) 374 34 = true := angBlock_to_block 25 a25 b25 374 34 (by decide +kernel)
theorem yr25_12 : block (angChecks 25 a25 b25) 408 34 = true := angBlock_to_block 25 a25 b25 408 34 (by decide +kernel)
theorem yr25_13 : block (angChecks 25 a25 b25) 442 34 = true := angBlock_to_block 25 a25 b25 442 34 (by decide +kernel)
theorem yr25_14 : block (angChecks 25 a25 b25) 476 34 = true := angBlock_to_block 25 a25 b25 476 34 (by decide +kernel)
theorem yr25_15 : block (angChecks 25 a25 b25) 510 34 = true := angBlock_to_block 25 a25 b25 510 34 (by decide +kernel)
theorem yr25_16 : block (angChecks 25 a25 b25) 544 34 = true := angBlock_to_block 25 a25 b25 544 34 (by decide +kernel)
theorem yr25_17 : block (angChecks 25 a25 b25) 578 34 = true := angBlock_to_block 25 a25 b25 578 34 (by decide +kernel)
theorem yr25_18 : block (angChecks 25 a25 b25) 612 34 = true := angBlock_to_block 25 a25 b25 612 34 (by decide +kernel)
theorem yr25_19 : block (angChecks 25 a25 b25) 646 34 = true := angBlock_to_block 25 a25 b25 646 34 (by decide +kernel)
theorem yr25_20 : block (angChecks 25 a25 b25) 680 34 = true := angBlock_to_block 25 a25 b25 680 34 (by decide +kernel)
theorem yr25_21 : block (angChecks 25 a25 b25) 714 34 = true := angBlock_to_block 25 a25 b25 714 34 (by decide +kernel)
theorem yr25_22 : block (angChecks 25 a25 b25) 748 34 = true := angBlock_to_block 25 a25 b25 748 34 (by decide +kernel)
theorem yr25_23 : block (angChecks 25 a25 b25) 782 34 = true := angBlock_to_block 25 a25 b25 782 34 (by decide +kernel)
theorem yr25_24 : block (angChecks 25 a25 b25) 816 34 = true := angBlock_to_block 25 a25 b25 816 34 (by decide +kernel)
theorem yr25_25 : block (angChecks 25 a25 b25) 850 34 = true := angBlock_to_block 25 a25 b25 850 34 (by decide +kernel)
theorem yr25_26 : block (angChecks 25 a25 b25) 884 34 = true := angBlock_to_block 25 a25 b25 884 34 (by decide +kernel)
theorem yr25_27 : block (angChecks 25 a25 b25) 918 34 = true := angBlock_to_block 25 a25 b25 918 34 (by decide +kernel)
theorem yr25_28 : block (angChecks 25 a25 b25) 952 34 = true := angBlock_to_block 25 a25 b25 952 34 (by decide +kernel)
theorem yr25_29 : block (angChecks 25 a25 b25) 986 34 = true := angBlock_to_block 25 a25 b25 986 34 (by decide +kernel)
theorem yr25_30 : block (angChecks 25 a25 b25) 1020 6 = true := angBlock_to_block 25 a25 b25 1020 6 (by decide +kernel)
theorem yr25 : angularOK (ycell 25) (read a25) (read b25) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr25_0 yr25_1 rfl rfl) yr25_2 rfl rfl) yr25_3 rfl rfl) yr25_4 rfl rfl) yr25_5 rfl rfl) yr25_6 rfl rfl) yr25_7 rfl rfl) yr25_8 rfl rfl) yr25_9 rfl rfl) yr25_10 rfl rfl) yr25_11 rfl rfl) yr25_12 rfl rfl) yr25_13 rfl rfl) yr25_14 rfl rfl) yr25_15 rfl rfl) yr25_16 rfl rfl) yr25_17 rfl rfl) yr25_18 rfl rfl) yr25_19 rfl rfl) yr25_20 rfl rfl) yr25_21 rfl rfl) yr25_22 rfl rfl) yr25_23 rfl rfl) yr25_24 rfl rfl) yr25_25 rfl rfl) yr25_26 rfl rfl) yr25_27 rfl rfl) yr25_28 rfl rfl) yr25_29 rfl rfl) yr25_30 rfl rfl) (by decide +kernel)

def yv25 : PackedRows := yPacked 25
theorem yt25_0 : block (taylorOK (read b25) yv25) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 0 65 (by decide +kernel)
theorem yt25_1 : block (taylorOK (read b25) yv25) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 65 65 (by decide +kernel)
theorem yt25_2 : block (taylorOK (read b25) yv25) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 130 65 (by decide +kernel)
theorem yt25_3 : block (taylorOK (read b25) yv25) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 195 65 (by decide +kernel)
theorem yt25_4 : block (taylorOK (read b25) yv25) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 260 65 (by decide +kernel)
theorem yt25_5 : block (taylorOK (read b25) yv25) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 325 65 (by decide +kernel)
theorem yt25_6 : block (taylorOK (read b25) yv25) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 390 65 (by decide +kernel)
theorem yt25_7 : block (taylorOK (read b25) yv25) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 455 65 (by decide +kernel)
theorem yt25_8 : block (taylorOK (read b25) yv25) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 520 65 (by decide +kernel)
theorem yt25_9 : block (taylorOK (read b25) yv25) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 585 65 (by decide +kernel)
theorem yt25_10 : block (taylorOK (read b25) yv25) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 650 65 (by decide +kernel)
theorem yt25_11 : block (taylorOK (read b25) yv25) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 715 65 (by decide +kernel)
theorem yt25_12 : block (taylorOK (read b25) yv25) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 780 65 (by decide +kernel)
theorem yt25_13 : block (taylorOK (read b25) yv25) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 845 65 (by decide +kernel)
theorem yt25_14 : block (taylorOK (read b25) yv25) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 910 65 (by decide +kernel)
theorem yt25_15 : block (taylorOK (read b25) yv25) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b25 yv25 975 51 (by decide +kernel)
theorem yt25 : every (taylorOK (read b25) yv25) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt25_0 yt25_1 rfl rfl) yt25_2 rfl rfl) yt25_3 rfl rfl) yt25_4 rfl rfl) yt25_5 rfl rfl) yt25_6 rfl rfl) yt25_7 rfl rfl) yt25_8 rfl rfl) yt25_9 rfl rfl) yt25_10 rfl rfl) yt25_11 rfl rfl) yt25_12 rfl rfl) yt25_13 rfl rfl) yt25_14 rfl rfl) yt25_15 rfl rfl)
theorem yc25_0 : block (columnOK true (flip 25) yv25 ws angular25) 0 1 = true := by decide +kernel
theorem yc25_1 : block (columnOK true (flip 25) yv25 ws angular25) 1 1 = true := by decide +kernel
theorem yc25_2 : block (columnOK true (flip 25) yv25 ws angular25) 2 1 = true := by decide +kernel
theorem yc25_3 : block (columnOK true (flip 25) yv25 ws angular25) 3 1 = true := by decide +kernel
theorem yc25_4 : block (columnOK true (flip 25) yv25 ws angular25) 4 1 = true := by decide +kernel
theorem yc25_5 : block (columnOK true (flip 25) yv25 ws angular25) 5 1 = true := by decide +kernel
theorem yc25_6 : block (columnOK true (flip 25) yv25 ws angular25) 6 1 = true := by decide +kernel
theorem yc25_7 : block (columnOK true (flip 25) yv25 ws angular25) 7 1 = true := by decide +kernel
theorem yc25_8 : block (columnOK true (flip 25) yv25 ws angular25) 8 1 = true := by decide +kernel
theorem yc25_9 : block (columnOK true (flip 25) yv25 ws angular25) 9 1 = true := by decide +kernel
theorem yc25_10 : block (columnOK true (flip 25) yv25 ws angular25) 10 1 = true := by decide +kernel
theorem yc25_11 : block (columnOK true (flip 25) yv25 ws angular25) 11 1 = true := by decide +kernel
theorem yc25_12 : block (columnOK true (flip 25) yv25 ws angular25) 12 1 = true := by decide +kernel
theorem yc25_13 : block (columnOK true (flip 25) yv25 ws angular25) 13 1 = true := by decide +kernel
theorem yc25_14 : block (columnOK true (flip 25) yv25 ws angular25) 14 1 = true := by decide +kernel
theorem yc25_15 : block (columnOK true (flip 25) yv25 ws angular25) 15 1 = true := by decide +kernel
theorem yc25_16 : block (columnOK true (flip 25) yv25 ws angular25) 16 1 = true := by decide +kernel
theorem yc25_17 : block (columnOK true (flip 25) yv25 ws angular25) 17 1 = true := by decide +kernel
theorem yc25_18 : block (columnOK true (flip 25) yv25 ws angular25) 18 1 = true := by decide +kernel
theorem yc25_19 : block (columnOK true (flip 25) yv25 ws angular25) 19 1 = true := by decide +kernel
theorem yc25_20 : block (columnOK true (flip 25) yv25 ws angular25) 20 1 = true := by decide +kernel
theorem yc25_21 : block (columnOK true (flip 25) yv25 ws angular25) 21 1 = true := by decide +kernel
theorem yc25_22 : block (columnOK true (flip 25) yv25 ws angular25) 22 1 = true := by decide +kernel
theorem yc25_23 : block (columnOK true (flip 25) yv25 ws angular25) 23 1 = true := by decide +kernel
theorem yc25_24 : block (columnOK true (flip 25) yv25 ws angular25) 24 1 = true := by decide +kernel
theorem yc25_25 : block (columnOK true (flip 25) yv25 ws angular25) 25 1 = true := by decide +kernel
theorem yc25_26 : block (columnOK true (flip 25) yv25 ws angular25) 26 1 = true := by decide +kernel
theorem yc25_27 : block (columnOK true (flip 25) yv25 ws angular25) 27 1 = true := by decide +kernel
theorem yc25_28 : block (columnOK true (flip 25) yv25 ws angular25) 28 1 = true := by decide +kernel
theorem yc25_29 : block (columnOK true (flip 25) yv25 ws angular25) 29 1 = true := by decide +kernel
theorem yc25_30 : block (columnOK true (flip 25) yv25 ws angular25) 30 1 = true := by decide +kernel
theorem yc25_31 : block (columnOK true (flip 25) yv25 ws angular25) 31 1 = true := by decide +kernel
theorem yc25_32 : block (columnOK true (flip 25) yv25 ws angular25) 32 1 = true := by decide +kernel
theorem yc25_33 : block (columnOK true (flip 25) yv25 ws angular25) 33 1 = true := by decide +kernel
theorem yc25_34 : block (columnOK true (flip 25) yv25 ws angular25) 34 1 = true := by decide +kernel
theorem yc25_35 : block (columnOK true (flip 25) yv25 ws angular25) 35 1 = true := by decide +kernel
theorem yc25_36 : block (columnOK true (flip 25) yv25 ws angular25) 36 1 = true := by decide +kernel
theorem yc25_37 : block (columnOK true (flip 25) yv25 ws angular25) 37 1 = true := by decide +kernel
theorem yc25_38 : block (columnOK true (flip 25) yv25 ws angular25) 38 1 = true := by decide +kernel
theorem yc25_39 : block (columnOK true (flip 25) yv25 ws angular25) 39 1 = true := by decide +kernel
theorem yc25_40 : block (columnOK true (flip 25) yv25 ws angular25) 40 1 = true := by decide +kernel
theorem yc25_41 : block (columnOK true (flip 25) yv25 ws angular25) 41 1 = true := by decide +kernel
theorem yc25_42 : block (columnOK true (flip 25) yv25 ws angular25) 42 1 = true := by decide +kernel
theorem yc25_43 : block (columnOK true (flip 25) yv25 ws angular25) 43 1 = true := by decide +kernel
theorem yc25_44 : block (columnOK true (flip 25) yv25 ws angular25) 44 1 = true := by decide +kernel
theorem yc25_45 : block (columnOK true (flip 25) yv25 ws angular25) 45 1 = true := by decide +kernel
theorem yc25_46 : block (columnOK true (flip 25) yv25 ws angular25) 46 1 = true := by decide +kernel
theorem yc25_47 : block (columnOK true (flip 25) yv25 ws angular25) 47 1 = true := by decide +kernel
theorem yc25_48 : block (columnOK true (flip 25) yv25 ws angular25) 48 1 = true := by decide +kernel
theorem yc25_49 : block (columnOK true (flip 25) yv25 ws angular25) 49 1 = true := by decide +kernel
theorem yc25_50 : block (columnOK true (flip 25) yv25 ws angular25) 50 1 = true := by decide +kernel
theorem yc25_51 : block (columnOK true (flip 25) yv25 ws angular25) 51 1 = true := by decide +kernel
theorem yc25_52 : block (columnOK true (flip 25) yv25 ws angular25) 52 1 = true := by decide +kernel
theorem yc25_53 : block (columnOK true (flip 25) yv25 ws angular25) 53 1 = true := by decide +kernel
theorem yc25_54 : block (columnOK true (flip 25) yv25 ws angular25) 54 1 = true := by decide +kernel
theorem yc25_55 : block (columnOK true (flip 25) yv25 ws angular25) 55 1 = true := by decide +kernel
theorem yc25_56 : block (columnOK true (flip 25) yv25 ws angular25) 56 1 = true := by decide +kernel
theorem yc25_57 : block (columnOK true (flip 25) yv25 ws angular25) 57 1 = true := by decide +kernel
theorem yc25_58 : block (columnOK true (flip 25) yv25 ws angular25) 58 1 = true := by decide +kernel
theorem yc25_59 : block (columnOK true (flip 25) yv25 ws angular25) 59 1 = true := by decide +kernel
theorem yc25_60 : block (columnOK true (flip 25) yv25 ws angular25) 60 1 = true := by decide +kernel
theorem yc25 : every (columnOK true (flip 25) yv25 ws angular25) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc25_0 yc25_1 rfl rfl) yc25_2 rfl rfl) yc25_3 rfl rfl) yc25_4 rfl rfl) yc25_5 rfl rfl) yc25_6 rfl rfl) yc25_7 rfl rfl) yc25_8 rfl rfl) yc25_9 rfl rfl) yc25_10 rfl rfl) yc25_11 rfl rfl) yc25_12 rfl rfl) yc25_13 rfl rfl) yc25_14 rfl rfl) yc25_15 rfl rfl) yc25_16 rfl rfl) yc25_17 rfl rfl) yc25_18 rfl rfl) yc25_19 rfl rfl) yc25_20 rfl rfl) yc25_21 rfl rfl) yc25_22 rfl rfl) yc25_23 rfl rfl) yc25_24 rfl rfl) yc25_25 rfl rfl) yc25_26 rfl rfl) yc25_27 rfl rfl) yc25_28 rfl rfl) yc25_29 rfl rfl) yc25_30 rfl rfl) yc25_31 rfl rfl) yc25_32 rfl rfl) yc25_33 rfl rfl) yc25_34 rfl rfl) yc25_35 rfl rfl) yc25_36 rfl rfl) yc25_37 rfl rfl) yc25_38 rfl rfl) yc25_39 rfl rfl) yc25_40 rfl rfl) yc25_41 rfl rfl) yc25_42 rfl rfl) yc25_43 rfl rfl) yc25_44 rfl rfl) yc25_45 rfl rfl) yc25_46 rfl rfl) yc25_47 rfl rfl) yc25_48 rfl rfl) yc25_49 rfl rfl) yc25_50 rfl rfl) yc25_51 rfl rfl) yc25_52 rfl rfl) yc25_53 rfl rfl) yc25_54 rfl rfl) yc25_55 rfl rfl) yc25_56 rfl rfl) yc25_57 rfl rfl) yc25_58 rfl rfl) yc25_59 rfl rfl) yc25_60 rfl rfl)
theorem yl25 : link 1026 true (flip 25) (read b25) yv25 ws angular25 = true :=
  linkFull yt25 yc25 (by decide +kernel)
theorem mid25 : intermediateOK angular25 = true := by decide +kernel
theorem yc122_0 : block (columnOK true (flip 122) yv25 ws angular122) 0 1 = true := by decide +kernel
theorem yc122_1 : block (columnOK true (flip 122) yv25 ws angular122) 1 1 = true := by decide +kernel
theorem yc122_2 : block (columnOK true (flip 122) yv25 ws angular122) 2 1 = true := by decide +kernel
theorem yc122_3 : block (columnOK true (flip 122) yv25 ws angular122) 3 1 = true := by decide +kernel
theorem yc122_4 : block (columnOK true (flip 122) yv25 ws angular122) 4 1 = true := by decide +kernel
theorem yc122_5 : block (columnOK true (flip 122) yv25 ws angular122) 5 1 = true := by decide +kernel
theorem yc122_6 : block (columnOK true (flip 122) yv25 ws angular122) 6 1 = true := by decide +kernel
theorem yc122_7 : block (columnOK true (flip 122) yv25 ws angular122) 7 1 = true := by decide +kernel
theorem yc122_8 : block (columnOK true (flip 122) yv25 ws angular122) 8 1 = true := by decide +kernel
theorem yc122_9 : block (columnOK true (flip 122) yv25 ws angular122) 9 1 = true := by decide +kernel
theorem yc122_10 : block (columnOK true (flip 122) yv25 ws angular122) 10 1 = true := by decide +kernel
theorem yc122_11 : block (columnOK true (flip 122) yv25 ws angular122) 11 1 = true := by decide +kernel
theorem yc122_12 : block (columnOK true (flip 122) yv25 ws angular122) 12 1 = true := by decide +kernel
theorem yc122_13 : block (columnOK true (flip 122) yv25 ws angular122) 13 1 = true := by decide +kernel
theorem yc122_14 : block (columnOK true (flip 122) yv25 ws angular122) 14 1 = true := by decide +kernel
theorem yc122_15 : block (columnOK true (flip 122) yv25 ws angular122) 15 1 = true := by decide +kernel
theorem yc122_16 : block (columnOK true (flip 122) yv25 ws angular122) 16 1 = true := by decide +kernel
theorem yc122_17 : block (columnOK true (flip 122) yv25 ws angular122) 17 1 = true := by decide +kernel
theorem yc122_18 : block (columnOK true (flip 122) yv25 ws angular122) 18 1 = true := by decide +kernel
theorem yc122_19 : block (columnOK true (flip 122) yv25 ws angular122) 19 1 = true := by decide +kernel
theorem yc122_20 : block (columnOK true (flip 122) yv25 ws angular122) 20 1 = true := by decide +kernel
theorem yc122_21 : block (columnOK true (flip 122) yv25 ws angular122) 21 1 = true := by decide +kernel
theorem yc122_22 : block (columnOK true (flip 122) yv25 ws angular122) 22 1 = true := by decide +kernel
theorem yc122_23 : block (columnOK true (flip 122) yv25 ws angular122) 23 1 = true := by decide +kernel
theorem yc122_24 : block (columnOK true (flip 122) yv25 ws angular122) 24 1 = true := by decide +kernel
theorem yc122_25 : block (columnOK true (flip 122) yv25 ws angular122) 25 1 = true := by decide +kernel
theorem yc122_26 : block (columnOK true (flip 122) yv25 ws angular122) 26 1 = true := by decide +kernel
theorem yc122_27 : block (columnOK true (flip 122) yv25 ws angular122) 27 1 = true := by decide +kernel
theorem yc122_28 : block (columnOK true (flip 122) yv25 ws angular122) 28 1 = true := by decide +kernel
theorem yc122_29 : block (columnOK true (flip 122) yv25 ws angular122) 29 1 = true := by decide +kernel
theorem yc122_30 : block (columnOK true (flip 122) yv25 ws angular122) 30 1 = true := by decide +kernel
theorem yc122_31 : block (columnOK true (flip 122) yv25 ws angular122) 31 1 = true := by decide +kernel
theorem yc122_32 : block (columnOK true (flip 122) yv25 ws angular122) 32 1 = true := by decide +kernel
theorem yc122_33 : block (columnOK true (flip 122) yv25 ws angular122) 33 1 = true := by decide +kernel
theorem yc122_34 : block (columnOK true (flip 122) yv25 ws angular122) 34 1 = true := by decide +kernel
theorem yc122_35 : block (columnOK true (flip 122) yv25 ws angular122) 35 1 = true := by decide +kernel
theorem yc122_36 : block (columnOK true (flip 122) yv25 ws angular122) 36 1 = true := by decide +kernel
theorem yc122_37 : block (columnOK true (flip 122) yv25 ws angular122) 37 1 = true := by decide +kernel
theorem yc122_38 : block (columnOK true (flip 122) yv25 ws angular122) 38 1 = true := by decide +kernel
theorem yc122_39 : block (columnOK true (flip 122) yv25 ws angular122) 39 1 = true := by decide +kernel
theorem yc122_40 : block (columnOK true (flip 122) yv25 ws angular122) 40 1 = true := by decide +kernel
theorem yc122_41 : block (columnOK true (flip 122) yv25 ws angular122) 41 1 = true := by decide +kernel
theorem yc122_42 : block (columnOK true (flip 122) yv25 ws angular122) 42 1 = true := by decide +kernel
theorem yc122_43 : block (columnOK true (flip 122) yv25 ws angular122) 43 1 = true := by decide +kernel
theorem yc122_44 : block (columnOK true (flip 122) yv25 ws angular122) 44 1 = true := by decide +kernel
theorem yc122_45 : block (columnOK true (flip 122) yv25 ws angular122) 45 1 = true := by decide +kernel
theorem yc122_46 : block (columnOK true (flip 122) yv25 ws angular122) 46 1 = true := by decide +kernel
theorem yc122_47 : block (columnOK true (flip 122) yv25 ws angular122) 47 1 = true := by decide +kernel
theorem yc122_48 : block (columnOK true (flip 122) yv25 ws angular122) 48 1 = true := by decide +kernel
theorem yc122_49 : block (columnOK true (flip 122) yv25 ws angular122) 49 1 = true := by decide +kernel
theorem yc122_50 : block (columnOK true (flip 122) yv25 ws angular122) 50 1 = true := by decide +kernel
theorem yc122_51 : block (columnOK true (flip 122) yv25 ws angular122) 51 1 = true := by decide +kernel
theorem yc122_52 : block (columnOK true (flip 122) yv25 ws angular122) 52 1 = true := by decide +kernel
theorem yc122_53 : block (columnOK true (flip 122) yv25 ws angular122) 53 1 = true := by decide +kernel
theorem yc122_54 : block (columnOK true (flip 122) yv25 ws angular122) 54 1 = true := by decide +kernel
theorem yc122_55 : block (columnOK true (flip 122) yv25 ws angular122) 55 1 = true := by decide +kernel
theorem yc122_56 : block (columnOK true (flip 122) yv25 ws angular122) 56 1 = true := by decide +kernel
theorem yc122_57 : block (columnOK true (flip 122) yv25 ws angular122) 57 1 = true := by decide +kernel
theorem yc122_58 : block (columnOK true (flip 122) yv25 ws angular122) 58 1 = true := by decide +kernel
theorem yc122_59 : block (columnOK true (flip 122) yv25 ws angular122) 59 1 = true := by decide +kernel
theorem yc122_60 : block (columnOK true (flip 122) yv25 ws angular122) 60 1 = true := by decide +kernel
theorem yc122 : every (columnOK true (flip 122) yv25 ws angular122) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc122_0 yc122_1 rfl rfl) yc122_2 rfl rfl) yc122_3 rfl rfl) yc122_4 rfl rfl) yc122_5 rfl rfl) yc122_6 rfl rfl) yc122_7 rfl rfl) yc122_8 rfl rfl) yc122_9 rfl rfl) yc122_10 rfl rfl) yc122_11 rfl rfl) yc122_12 rfl rfl) yc122_13 rfl rfl) yc122_14 rfl rfl) yc122_15 rfl rfl) yc122_16 rfl rfl) yc122_17 rfl rfl) yc122_18 rfl rfl) yc122_19 rfl rfl) yc122_20 rfl rfl) yc122_21 rfl rfl) yc122_22 rfl rfl) yc122_23 rfl rfl) yc122_24 rfl rfl) yc122_25 rfl rfl) yc122_26 rfl rfl) yc122_27 rfl rfl) yc122_28 rfl rfl) yc122_29 rfl rfl) yc122_30 rfl rfl) yc122_31 rfl rfl) yc122_32 rfl rfl) yc122_33 rfl rfl) yc122_34 rfl rfl) yc122_35 rfl rfl) yc122_36 rfl rfl) yc122_37 rfl rfl) yc122_38 rfl rfl) yc122_39 rfl rfl) yc122_40 rfl rfl) yc122_41 rfl rfl) yc122_42 rfl rfl) yc122_43 rfl rfl) yc122_44 rfl rfl) yc122_45 rfl rfl) yc122_46 rfl rfl) yc122_47 rfl rfl) yc122_48 rfl rfl) yc122_49 rfl rfl) yc122_50 rfl rfl) yc122_51 rfl rfl) yc122_52 rfl rfl) yc122_53 rfl rfl) yc122_54 rfl rfl) yc122_55 rfl rfl) yc122_56 rfl rfl) yc122_57 rfl rfl) yc122_58 rfl rfl) yc122_59 rfl rfl) yc122_60 rfl rfl)
theorem yl122 : link 1026 true (flip 122) (read b25) yv25 ws angular122 = true :=
  linkFull yt25 yc122 (by decide +kernel)
theorem mid122 : intermediateOK angular122 = true := by decide +kernel
