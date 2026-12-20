import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a73 : Data := yReal 73
def b73 : Data := yImag 73
theorem yr73_0 : block (angChecks 73 a73 b73) 0 34 = true := angBlock_to_block 73 a73 b73 0 34 (by decide +kernel)
theorem yr73_1 : block (angChecks 73 a73 b73) 34 34 = true := angBlock_to_block 73 a73 b73 34 34 (by decide +kernel)
theorem yr73_2 : block (angChecks 73 a73 b73) 68 34 = true := angBlock_to_block 73 a73 b73 68 34 (by decide +kernel)
theorem yr73_3 : block (angChecks 73 a73 b73) 102 34 = true := angBlock_to_block 73 a73 b73 102 34 (by decide +kernel)
theorem yr73_4 : block (angChecks 73 a73 b73) 136 34 = true := angBlock_to_block 73 a73 b73 136 34 (by decide +kernel)
theorem yr73_5 : block (angChecks 73 a73 b73) 170 34 = true := angBlock_to_block 73 a73 b73 170 34 (by decide +kernel)
theorem yr73_6 : block (angChecks 73 a73 b73) 204 34 = true := angBlock_to_block 73 a73 b73 204 34 (by decide +kernel)
theorem yr73_7 : block (angChecks 73 a73 b73) 238 34 = true := angBlock_to_block 73 a73 b73 238 34 (by decide +kernel)
theorem yr73_8 : block (angChecks 73 a73 b73) 272 34 = true := angBlock_to_block 73 a73 b73 272 34 (by decide +kernel)
theorem yr73_9 : block (angChecks 73 a73 b73) 306 34 = true := angBlock_to_block 73 a73 b73 306 34 (by decide +kernel)
theorem yr73_10 : block (angChecks 73 a73 b73) 340 34 = true := angBlock_to_block 73 a73 b73 340 34 (by decide +kernel)
theorem yr73_11 : block (angChecks 73 a73 b73) 374 34 = true := angBlock_to_block 73 a73 b73 374 34 (by decide +kernel)
theorem yr73_12 : block (angChecks 73 a73 b73) 408 34 = true := angBlock_to_block 73 a73 b73 408 34 (by decide +kernel)
theorem yr73_13 : block (angChecks 73 a73 b73) 442 34 = true := angBlock_to_block 73 a73 b73 442 34 (by decide +kernel)
theorem yr73_14 : block (angChecks 73 a73 b73) 476 34 = true := angBlock_to_block 73 a73 b73 476 34 (by decide +kernel)
theorem yr73_15 : block (angChecks 73 a73 b73) 510 34 = true := angBlock_to_block 73 a73 b73 510 34 (by decide +kernel)
theorem yr73_16 : block (angChecks 73 a73 b73) 544 34 = true := angBlock_to_block 73 a73 b73 544 34 (by decide +kernel)
theorem yr73_17 : block (angChecks 73 a73 b73) 578 34 = true := angBlock_to_block 73 a73 b73 578 34 (by decide +kernel)
theorem yr73_18 : block (angChecks 73 a73 b73) 612 34 = true := angBlock_to_block 73 a73 b73 612 34 (by decide +kernel)
theorem yr73_19 : block (angChecks 73 a73 b73) 646 34 = true := angBlock_to_block 73 a73 b73 646 34 (by decide +kernel)
theorem yr73_20 : block (angChecks 73 a73 b73) 680 34 = true := angBlock_to_block 73 a73 b73 680 34 (by decide +kernel)
theorem yr73_21 : block (angChecks 73 a73 b73) 714 34 = true := angBlock_to_block 73 a73 b73 714 34 (by decide +kernel)
theorem yr73_22 : block (angChecks 73 a73 b73) 748 34 = true := angBlock_to_block 73 a73 b73 748 34 (by decide +kernel)
theorem yr73_23 : block (angChecks 73 a73 b73) 782 34 = true := angBlock_to_block 73 a73 b73 782 34 (by decide +kernel)
theorem yr73_24 : block (angChecks 73 a73 b73) 816 34 = true := angBlock_to_block 73 a73 b73 816 34 (by decide +kernel)
theorem yr73_25 : block (angChecks 73 a73 b73) 850 34 = true := angBlock_to_block 73 a73 b73 850 34 (by decide +kernel)
theorem yr73_26 : block (angChecks 73 a73 b73) 884 34 = true := angBlock_to_block 73 a73 b73 884 34 (by decide +kernel)
theorem yr73_27 : block (angChecks 73 a73 b73) 918 34 = true := angBlock_to_block 73 a73 b73 918 34 (by decide +kernel)
theorem yr73_28 : block (angChecks 73 a73 b73) 952 34 = true := angBlock_to_block 73 a73 b73 952 34 (by decide +kernel)
theorem yr73_29 : block (angChecks 73 a73 b73) 986 34 = true := angBlock_to_block 73 a73 b73 986 34 (by decide +kernel)
theorem yr73_30 : block (angChecks 73 a73 b73) 1020 6 = true := angBlock_to_block 73 a73 b73 1020 6 (by decide +kernel)
theorem yr73 : angularOK (ycell 73) (read a73) (read b73) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr73_0 yr73_1 rfl rfl) yr73_2 rfl rfl) yr73_3 rfl rfl) yr73_4 rfl rfl) yr73_5 rfl rfl) yr73_6 rfl rfl) yr73_7 rfl rfl) yr73_8 rfl rfl) yr73_9 rfl rfl) yr73_10 rfl rfl) yr73_11 rfl rfl) yr73_12 rfl rfl) yr73_13 rfl rfl) yr73_14 rfl rfl) yr73_15 rfl rfl) yr73_16 rfl rfl) yr73_17 rfl rfl) yr73_18 rfl rfl) yr73_19 rfl rfl) yr73_20 rfl rfl) yr73_21 rfl rfl) yr73_22 rfl rfl) yr73_23 rfl rfl) yr73_24 rfl rfl) yr73_25 rfl rfl) yr73_26 rfl rfl) yr73_27 rfl rfl) yr73_28 rfl rfl) yr73_29 rfl rfl) yr73_30 rfl rfl) (by decide +kernel)

def yv73 : PackedRows := yPacked 73
theorem yt73_0 : block (taylorOK (read b73) yv73) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 0 65 (by decide +kernel)
theorem yt73_1 : block (taylorOK (read b73) yv73) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 65 65 (by decide +kernel)
theorem yt73_2 : block (taylorOK (read b73) yv73) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 130 65 (by decide +kernel)
theorem yt73_3 : block (taylorOK (read b73) yv73) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 195 65 (by decide +kernel)
theorem yt73_4 : block (taylorOK (read b73) yv73) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 260 65 (by decide +kernel)
theorem yt73_5 : block (taylorOK (read b73) yv73) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 325 65 (by decide +kernel)
theorem yt73_6 : block (taylorOK (read b73) yv73) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 390 65 (by decide +kernel)
theorem yt73_7 : block (taylorOK (read b73) yv73) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 455 65 (by decide +kernel)
theorem yt73_8 : block (taylorOK (read b73) yv73) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 520 65 (by decide +kernel)
theorem yt73_9 : block (taylorOK (read b73) yv73) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 585 65 (by decide +kernel)
theorem yt73_10 : block (taylorOK (read b73) yv73) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 650 65 (by decide +kernel)
theorem yt73_11 : block (taylorOK (read b73) yv73) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 715 65 (by decide +kernel)
theorem yt73_12 : block (taylorOK (read b73) yv73) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 780 65 (by decide +kernel)
theorem yt73_13 : block (taylorOK (read b73) yv73) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 845 65 (by decide +kernel)
theorem yt73_14 : block (taylorOK (read b73) yv73) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 910 65 (by decide +kernel)
theorem yt73_15 : block (taylorOK (read b73) yv73) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b73 yv73 975 51 (by decide +kernel)
theorem yt73 : every (taylorOK (read b73) yv73) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt73_0 yt73_1 rfl rfl) yt73_2 rfl rfl) yt73_3 rfl rfl) yt73_4 rfl rfl) yt73_5 rfl rfl) yt73_6 rfl rfl) yt73_7 rfl rfl) yt73_8 rfl rfl) yt73_9 rfl rfl) yt73_10 rfl rfl) yt73_11 rfl rfl) yt73_12 rfl rfl) yt73_13 rfl rfl) yt73_14 rfl rfl) yt73_15 rfl rfl)
theorem yc73_0 : block (columnOK true (flip 73) yv73 ws angular73) 0 1 = true := by decide +kernel
theorem yc73_1 : block (columnOK true (flip 73) yv73 ws angular73) 1 1 = true := by decide +kernel
theorem yc73_2 : block (columnOK true (flip 73) yv73 ws angular73) 2 1 = true := by decide +kernel
theorem yc73_3 : block (columnOK true (flip 73) yv73 ws angular73) 3 1 = true := by decide +kernel
theorem yc73_4 : block (columnOK true (flip 73) yv73 ws angular73) 4 1 = true := by decide +kernel
theorem yc73_5 : block (columnOK true (flip 73) yv73 ws angular73) 5 1 = true := by decide +kernel
theorem yc73_6 : block (columnOK true (flip 73) yv73 ws angular73) 6 1 = true := by decide +kernel
theorem yc73_7 : block (columnOK true (flip 73) yv73 ws angular73) 7 1 = true := by decide +kernel
theorem yc73_8 : block (columnOK true (flip 73) yv73 ws angular73) 8 1 = true := by decide +kernel
theorem yc73_9 : block (columnOK true (flip 73) yv73 ws angular73) 9 1 = true := by decide +kernel
theorem yc73_10 : block (columnOK true (flip 73) yv73 ws angular73) 10 1 = true := by decide +kernel
theorem yc73_11 : block (columnOK true (flip 73) yv73 ws angular73) 11 1 = true := by decide +kernel
theorem yc73_12 : block (columnOK true (flip 73) yv73 ws angular73) 12 1 = true := by decide +kernel
theorem yc73_13 : block (columnOK true (flip 73) yv73 ws angular73) 13 1 = true := by decide +kernel
theorem yc73_14 : block (columnOK true (flip 73) yv73 ws angular73) 14 1 = true := by decide +kernel
theorem yc73_15 : block (columnOK true (flip 73) yv73 ws angular73) 15 1 = true := by decide +kernel
theorem yc73_16 : block (columnOK true (flip 73) yv73 ws angular73) 16 1 = true := by decide +kernel
theorem yc73_17 : block (columnOK true (flip 73) yv73 ws angular73) 17 1 = true := by decide +kernel
theorem yc73_18 : block (columnOK true (flip 73) yv73 ws angular73) 18 1 = true := by decide +kernel
theorem yc73_19 : block (columnOK true (flip 73) yv73 ws angular73) 19 1 = true := by decide +kernel
theorem yc73_20 : block (columnOK true (flip 73) yv73 ws angular73) 20 1 = true := by decide +kernel
theorem yc73_21 : block (columnOK true (flip 73) yv73 ws angular73) 21 1 = true := by decide +kernel
theorem yc73_22 : block (columnOK true (flip 73) yv73 ws angular73) 22 1 = true := by decide +kernel
theorem yc73_23 : block (columnOK true (flip 73) yv73 ws angular73) 23 1 = true := by decide +kernel
theorem yc73_24 : block (columnOK true (flip 73) yv73 ws angular73) 24 1 = true := by decide +kernel
theorem yc73_25 : block (columnOK true (flip 73) yv73 ws angular73) 25 1 = true := by decide +kernel
theorem yc73_26 : block (columnOK true (flip 73) yv73 ws angular73) 26 1 = true := by decide +kernel
theorem yc73_27 : block (columnOK true (flip 73) yv73 ws angular73) 27 1 = true := by decide +kernel
theorem yc73_28 : block (columnOK true (flip 73) yv73 ws angular73) 28 1 = true := by decide +kernel
theorem yc73_29 : block (columnOK true (flip 73) yv73 ws angular73) 29 1 = true := by decide +kernel
theorem yc73_30 : block (columnOK true (flip 73) yv73 ws angular73) 30 1 = true := by decide +kernel
theorem yc73_31 : block (columnOK true (flip 73) yv73 ws angular73) 31 1 = true := by decide +kernel
theorem yc73_32 : block (columnOK true (flip 73) yv73 ws angular73) 32 1 = true := by decide +kernel
theorem yc73_33 : block (columnOK true (flip 73) yv73 ws angular73) 33 1 = true := by decide +kernel
theorem yc73_34 : block (columnOK true (flip 73) yv73 ws angular73) 34 1 = true := by decide +kernel
theorem yc73_35 : block (columnOK true (flip 73) yv73 ws angular73) 35 1 = true := by decide +kernel
theorem yc73_36 : block (columnOK true (flip 73) yv73 ws angular73) 36 1 = true := by decide +kernel
theorem yc73_37 : block (columnOK true (flip 73) yv73 ws angular73) 37 1 = true := by decide +kernel
theorem yc73_38 : block (columnOK true (flip 73) yv73 ws angular73) 38 1 = true := by decide +kernel
theorem yc73_39 : block (columnOK true (flip 73) yv73 ws angular73) 39 1 = true := by decide +kernel
theorem yc73_40 : block (columnOK true (flip 73) yv73 ws angular73) 40 1 = true := by decide +kernel
theorem yc73_41 : block (columnOK true (flip 73) yv73 ws angular73) 41 1 = true := by decide +kernel
theorem yc73_42 : block (columnOK true (flip 73) yv73 ws angular73) 42 1 = true := by decide +kernel
theorem yc73_43 : block (columnOK true (flip 73) yv73 ws angular73) 43 1 = true := by decide +kernel
theorem yc73_44 : block (columnOK true (flip 73) yv73 ws angular73) 44 1 = true := by decide +kernel
theorem yc73_45 : block (columnOK true (flip 73) yv73 ws angular73) 45 1 = true := by decide +kernel
theorem yc73_46 : block (columnOK true (flip 73) yv73 ws angular73) 46 1 = true := by decide +kernel
theorem yc73_47 : block (columnOK true (flip 73) yv73 ws angular73) 47 1 = true := by decide +kernel
theorem yc73_48 : block (columnOK true (flip 73) yv73 ws angular73) 48 1 = true := by decide +kernel
theorem yc73_49 : block (columnOK true (flip 73) yv73 ws angular73) 49 1 = true := by decide +kernel
theorem yc73_50 : block (columnOK true (flip 73) yv73 ws angular73) 50 1 = true := by decide +kernel
theorem yc73_51 : block (columnOK true (flip 73) yv73 ws angular73) 51 1 = true := by decide +kernel
theorem yc73_52 : block (columnOK true (flip 73) yv73 ws angular73) 52 1 = true := by decide +kernel
theorem yc73_53 : block (columnOK true (flip 73) yv73 ws angular73) 53 1 = true := by decide +kernel
theorem yc73_54 : block (columnOK true (flip 73) yv73 ws angular73) 54 1 = true := by decide +kernel
theorem yc73_55 : block (columnOK true (flip 73) yv73 ws angular73) 55 1 = true := by decide +kernel
theorem yc73_56 : block (columnOK true (flip 73) yv73 ws angular73) 56 1 = true := by decide +kernel
theorem yc73_57 : block (columnOK true (flip 73) yv73 ws angular73) 57 1 = true := by decide +kernel
theorem yc73_58 : block (columnOK true (flip 73) yv73 ws angular73) 58 1 = true := by decide +kernel
theorem yc73_59 : block (columnOK true (flip 73) yv73 ws angular73) 59 1 = true := by decide +kernel
theorem yc73_60 : block (columnOK true (flip 73) yv73 ws angular73) 60 1 = true := by decide +kernel
theorem yc73 : every (columnOK true (flip 73) yv73 ws angular73) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc73_0 yc73_1 rfl rfl) yc73_2 rfl rfl) yc73_3 rfl rfl) yc73_4 rfl rfl) yc73_5 rfl rfl) yc73_6 rfl rfl) yc73_7 rfl rfl) yc73_8 rfl rfl) yc73_9 rfl rfl) yc73_10 rfl rfl) yc73_11 rfl rfl) yc73_12 rfl rfl) yc73_13 rfl rfl) yc73_14 rfl rfl) yc73_15 rfl rfl) yc73_16 rfl rfl) yc73_17 rfl rfl) yc73_18 rfl rfl) yc73_19 rfl rfl) yc73_20 rfl rfl) yc73_21 rfl rfl) yc73_22 rfl rfl) yc73_23 rfl rfl) yc73_24 rfl rfl) yc73_25 rfl rfl) yc73_26 rfl rfl) yc73_27 rfl rfl) yc73_28 rfl rfl) yc73_29 rfl rfl) yc73_30 rfl rfl) yc73_31 rfl rfl) yc73_32 rfl rfl) yc73_33 rfl rfl) yc73_34 rfl rfl) yc73_35 rfl rfl) yc73_36 rfl rfl) yc73_37 rfl rfl) yc73_38 rfl rfl) yc73_39 rfl rfl) yc73_40 rfl rfl) yc73_41 rfl rfl) yc73_42 rfl rfl) yc73_43 rfl rfl) yc73_44 rfl rfl) yc73_45 rfl rfl) yc73_46 rfl rfl) yc73_47 rfl rfl) yc73_48 rfl rfl) yc73_49 rfl rfl) yc73_50 rfl rfl) yc73_51 rfl rfl) yc73_52 rfl rfl) yc73_53 rfl rfl) yc73_54 rfl rfl) yc73_55 rfl rfl) yc73_56 rfl rfl) yc73_57 rfl rfl) yc73_58 rfl rfl) yc73_59 rfl rfl) yc73_60 rfl rfl)
theorem yl73 : link 1026 true (flip 73) (read b73) yv73 ws angular73 = true :=
  linkFull yt73 yc73 (by decide +kernel)
theorem mid73 : intermediateOK angular73 = true := by decide +kernel
theorem yc170_0 : block (columnOK true (flip 170) yv73 ws angular170) 0 1 = true := by decide +kernel
theorem yc170_1 : block (columnOK true (flip 170) yv73 ws angular170) 1 1 = true := by decide +kernel
theorem yc170_2 : block (columnOK true (flip 170) yv73 ws angular170) 2 1 = true := by decide +kernel
theorem yc170_3 : block (columnOK true (flip 170) yv73 ws angular170) 3 1 = true := by decide +kernel
theorem yc170_4 : block (columnOK true (flip 170) yv73 ws angular170) 4 1 = true := by decide +kernel
theorem yc170_5 : block (columnOK true (flip 170) yv73 ws angular170) 5 1 = true := by decide +kernel
theorem yc170_6 : block (columnOK true (flip 170) yv73 ws angular170) 6 1 = true := by decide +kernel
theorem yc170_7 : block (columnOK true (flip 170) yv73 ws angular170) 7 1 = true := by decide +kernel
theorem yc170_8 : block (columnOK true (flip 170) yv73 ws angular170) 8 1 = true := by decide +kernel
theorem yc170_9 : block (columnOK true (flip 170) yv73 ws angular170) 9 1 = true := by decide +kernel
theorem yc170_10 : block (columnOK true (flip 170) yv73 ws angular170) 10 1 = true := by decide +kernel
theorem yc170_11 : block (columnOK true (flip 170) yv73 ws angular170) 11 1 = true := by decide +kernel
theorem yc170_12 : block (columnOK true (flip 170) yv73 ws angular170) 12 1 = true := by decide +kernel
theorem yc170_13 : block (columnOK true (flip 170) yv73 ws angular170) 13 1 = true := by decide +kernel
theorem yc170_14 : block (columnOK true (flip 170) yv73 ws angular170) 14 1 = true := by decide +kernel
theorem yc170_15 : block (columnOK true (flip 170) yv73 ws angular170) 15 1 = true := by decide +kernel
theorem yc170_16 : block (columnOK true (flip 170) yv73 ws angular170) 16 1 = true := by decide +kernel
theorem yc170_17 : block (columnOK true (flip 170) yv73 ws angular170) 17 1 = true := by decide +kernel
theorem yc170_18 : block (columnOK true (flip 170) yv73 ws angular170) 18 1 = true := by decide +kernel
theorem yc170_19 : block (columnOK true (flip 170) yv73 ws angular170) 19 1 = true := by decide +kernel
theorem yc170_20 : block (columnOK true (flip 170) yv73 ws angular170) 20 1 = true := by decide +kernel
theorem yc170_21 : block (columnOK true (flip 170) yv73 ws angular170) 21 1 = true := by decide +kernel
theorem yc170_22 : block (columnOK true (flip 170) yv73 ws angular170) 22 1 = true := by decide +kernel
theorem yc170_23 : block (columnOK true (flip 170) yv73 ws angular170) 23 1 = true := by decide +kernel
theorem yc170_24 : block (columnOK true (flip 170) yv73 ws angular170) 24 1 = true := by decide +kernel
theorem yc170_25 : block (columnOK true (flip 170) yv73 ws angular170) 25 1 = true := by decide +kernel
theorem yc170_26 : block (columnOK true (flip 170) yv73 ws angular170) 26 1 = true := by decide +kernel
theorem yc170_27 : block (columnOK true (flip 170) yv73 ws angular170) 27 1 = true := by decide +kernel
theorem yc170_28 : block (columnOK true (flip 170) yv73 ws angular170) 28 1 = true := by decide +kernel
theorem yc170_29 : block (columnOK true (flip 170) yv73 ws angular170) 29 1 = true := by decide +kernel
theorem yc170_30 : block (columnOK true (flip 170) yv73 ws angular170) 30 1 = true := by decide +kernel
theorem yc170_31 : block (columnOK true (flip 170) yv73 ws angular170) 31 1 = true := by decide +kernel
theorem yc170_32 : block (columnOK true (flip 170) yv73 ws angular170) 32 1 = true := by decide +kernel
theorem yc170_33 : block (columnOK true (flip 170) yv73 ws angular170) 33 1 = true := by decide +kernel
theorem yc170_34 : block (columnOK true (flip 170) yv73 ws angular170) 34 1 = true := by decide +kernel
theorem yc170_35 : block (columnOK true (flip 170) yv73 ws angular170) 35 1 = true := by decide +kernel
theorem yc170_36 : block (columnOK true (flip 170) yv73 ws angular170) 36 1 = true := by decide +kernel
theorem yc170_37 : block (columnOK true (flip 170) yv73 ws angular170) 37 1 = true := by decide +kernel
theorem yc170_38 : block (columnOK true (flip 170) yv73 ws angular170) 38 1 = true := by decide +kernel
theorem yc170_39 : block (columnOK true (flip 170) yv73 ws angular170) 39 1 = true := by decide +kernel
theorem yc170_40 : block (columnOK true (flip 170) yv73 ws angular170) 40 1 = true := by decide +kernel
theorem yc170_41 : block (columnOK true (flip 170) yv73 ws angular170) 41 1 = true := by decide +kernel
theorem yc170_42 : block (columnOK true (flip 170) yv73 ws angular170) 42 1 = true := by decide +kernel
theorem yc170_43 : block (columnOK true (flip 170) yv73 ws angular170) 43 1 = true := by decide +kernel
theorem yc170_44 : block (columnOK true (flip 170) yv73 ws angular170) 44 1 = true := by decide +kernel
theorem yc170_45 : block (columnOK true (flip 170) yv73 ws angular170) 45 1 = true := by decide +kernel
theorem yc170_46 : block (columnOK true (flip 170) yv73 ws angular170) 46 1 = true := by decide +kernel
theorem yc170_47 : block (columnOK true (flip 170) yv73 ws angular170) 47 1 = true := by decide +kernel
theorem yc170_48 : block (columnOK true (flip 170) yv73 ws angular170) 48 1 = true := by decide +kernel
theorem yc170_49 : block (columnOK true (flip 170) yv73 ws angular170) 49 1 = true := by decide +kernel
theorem yc170_50 : block (columnOK true (flip 170) yv73 ws angular170) 50 1 = true := by decide +kernel
theorem yc170_51 : block (columnOK true (flip 170) yv73 ws angular170) 51 1 = true := by decide +kernel
theorem yc170_52 : block (columnOK true (flip 170) yv73 ws angular170) 52 1 = true := by decide +kernel
theorem yc170_53 : block (columnOK true (flip 170) yv73 ws angular170) 53 1 = true := by decide +kernel
theorem yc170_54 : block (columnOK true (flip 170) yv73 ws angular170) 54 1 = true := by decide +kernel
theorem yc170_55 : block (columnOK true (flip 170) yv73 ws angular170) 55 1 = true := by decide +kernel
theorem yc170_56 : block (columnOK true (flip 170) yv73 ws angular170) 56 1 = true := by decide +kernel
theorem yc170_57 : block (columnOK true (flip 170) yv73 ws angular170) 57 1 = true := by decide +kernel
theorem yc170_58 : block (columnOK true (flip 170) yv73 ws angular170) 58 1 = true := by decide +kernel
theorem yc170_59 : block (columnOK true (flip 170) yv73 ws angular170) 59 1 = true := by decide +kernel
theorem yc170_60 : block (columnOK true (flip 170) yv73 ws angular170) 60 1 = true := by decide +kernel
theorem yc170 : every (columnOK true (flip 170) yv73 ws angular170) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc170_0 yc170_1 rfl rfl) yc170_2 rfl rfl) yc170_3 rfl rfl) yc170_4 rfl rfl) yc170_5 rfl rfl) yc170_6 rfl rfl) yc170_7 rfl rfl) yc170_8 rfl rfl) yc170_9 rfl rfl) yc170_10 rfl rfl) yc170_11 rfl rfl) yc170_12 rfl rfl) yc170_13 rfl rfl) yc170_14 rfl rfl) yc170_15 rfl rfl) yc170_16 rfl rfl) yc170_17 rfl rfl) yc170_18 rfl rfl) yc170_19 rfl rfl) yc170_20 rfl rfl) yc170_21 rfl rfl) yc170_22 rfl rfl) yc170_23 rfl rfl) yc170_24 rfl rfl) yc170_25 rfl rfl) yc170_26 rfl rfl) yc170_27 rfl rfl) yc170_28 rfl rfl) yc170_29 rfl rfl) yc170_30 rfl rfl) yc170_31 rfl rfl) yc170_32 rfl rfl) yc170_33 rfl rfl) yc170_34 rfl rfl) yc170_35 rfl rfl) yc170_36 rfl rfl) yc170_37 rfl rfl) yc170_38 rfl rfl) yc170_39 rfl rfl) yc170_40 rfl rfl) yc170_41 rfl rfl) yc170_42 rfl rfl) yc170_43 rfl rfl) yc170_44 rfl rfl) yc170_45 rfl rfl) yc170_46 rfl rfl) yc170_47 rfl rfl) yc170_48 rfl rfl) yc170_49 rfl rfl) yc170_50 rfl rfl) yc170_51 rfl rfl) yc170_52 rfl rfl) yc170_53 rfl rfl) yc170_54 rfl rfl) yc170_55 rfl rfl) yc170_56 rfl rfl) yc170_57 rfl rfl) yc170_58 rfl rfl) yc170_59 rfl rfl) yc170_60 rfl rfl)
theorem yl170 : link 1026 true (flip 170) (read b73) yv73 ws angular170 = true :=
  linkFull yt73 yc170 (by decide +kernel)
theorem mid170 : intermediateOK angular170 = true := by decide +kernel
