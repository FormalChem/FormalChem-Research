import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a60 : Data := yReal 60
def b60 : Data := yImag 60
theorem yr60_0 : block (angChecks 60 a60 b60) 0 34 = true := angBlock_to_block 60 a60 b60 0 34 (by decide +kernel)
theorem yr60_1 : block (angChecks 60 a60 b60) 34 34 = true := angBlock_to_block 60 a60 b60 34 34 (by decide +kernel)
theorem yr60_2 : block (angChecks 60 a60 b60) 68 34 = true := angBlock_to_block 60 a60 b60 68 34 (by decide +kernel)
theorem yr60_3 : block (angChecks 60 a60 b60) 102 34 = true := angBlock_to_block 60 a60 b60 102 34 (by decide +kernel)
theorem yr60_4 : block (angChecks 60 a60 b60) 136 34 = true := angBlock_to_block 60 a60 b60 136 34 (by decide +kernel)
theorem yr60_5 : block (angChecks 60 a60 b60) 170 34 = true := angBlock_to_block 60 a60 b60 170 34 (by decide +kernel)
theorem yr60_6 : block (angChecks 60 a60 b60) 204 34 = true := angBlock_to_block 60 a60 b60 204 34 (by decide +kernel)
theorem yr60_7 : block (angChecks 60 a60 b60) 238 34 = true := angBlock_to_block 60 a60 b60 238 34 (by decide +kernel)
theorem yr60_8 : block (angChecks 60 a60 b60) 272 34 = true := angBlock_to_block 60 a60 b60 272 34 (by decide +kernel)
theorem yr60_9 : block (angChecks 60 a60 b60) 306 34 = true := angBlock_to_block 60 a60 b60 306 34 (by decide +kernel)
theorem yr60_10 : block (angChecks 60 a60 b60) 340 34 = true := angBlock_to_block 60 a60 b60 340 34 (by decide +kernel)
theorem yr60_11 : block (angChecks 60 a60 b60) 374 34 = true := angBlock_to_block 60 a60 b60 374 34 (by decide +kernel)
theorem yr60_12 : block (angChecks 60 a60 b60) 408 34 = true := angBlock_to_block 60 a60 b60 408 34 (by decide +kernel)
theorem yr60_13 : block (angChecks 60 a60 b60) 442 34 = true := angBlock_to_block 60 a60 b60 442 34 (by decide +kernel)
theorem yr60_14 : block (angChecks 60 a60 b60) 476 34 = true := angBlock_to_block 60 a60 b60 476 34 (by decide +kernel)
theorem yr60_15 : block (angChecks 60 a60 b60) 510 34 = true := angBlock_to_block 60 a60 b60 510 34 (by decide +kernel)
theorem yr60_16 : block (angChecks 60 a60 b60) 544 34 = true := angBlock_to_block 60 a60 b60 544 34 (by decide +kernel)
theorem yr60_17 : block (angChecks 60 a60 b60) 578 34 = true := angBlock_to_block 60 a60 b60 578 34 (by decide +kernel)
theorem yr60_18 : block (angChecks 60 a60 b60) 612 34 = true := angBlock_to_block 60 a60 b60 612 34 (by decide +kernel)
theorem yr60_19 : block (angChecks 60 a60 b60) 646 34 = true := angBlock_to_block 60 a60 b60 646 34 (by decide +kernel)
theorem yr60_20 : block (angChecks 60 a60 b60) 680 34 = true := angBlock_to_block 60 a60 b60 680 34 (by decide +kernel)
theorem yr60_21 : block (angChecks 60 a60 b60) 714 34 = true := angBlock_to_block 60 a60 b60 714 34 (by decide +kernel)
theorem yr60_22 : block (angChecks 60 a60 b60) 748 34 = true := angBlock_to_block 60 a60 b60 748 34 (by decide +kernel)
theorem yr60_23 : block (angChecks 60 a60 b60) 782 34 = true := angBlock_to_block 60 a60 b60 782 34 (by decide +kernel)
theorem yr60_24 : block (angChecks 60 a60 b60) 816 34 = true := angBlock_to_block 60 a60 b60 816 34 (by decide +kernel)
theorem yr60_25 : block (angChecks 60 a60 b60) 850 34 = true := angBlock_to_block 60 a60 b60 850 34 (by decide +kernel)
theorem yr60_26 : block (angChecks 60 a60 b60) 884 34 = true := angBlock_to_block 60 a60 b60 884 34 (by decide +kernel)
theorem yr60_27 : block (angChecks 60 a60 b60) 918 34 = true := angBlock_to_block 60 a60 b60 918 34 (by decide +kernel)
theorem yr60_28 : block (angChecks 60 a60 b60) 952 34 = true := angBlock_to_block 60 a60 b60 952 34 (by decide +kernel)
theorem yr60_29 : block (angChecks 60 a60 b60) 986 34 = true := angBlock_to_block 60 a60 b60 986 34 (by decide +kernel)
theorem yr60_30 : block (angChecks 60 a60 b60) 1020 6 = true := angBlock_to_block 60 a60 b60 1020 6 (by decide +kernel)
theorem yr60 : angularOK (ycell 60) (read a60) (read b60) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr60_0 yr60_1 rfl rfl) yr60_2 rfl rfl) yr60_3 rfl rfl) yr60_4 rfl rfl) yr60_5 rfl rfl) yr60_6 rfl rfl) yr60_7 rfl rfl) yr60_8 rfl rfl) yr60_9 rfl rfl) yr60_10 rfl rfl) yr60_11 rfl rfl) yr60_12 rfl rfl) yr60_13 rfl rfl) yr60_14 rfl rfl) yr60_15 rfl rfl) yr60_16 rfl rfl) yr60_17 rfl rfl) yr60_18 rfl rfl) yr60_19 rfl rfl) yr60_20 rfl rfl) yr60_21 rfl rfl) yr60_22 rfl rfl) yr60_23 rfl rfl) yr60_24 rfl rfl) yr60_25 rfl rfl) yr60_26 rfl rfl) yr60_27 rfl rfl) yr60_28 rfl rfl) yr60_29 rfl rfl) yr60_30 rfl rfl) (by decide +kernel)

def yv60 : PackedRows := yPacked 60
theorem yt60_0 : block (taylorOK (read b60) yv60) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 0 65 (by decide +kernel)
theorem yt60_1 : block (taylorOK (read b60) yv60) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 65 65 (by decide +kernel)
theorem yt60_2 : block (taylorOK (read b60) yv60) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 130 65 (by decide +kernel)
theorem yt60_3 : block (taylorOK (read b60) yv60) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 195 65 (by decide +kernel)
theorem yt60_4 : block (taylorOK (read b60) yv60) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 260 65 (by decide +kernel)
theorem yt60_5 : block (taylorOK (read b60) yv60) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 325 65 (by decide +kernel)
theorem yt60_6 : block (taylorOK (read b60) yv60) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 390 65 (by decide +kernel)
theorem yt60_7 : block (taylorOK (read b60) yv60) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 455 65 (by decide +kernel)
theorem yt60_8 : block (taylorOK (read b60) yv60) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 520 65 (by decide +kernel)
theorem yt60_9 : block (taylorOK (read b60) yv60) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 585 65 (by decide +kernel)
theorem yt60_10 : block (taylorOK (read b60) yv60) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 650 65 (by decide +kernel)
theorem yt60_11 : block (taylorOK (read b60) yv60) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 715 65 (by decide +kernel)
theorem yt60_12 : block (taylorOK (read b60) yv60) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 780 65 (by decide +kernel)
theorem yt60_13 : block (taylorOK (read b60) yv60) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 845 65 (by decide +kernel)
theorem yt60_14 : block (taylorOK (read b60) yv60) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 910 65 (by decide +kernel)
theorem yt60_15 : block (taylorOK (read b60) yv60) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b60 yv60 975 51 (by decide +kernel)
theorem yt60 : every (taylorOK (read b60) yv60) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt60_0 yt60_1 rfl rfl) yt60_2 rfl rfl) yt60_3 rfl rfl) yt60_4 rfl rfl) yt60_5 rfl rfl) yt60_6 rfl rfl) yt60_7 rfl rfl) yt60_8 rfl rfl) yt60_9 rfl rfl) yt60_10 rfl rfl) yt60_11 rfl rfl) yt60_12 rfl rfl) yt60_13 rfl rfl) yt60_14 rfl rfl) yt60_15 rfl rfl)
theorem yc60_0 : block (columnOK true (flip 60) yv60 ws angular60) 0 1 = true := by decide +kernel
theorem yc60_1 : block (columnOK true (flip 60) yv60 ws angular60) 1 1 = true := by decide +kernel
theorem yc60_2 : block (columnOK true (flip 60) yv60 ws angular60) 2 1 = true := by decide +kernel
theorem yc60_3 : block (columnOK true (flip 60) yv60 ws angular60) 3 1 = true := by decide +kernel
theorem yc60_4 : block (columnOK true (flip 60) yv60 ws angular60) 4 1 = true := by decide +kernel
theorem yc60_5 : block (columnOK true (flip 60) yv60 ws angular60) 5 1 = true := by decide +kernel
theorem yc60_6 : block (columnOK true (flip 60) yv60 ws angular60) 6 1 = true := by decide +kernel
theorem yc60_7 : block (columnOK true (flip 60) yv60 ws angular60) 7 1 = true := by decide +kernel
theorem yc60_8 : block (columnOK true (flip 60) yv60 ws angular60) 8 1 = true := by decide +kernel
theorem yc60_9 : block (columnOK true (flip 60) yv60 ws angular60) 9 1 = true := by decide +kernel
theorem yc60_10 : block (columnOK true (flip 60) yv60 ws angular60) 10 1 = true := by decide +kernel
theorem yc60_11 : block (columnOK true (flip 60) yv60 ws angular60) 11 1 = true := by decide +kernel
theorem yc60_12 : block (columnOK true (flip 60) yv60 ws angular60) 12 1 = true := by decide +kernel
theorem yc60_13 : block (columnOK true (flip 60) yv60 ws angular60) 13 1 = true := by decide +kernel
theorem yc60_14 : block (columnOK true (flip 60) yv60 ws angular60) 14 1 = true := by decide +kernel
theorem yc60_15 : block (columnOK true (flip 60) yv60 ws angular60) 15 1 = true := by decide +kernel
theorem yc60_16 : block (columnOK true (flip 60) yv60 ws angular60) 16 1 = true := by decide +kernel
theorem yc60_17 : block (columnOK true (flip 60) yv60 ws angular60) 17 1 = true := by decide +kernel
theorem yc60_18 : block (columnOK true (flip 60) yv60 ws angular60) 18 1 = true := by decide +kernel
theorem yc60_19 : block (columnOK true (flip 60) yv60 ws angular60) 19 1 = true := by decide +kernel
theorem yc60_20 : block (columnOK true (flip 60) yv60 ws angular60) 20 1 = true := by decide +kernel
theorem yc60_21 : block (columnOK true (flip 60) yv60 ws angular60) 21 1 = true := by decide +kernel
theorem yc60_22 : block (columnOK true (flip 60) yv60 ws angular60) 22 1 = true := by decide +kernel
theorem yc60_23 : block (columnOK true (flip 60) yv60 ws angular60) 23 1 = true := by decide +kernel
theorem yc60_24 : block (columnOK true (flip 60) yv60 ws angular60) 24 1 = true := by decide +kernel
theorem yc60_25 : block (columnOK true (flip 60) yv60 ws angular60) 25 1 = true := by decide +kernel
theorem yc60_26 : block (columnOK true (flip 60) yv60 ws angular60) 26 1 = true := by decide +kernel
theorem yc60_27 : block (columnOK true (flip 60) yv60 ws angular60) 27 1 = true := by decide +kernel
theorem yc60_28 : block (columnOK true (flip 60) yv60 ws angular60) 28 1 = true := by decide +kernel
theorem yc60_29 : block (columnOK true (flip 60) yv60 ws angular60) 29 1 = true := by decide +kernel
theorem yc60_30 : block (columnOK true (flip 60) yv60 ws angular60) 30 1 = true := by decide +kernel
theorem yc60_31 : block (columnOK true (flip 60) yv60 ws angular60) 31 1 = true := by decide +kernel
theorem yc60_32 : block (columnOK true (flip 60) yv60 ws angular60) 32 1 = true := by decide +kernel
theorem yc60_33 : block (columnOK true (flip 60) yv60 ws angular60) 33 1 = true := by decide +kernel
theorem yc60_34 : block (columnOK true (flip 60) yv60 ws angular60) 34 1 = true := by decide +kernel
theorem yc60_35 : block (columnOK true (flip 60) yv60 ws angular60) 35 1 = true := by decide +kernel
theorem yc60_36 : block (columnOK true (flip 60) yv60 ws angular60) 36 1 = true := by decide +kernel
theorem yc60_37 : block (columnOK true (flip 60) yv60 ws angular60) 37 1 = true := by decide +kernel
theorem yc60_38 : block (columnOK true (flip 60) yv60 ws angular60) 38 1 = true := by decide +kernel
theorem yc60_39 : block (columnOK true (flip 60) yv60 ws angular60) 39 1 = true := by decide +kernel
theorem yc60_40 : block (columnOK true (flip 60) yv60 ws angular60) 40 1 = true := by decide +kernel
theorem yc60_41 : block (columnOK true (flip 60) yv60 ws angular60) 41 1 = true := by decide +kernel
theorem yc60_42 : block (columnOK true (flip 60) yv60 ws angular60) 42 1 = true := by decide +kernel
theorem yc60_43 : block (columnOK true (flip 60) yv60 ws angular60) 43 1 = true := by decide +kernel
theorem yc60_44 : block (columnOK true (flip 60) yv60 ws angular60) 44 1 = true := by decide +kernel
theorem yc60_45 : block (columnOK true (flip 60) yv60 ws angular60) 45 1 = true := by decide +kernel
theorem yc60_46 : block (columnOK true (flip 60) yv60 ws angular60) 46 1 = true := by decide +kernel
theorem yc60_47 : block (columnOK true (flip 60) yv60 ws angular60) 47 1 = true := by decide +kernel
theorem yc60_48 : block (columnOK true (flip 60) yv60 ws angular60) 48 1 = true := by decide +kernel
theorem yc60_49 : block (columnOK true (flip 60) yv60 ws angular60) 49 1 = true := by decide +kernel
theorem yc60_50 : block (columnOK true (flip 60) yv60 ws angular60) 50 1 = true := by decide +kernel
theorem yc60_51 : block (columnOK true (flip 60) yv60 ws angular60) 51 1 = true := by decide +kernel
theorem yc60_52 : block (columnOK true (flip 60) yv60 ws angular60) 52 1 = true := by decide +kernel
theorem yc60_53 : block (columnOK true (flip 60) yv60 ws angular60) 53 1 = true := by decide +kernel
theorem yc60_54 : block (columnOK true (flip 60) yv60 ws angular60) 54 1 = true := by decide +kernel
theorem yc60_55 : block (columnOK true (flip 60) yv60 ws angular60) 55 1 = true := by decide +kernel
theorem yc60_56 : block (columnOK true (flip 60) yv60 ws angular60) 56 1 = true := by decide +kernel
theorem yc60_57 : block (columnOK true (flip 60) yv60 ws angular60) 57 1 = true := by decide +kernel
theorem yc60_58 : block (columnOK true (flip 60) yv60 ws angular60) 58 1 = true := by decide +kernel
theorem yc60_59 : block (columnOK true (flip 60) yv60 ws angular60) 59 1 = true := by decide +kernel
theorem yc60_60 : block (columnOK true (flip 60) yv60 ws angular60) 60 1 = true := by decide +kernel
theorem yc60 : every (columnOK true (flip 60) yv60 ws angular60) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc60_0 yc60_1 rfl rfl) yc60_2 rfl rfl) yc60_3 rfl rfl) yc60_4 rfl rfl) yc60_5 rfl rfl) yc60_6 rfl rfl) yc60_7 rfl rfl) yc60_8 rfl rfl) yc60_9 rfl rfl) yc60_10 rfl rfl) yc60_11 rfl rfl) yc60_12 rfl rfl) yc60_13 rfl rfl) yc60_14 rfl rfl) yc60_15 rfl rfl) yc60_16 rfl rfl) yc60_17 rfl rfl) yc60_18 rfl rfl) yc60_19 rfl rfl) yc60_20 rfl rfl) yc60_21 rfl rfl) yc60_22 rfl rfl) yc60_23 rfl rfl) yc60_24 rfl rfl) yc60_25 rfl rfl) yc60_26 rfl rfl) yc60_27 rfl rfl) yc60_28 rfl rfl) yc60_29 rfl rfl) yc60_30 rfl rfl) yc60_31 rfl rfl) yc60_32 rfl rfl) yc60_33 rfl rfl) yc60_34 rfl rfl) yc60_35 rfl rfl) yc60_36 rfl rfl) yc60_37 rfl rfl) yc60_38 rfl rfl) yc60_39 rfl rfl) yc60_40 rfl rfl) yc60_41 rfl rfl) yc60_42 rfl rfl) yc60_43 rfl rfl) yc60_44 rfl rfl) yc60_45 rfl rfl) yc60_46 rfl rfl) yc60_47 rfl rfl) yc60_48 rfl rfl) yc60_49 rfl rfl) yc60_50 rfl rfl) yc60_51 rfl rfl) yc60_52 rfl rfl) yc60_53 rfl rfl) yc60_54 rfl rfl) yc60_55 rfl rfl) yc60_56 rfl rfl) yc60_57 rfl rfl) yc60_58 rfl rfl) yc60_59 rfl rfl) yc60_60 rfl rfl)
theorem yl60 : link 1026 true (flip 60) (read b60) yv60 ws angular60 = true :=
  linkFull yt60 yc60 (by decide +kernel)
theorem mid60 : intermediateOK angular60 = true := by decide +kernel
theorem yc157_0 : block (columnOK true (flip 157) yv60 ws angular157) 0 1 = true := by decide +kernel
theorem yc157_1 : block (columnOK true (flip 157) yv60 ws angular157) 1 1 = true := by decide +kernel
theorem yc157_2 : block (columnOK true (flip 157) yv60 ws angular157) 2 1 = true := by decide +kernel
theorem yc157_3 : block (columnOK true (flip 157) yv60 ws angular157) 3 1 = true := by decide +kernel
theorem yc157_4 : block (columnOK true (flip 157) yv60 ws angular157) 4 1 = true := by decide +kernel
theorem yc157_5 : block (columnOK true (flip 157) yv60 ws angular157) 5 1 = true := by decide +kernel
theorem yc157_6 : block (columnOK true (flip 157) yv60 ws angular157) 6 1 = true := by decide +kernel
theorem yc157_7 : block (columnOK true (flip 157) yv60 ws angular157) 7 1 = true := by decide +kernel
theorem yc157_8 : block (columnOK true (flip 157) yv60 ws angular157) 8 1 = true := by decide +kernel
theorem yc157_9 : block (columnOK true (flip 157) yv60 ws angular157) 9 1 = true := by decide +kernel
theorem yc157_10 : block (columnOK true (flip 157) yv60 ws angular157) 10 1 = true := by decide +kernel
theorem yc157_11 : block (columnOK true (flip 157) yv60 ws angular157) 11 1 = true := by decide +kernel
theorem yc157_12 : block (columnOK true (flip 157) yv60 ws angular157) 12 1 = true := by decide +kernel
theorem yc157_13 : block (columnOK true (flip 157) yv60 ws angular157) 13 1 = true := by decide +kernel
theorem yc157_14 : block (columnOK true (flip 157) yv60 ws angular157) 14 1 = true := by decide +kernel
theorem yc157_15 : block (columnOK true (flip 157) yv60 ws angular157) 15 1 = true := by decide +kernel
theorem yc157_16 : block (columnOK true (flip 157) yv60 ws angular157) 16 1 = true := by decide +kernel
theorem yc157_17 : block (columnOK true (flip 157) yv60 ws angular157) 17 1 = true := by decide +kernel
theorem yc157_18 : block (columnOK true (flip 157) yv60 ws angular157) 18 1 = true := by decide +kernel
theorem yc157_19 : block (columnOK true (flip 157) yv60 ws angular157) 19 1 = true := by decide +kernel
theorem yc157_20 : block (columnOK true (flip 157) yv60 ws angular157) 20 1 = true := by decide +kernel
theorem yc157_21 : block (columnOK true (flip 157) yv60 ws angular157) 21 1 = true := by decide +kernel
theorem yc157_22 : block (columnOK true (flip 157) yv60 ws angular157) 22 1 = true := by decide +kernel
theorem yc157_23 : block (columnOK true (flip 157) yv60 ws angular157) 23 1 = true := by decide +kernel
theorem yc157_24 : block (columnOK true (flip 157) yv60 ws angular157) 24 1 = true := by decide +kernel
theorem yc157_25 : block (columnOK true (flip 157) yv60 ws angular157) 25 1 = true := by decide +kernel
theorem yc157_26 : block (columnOK true (flip 157) yv60 ws angular157) 26 1 = true := by decide +kernel
theorem yc157_27 : block (columnOK true (flip 157) yv60 ws angular157) 27 1 = true := by decide +kernel
theorem yc157_28 : block (columnOK true (flip 157) yv60 ws angular157) 28 1 = true := by decide +kernel
theorem yc157_29 : block (columnOK true (flip 157) yv60 ws angular157) 29 1 = true := by decide +kernel
theorem yc157_30 : block (columnOK true (flip 157) yv60 ws angular157) 30 1 = true := by decide +kernel
theorem yc157_31 : block (columnOK true (flip 157) yv60 ws angular157) 31 1 = true := by decide +kernel
theorem yc157_32 : block (columnOK true (flip 157) yv60 ws angular157) 32 1 = true := by decide +kernel
theorem yc157_33 : block (columnOK true (flip 157) yv60 ws angular157) 33 1 = true := by decide +kernel
theorem yc157_34 : block (columnOK true (flip 157) yv60 ws angular157) 34 1 = true := by decide +kernel
theorem yc157_35 : block (columnOK true (flip 157) yv60 ws angular157) 35 1 = true := by decide +kernel
theorem yc157_36 : block (columnOK true (flip 157) yv60 ws angular157) 36 1 = true := by decide +kernel
theorem yc157_37 : block (columnOK true (flip 157) yv60 ws angular157) 37 1 = true := by decide +kernel
theorem yc157_38 : block (columnOK true (flip 157) yv60 ws angular157) 38 1 = true := by decide +kernel
theorem yc157_39 : block (columnOK true (flip 157) yv60 ws angular157) 39 1 = true := by decide +kernel
theorem yc157_40 : block (columnOK true (flip 157) yv60 ws angular157) 40 1 = true := by decide +kernel
theorem yc157_41 : block (columnOK true (flip 157) yv60 ws angular157) 41 1 = true := by decide +kernel
theorem yc157_42 : block (columnOK true (flip 157) yv60 ws angular157) 42 1 = true := by decide +kernel
theorem yc157_43 : block (columnOK true (flip 157) yv60 ws angular157) 43 1 = true := by decide +kernel
theorem yc157_44 : block (columnOK true (flip 157) yv60 ws angular157) 44 1 = true := by decide +kernel
theorem yc157_45 : block (columnOK true (flip 157) yv60 ws angular157) 45 1 = true := by decide +kernel
theorem yc157_46 : block (columnOK true (flip 157) yv60 ws angular157) 46 1 = true := by decide +kernel
theorem yc157_47 : block (columnOK true (flip 157) yv60 ws angular157) 47 1 = true := by decide +kernel
theorem yc157_48 : block (columnOK true (flip 157) yv60 ws angular157) 48 1 = true := by decide +kernel
theorem yc157_49 : block (columnOK true (flip 157) yv60 ws angular157) 49 1 = true := by decide +kernel
theorem yc157_50 : block (columnOK true (flip 157) yv60 ws angular157) 50 1 = true := by decide +kernel
theorem yc157_51 : block (columnOK true (flip 157) yv60 ws angular157) 51 1 = true := by decide +kernel
theorem yc157_52 : block (columnOK true (flip 157) yv60 ws angular157) 52 1 = true := by decide +kernel
theorem yc157_53 : block (columnOK true (flip 157) yv60 ws angular157) 53 1 = true := by decide +kernel
theorem yc157_54 : block (columnOK true (flip 157) yv60 ws angular157) 54 1 = true := by decide +kernel
theorem yc157_55 : block (columnOK true (flip 157) yv60 ws angular157) 55 1 = true := by decide +kernel
theorem yc157_56 : block (columnOK true (flip 157) yv60 ws angular157) 56 1 = true := by decide +kernel
theorem yc157_57 : block (columnOK true (flip 157) yv60 ws angular157) 57 1 = true := by decide +kernel
theorem yc157_58 : block (columnOK true (flip 157) yv60 ws angular157) 58 1 = true := by decide +kernel
theorem yc157_59 : block (columnOK true (flip 157) yv60 ws angular157) 59 1 = true := by decide +kernel
theorem yc157_60 : block (columnOK true (flip 157) yv60 ws angular157) 60 1 = true := by decide +kernel
theorem yc157 : every (columnOK true (flip 157) yv60 ws angular157) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc157_0 yc157_1 rfl rfl) yc157_2 rfl rfl) yc157_3 rfl rfl) yc157_4 rfl rfl) yc157_5 rfl rfl) yc157_6 rfl rfl) yc157_7 rfl rfl) yc157_8 rfl rfl) yc157_9 rfl rfl) yc157_10 rfl rfl) yc157_11 rfl rfl) yc157_12 rfl rfl) yc157_13 rfl rfl) yc157_14 rfl rfl) yc157_15 rfl rfl) yc157_16 rfl rfl) yc157_17 rfl rfl) yc157_18 rfl rfl) yc157_19 rfl rfl) yc157_20 rfl rfl) yc157_21 rfl rfl) yc157_22 rfl rfl) yc157_23 rfl rfl) yc157_24 rfl rfl) yc157_25 rfl rfl) yc157_26 rfl rfl) yc157_27 rfl rfl) yc157_28 rfl rfl) yc157_29 rfl rfl) yc157_30 rfl rfl) yc157_31 rfl rfl) yc157_32 rfl rfl) yc157_33 rfl rfl) yc157_34 rfl rfl) yc157_35 rfl rfl) yc157_36 rfl rfl) yc157_37 rfl rfl) yc157_38 rfl rfl) yc157_39 rfl rfl) yc157_40 rfl rfl) yc157_41 rfl rfl) yc157_42 rfl rfl) yc157_43 rfl rfl) yc157_44 rfl rfl) yc157_45 rfl rfl) yc157_46 rfl rfl) yc157_47 rfl rfl) yc157_48 rfl rfl) yc157_49 rfl rfl) yc157_50 rfl rfl) yc157_51 rfl rfl) yc157_52 rfl rfl) yc157_53 rfl rfl) yc157_54 rfl rfl) yc157_55 rfl rfl) yc157_56 rfl rfl) yc157_57 rfl rfl) yc157_58 rfl rfl) yc157_59 rfl rfl) yc157_60 rfl rfl)
theorem yl157 : link 1026 true (flip 157) (read b60) yv60 ws angular157 = true :=
  linkFull yt60 yc157 (by decide +kernel)
theorem mid157 : intermediateOK angular157 = true := by decide +kernel
