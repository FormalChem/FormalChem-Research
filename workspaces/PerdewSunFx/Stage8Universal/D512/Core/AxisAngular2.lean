import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a2 : Data := yReal 2
def b2 : Data := yImag 2
theorem yr2_0 : block (angChecks 2 a2 b2) 0 34 = true := angBlock_to_block 2 a2 b2 0 34 (by decide +kernel)
theorem yr2_1 : block (angChecks 2 a2 b2) 34 34 = true := angBlock_to_block 2 a2 b2 34 34 (by decide +kernel)
theorem yr2_2 : block (angChecks 2 a2 b2) 68 34 = true := angBlock_to_block 2 a2 b2 68 34 (by decide +kernel)
theorem yr2_3 : block (angChecks 2 a2 b2) 102 34 = true := angBlock_to_block 2 a2 b2 102 34 (by decide +kernel)
theorem yr2_4 : block (angChecks 2 a2 b2) 136 34 = true := angBlock_to_block 2 a2 b2 136 34 (by decide +kernel)
theorem yr2_5 : block (angChecks 2 a2 b2) 170 34 = true := angBlock_to_block 2 a2 b2 170 34 (by decide +kernel)
theorem yr2_6 : block (angChecks 2 a2 b2) 204 34 = true := angBlock_to_block 2 a2 b2 204 34 (by decide +kernel)
theorem yr2_7 : block (angChecks 2 a2 b2) 238 34 = true := angBlock_to_block 2 a2 b2 238 34 (by decide +kernel)
theorem yr2_8 : block (angChecks 2 a2 b2) 272 34 = true := angBlock_to_block 2 a2 b2 272 34 (by decide +kernel)
theorem yr2_9 : block (angChecks 2 a2 b2) 306 34 = true := angBlock_to_block 2 a2 b2 306 34 (by decide +kernel)
theorem yr2_10 : block (angChecks 2 a2 b2) 340 34 = true := angBlock_to_block 2 a2 b2 340 34 (by decide +kernel)
theorem yr2_11 : block (angChecks 2 a2 b2) 374 34 = true := angBlock_to_block 2 a2 b2 374 34 (by decide +kernel)
theorem yr2_12 : block (angChecks 2 a2 b2) 408 34 = true := angBlock_to_block 2 a2 b2 408 34 (by decide +kernel)
theorem yr2_13 : block (angChecks 2 a2 b2) 442 34 = true := angBlock_to_block 2 a2 b2 442 34 (by decide +kernel)
theorem yr2_14 : block (angChecks 2 a2 b2) 476 34 = true := angBlock_to_block 2 a2 b2 476 34 (by decide +kernel)
theorem yr2_15 : block (angChecks 2 a2 b2) 510 34 = true := angBlock_to_block 2 a2 b2 510 34 (by decide +kernel)
theorem yr2_16 : block (angChecks 2 a2 b2) 544 34 = true := angBlock_to_block 2 a2 b2 544 34 (by decide +kernel)
theorem yr2_17 : block (angChecks 2 a2 b2) 578 34 = true := angBlock_to_block 2 a2 b2 578 34 (by decide +kernel)
theorem yr2_18 : block (angChecks 2 a2 b2) 612 34 = true := angBlock_to_block 2 a2 b2 612 34 (by decide +kernel)
theorem yr2_19 : block (angChecks 2 a2 b2) 646 34 = true := angBlock_to_block 2 a2 b2 646 34 (by decide +kernel)
theorem yr2_20 : block (angChecks 2 a2 b2) 680 34 = true := angBlock_to_block 2 a2 b2 680 34 (by decide +kernel)
theorem yr2_21 : block (angChecks 2 a2 b2) 714 34 = true := angBlock_to_block 2 a2 b2 714 34 (by decide +kernel)
theorem yr2_22 : block (angChecks 2 a2 b2) 748 34 = true := angBlock_to_block 2 a2 b2 748 34 (by decide +kernel)
theorem yr2_23 : block (angChecks 2 a2 b2) 782 34 = true := angBlock_to_block 2 a2 b2 782 34 (by decide +kernel)
theorem yr2_24 : block (angChecks 2 a2 b2) 816 34 = true := angBlock_to_block 2 a2 b2 816 34 (by decide +kernel)
theorem yr2_25 : block (angChecks 2 a2 b2) 850 34 = true := angBlock_to_block 2 a2 b2 850 34 (by decide +kernel)
theorem yr2_26 : block (angChecks 2 a2 b2) 884 34 = true := angBlock_to_block 2 a2 b2 884 34 (by decide +kernel)
theorem yr2_27 : block (angChecks 2 a2 b2) 918 34 = true := angBlock_to_block 2 a2 b2 918 34 (by decide +kernel)
theorem yr2_28 : block (angChecks 2 a2 b2) 952 34 = true := angBlock_to_block 2 a2 b2 952 34 (by decide +kernel)
theorem yr2_29 : block (angChecks 2 a2 b2) 986 34 = true := angBlock_to_block 2 a2 b2 986 34 (by decide +kernel)
theorem yr2_30 : block (angChecks 2 a2 b2) 1020 6 = true := angBlock_to_block 2 a2 b2 1020 6 (by decide +kernel)
theorem yr2 : angularOK (ycell 2) (read a2) (read b2) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr2_0 yr2_1 rfl rfl) yr2_2 rfl rfl) yr2_3 rfl rfl) yr2_4 rfl rfl) yr2_5 rfl rfl) yr2_6 rfl rfl) yr2_7 rfl rfl) yr2_8 rfl rfl) yr2_9 rfl rfl) yr2_10 rfl rfl) yr2_11 rfl rfl) yr2_12 rfl rfl) yr2_13 rfl rfl) yr2_14 rfl rfl) yr2_15 rfl rfl) yr2_16 rfl rfl) yr2_17 rfl rfl) yr2_18 rfl rfl) yr2_19 rfl rfl) yr2_20 rfl rfl) yr2_21 rfl rfl) yr2_22 rfl rfl) yr2_23 rfl rfl) yr2_24 rfl rfl) yr2_25 rfl rfl) yr2_26 rfl rfl) yr2_27 rfl rfl) yr2_28 rfl rfl) yr2_29 rfl rfl) yr2_30 rfl rfl) (by decide +kernel)

def yv2 : PackedRows := yPacked 2
theorem yt2_0 : block (taylorOK (read b2) yv2) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 0 65 (by decide +kernel)
theorem yt2_1 : block (taylorOK (read b2) yv2) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 65 65 (by decide +kernel)
theorem yt2_2 : block (taylorOK (read b2) yv2) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 130 65 (by decide +kernel)
theorem yt2_3 : block (taylorOK (read b2) yv2) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 195 65 (by decide +kernel)
theorem yt2_4 : block (taylorOK (read b2) yv2) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 260 65 (by decide +kernel)
theorem yt2_5 : block (taylorOK (read b2) yv2) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 325 65 (by decide +kernel)
theorem yt2_6 : block (taylorOK (read b2) yv2) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 390 65 (by decide +kernel)
theorem yt2_7 : block (taylorOK (read b2) yv2) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 455 65 (by decide +kernel)
theorem yt2_8 : block (taylorOK (read b2) yv2) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 520 65 (by decide +kernel)
theorem yt2_9 : block (taylorOK (read b2) yv2) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 585 65 (by decide +kernel)
theorem yt2_10 : block (taylorOK (read b2) yv2) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 650 65 (by decide +kernel)
theorem yt2_11 : block (taylorOK (read b2) yv2) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 715 65 (by decide +kernel)
theorem yt2_12 : block (taylorOK (read b2) yv2) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 780 65 (by decide +kernel)
theorem yt2_13 : block (taylorOK (read b2) yv2) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 845 65 (by decide +kernel)
theorem yt2_14 : block (taylorOK (read b2) yv2) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 910 65 (by decide +kernel)
theorem yt2_15 : block (taylorOK (read b2) yv2) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b2 yv2 975 51 (by decide +kernel)
theorem yt2 : every (taylorOK (read b2) yv2) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt2_0 yt2_1 rfl rfl) yt2_2 rfl rfl) yt2_3 rfl rfl) yt2_4 rfl rfl) yt2_5 rfl rfl) yt2_6 rfl rfl) yt2_7 rfl rfl) yt2_8 rfl rfl) yt2_9 rfl rfl) yt2_10 rfl rfl) yt2_11 rfl rfl) yt2_12 rfl rfl) yt2_13 rfl rfl) yt2_14 rfl rfl) yt2_15 rfl rfl)
theorem yc2_0 : block (columnOK true (flip 2) yv2 ws angular2) 0 1 = true := by decide +kernel
theorem yc2_1 : block (columnOK true (flip 2) yv2 ws angular2) 1 1 = true := by decide +kernel
theorem yc2_2 : block (columnOK true (flip 2) yv2 ws angular2) 2 1 = true := by decide +kernel
theorem yc2_3 : block (columnOK true (flip 2) yv2 ws angular2) 3 1 = true := by decide +kernel
theorem yc2_4 : block (columnOK true (flip 2) yv2 ws angular2) 4 1 = true := by decide +kernel
theorem yc2_5 : block (columnOK true (flip 2) yv2 ws angular2) 5 1 = true := by decide +kernel
theorem yc2_6 : block (columnOK true (flip 2) yv2 ws angular2) 6 1 = true := by decide +kernel
theorem yc2_7 : block (columnOK true (flip 2) yv2 ws angular2) 7 1 = true := by decide +kernel
theorem yc2_8 : block (columnOK true (flip 2) yv2 ws angular2) 8 1 = true := by decide +kernel
theorem yc2_9 : block (columnOK true (flip 2) yv2 ws angular2) 9 1 = true := by decide +kernel
theorem yc2_10 : block (columnOK true (flip 2) yv2 ws angular2) 10 1 = true := by decide +kernel
theorem yc2_11 : block (columnOK true (flip 2) yv2 ws angular2) 11 1 = true := by decide +kernel
theorem yc2_12 : block (columnOK true (flip 2) yv2 ws angular2) 12 1 = true := by decide +kernel
theorem yc2_13 : block (columnOK true (flip 2) yv2 ws angular2) 13 1 = true := by decide +kernel
theorem yc2_14 : block (columnOK true (flip 2) yv2 ws angular2) 14 1 = true := by decide +kernel
theorem yc2_15 : block (columnOK true (flip 2) yv2 ws angular2) 15 1 = true := by decide +kernel
theorem yc2_16 : block (columnOK true (flip 2) yv2 ws angular2) 16 1 = true := by decide +kernel
theorem yc2_17 : block (columnOK true (flip 2) yv2 ws angular2) 17 1 = true := by decide +kernel
theorem yc2_18 : block (columnOK true (flip 2) yv2 ws angular2) 18 1 = true := by decide +kernel
theorem yc2_19 : block (columnOK true (flip 2) yv2 ws angular2) 19 1 = true := by decide +kernel
theorem yc2_20 : block (columnOK true (flip 2) yv2 ws angular2) 20 1 = true := by decide +kernel
theorem yc2_21 : block (columnOK true (flip 2) yv2 ws angular2) 21 1 = true := by decide +kernel
theorem yc2_22 : block (columnOK true (flip 2) yv2 ws angular2) 22 1 = true := by decide +kernel
theorem yc2_23 : block (columnOK true (flip 2) yv2 ws angular2) 23 1 = true := by decide +kernel
theorem yc2_24 : block (columnOK true (flip 2) yv2 ws angular2) 24 1 = true := by decide +kernel
theorem yc2_25 : block (columnOK true (flip 2) yv2 ws angular2) 25 1 = true := by decide +kernel
theorem yc2_26 : block (columnOK true (flip 2) yv2 ws angular2) 26 1 = true := by decide +kernel
theorem yc2_27 : block (columnOK true (flip 2) yv2 ws angular2) 27 1 = true := by decide +kernel
theorem yc2_28 : block (columnOK true (flip 2) yv2 ws angular2) 28 1 = true := by decide +kernel
theorem yc2_29 : block (columnOK true (flip 2) yv2 ws angular2) 29 1 = true := by decide +kernel
theorem yc2_30 : block (columnOK true (flip 2) yv2 ws angular2) 30 1 = true := by decide +kernel
theorem yc2_31 : block (columnOK true (flip 2) yv2 ws angular2) 31 1 = true := by decide +kernel
theorem yc2_32 : block (columnOK true (flip 2) yv2 ws angular2) 32 1 = true := by decide +kernel
theorem yc2_33 : block (columnOK true (flip 2) yv2 ws angular2) 33 1 = true := by decide +kernel
theorem yc2_34 : block (columnOK true (flip 2) yv2 ws angular2) 34 1 = true := by decide +kernel
theorem yc2_35 : block (columnOK true (flip 2) yv2 ws angular2) 35 1 = true := by decide +kernel
theorem yc2_36 : block (columnOK true (flip 2) yv2 ws angular2) 36 1 = true := by decide +kernel
theorem yc2_37 : block (columnOK true (flip 2) yv2 ws angular2) 37 1 = true := by decide +kernel
theorem yc2_38 : block (columnOK true (flip 2) yv2 ws angular2) 38 1 = true := by decide +kernel
theorem yc2_39 : block (columnOK true (flip 2) yv2 ws angular2) 39 1 = true := by decide +kernel
theorem yc2_40 : block (columnOK true (flip 2) yv2 ws angular2) 40 1 = true := by decide +kernel
theorem yc2_41 : block (columnOK true (flip 2) yv2 ws angular2) 41 1 = true := by decide +kernel
theorem yc2_42 : block (columnOK true (flip 2) yv2 ws angular2) 42 1 = true := by decide +kernel
theorem yc2_43 : block (columnOK true (flip 2) yv2 ws angular2) 43 1 = true := by decide +kernel
theorem yc2_44 : block (columnOK true (flip 2) yv2 ws angular2) 44 1 = true := by decide +kernel
theorem yc2_45 : block (columnOK true (flip 2) yv2 ws angular2) 45 1 = true := by decide +kernel
theorem yc2_46 : block (columnOK true (flip 2) yv2 ws angular2) 46 1 = true := by decide +kernel
theorem yc2_47 : block (columnOK true (flip 2) yv2 ws angular2) 47 1 = true := by decide +kernel
theorem yc2_48 : block (columnOK true (flip 2) yv2 ws angular2) 48 1 = true := by decide +kernel
theorem yc2_49 : block (columnOK true (flip 2) yv2 ws angular2) 49 1 = true := by decide +kernel
theorem yc2_50 : block (columnOK true (flip 2) yv2 ws angular2) 50 1 = true := by decide +kernel
theorem yc2_51 : block (columnOK true (flip 2) yv2 ws angular2) 51 1 = true := by decide +kernel
theorem yc2_52 : block (columnOK true (flip 2) yv2 ws angular2) 52 1 = true := by decide +kernel
theorem yc2_53 : block (columnOK true (flip 2) yv2 ws angular2) 53 1 = true := by decide +kernel
theorem yc2_54 : block (columnOK true (flip 2) yv2 ws angular2) 54 1 = true := by decide +kernel
theorem yc2_55 : block (columnOK true (flip 2) yv2 ws angular2) 55 1 = true := by decide +kernel
theorem yc2_56 : block (columnOK true (flip 2) yv2 ws angular2) 56 1 = true := by decide +kernel
theorem yc2_57 : block (columnOK true (flip 2) yv2 ws angular2) 57 1 = true := by decide +kernel
theorem yc2_58 : block (columnOK true (flip 2) yv2 ws angular2) 58 1 = true := by decide +kernel
theorem yc2_59 : block (columnOK true (flip 2) yv2 ws angular2) 59 1 = true := by decide +kernel
theorem yc2_60 : block (columnOK true (flip 2) yv2 ws angular2) 60 1 = true := by decide +kernel
theorem yc2 : every (columnOK true (flip 2) yv2 ws angular2) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc2_0 yc2_1 rfl rfl) yc2_2 rfl rfl) yc2_3 rfl rfl) yc2_4 rfl rfl) yc2_5 rfl rfl) yc2_6 rfl rfl) yc2_7 rfl rfl) yc2_8 rfl rfl) yc2_9 rfl rfl) yc2_10 rfl rfl) yc2_11 rfl rfl) yc2_12 rfl rfl) yc2_13 rfl rfl) yc2_14 rfl rfl) yc2_15 rfl rfl) yc2_16 rfl rfl) yc2_17 rfl rfl) yc2_18 rfl rfl) yc2_19 rfl rfl) yc2_20 rfl rfl) yc2_21 rfl rfl) yc2_22 rfl rfl) yc2_23 rfl rfl) yc2_24 rfl rfl) yc2_25 rfl rfl) yc2_26 rfl rfl) yc2_27 rfl rfl) yc2_28 rfl rfl) yc2_29 rfl rfl) yc2_30 rfl rfl) yc2_31 rfl rfl) yc2_32 rfl rfl) yc2_33 rfl rfl) yc2_34 rfl rfl) yc2_35 rfl rfl) yc2_36 rfl rfl) yc2_37 rfl rfl) yc2_38 rfl rfl) yc2_39 rfl rfl) yc2_40 rfl rfl) yc2_41 rfl rfl) yc2_42 rfl rfl) yc2_43 rfl rfl) yc2_44 rfl rfl) yc2_45 rfl rfl) yc2_46 rfl rfl) yc2_47 rfl rfl) yc2_48 rfl rfl) yc2_49 rfl rfl) yc2_50 rfl rfl) yc2_51 rfl rfl) yc2_52 rfl rfl) yc2_53 rfl rfl) yc2_54 rfl rfl) yc2_55 rfl rfl) yc2_56 rfl rfl) yc2_57 rfl rfl) yc2_58 rfl rfl) yc2_59 rfl rfl) yc2_60 rfl rfl)
theorem yl2 : link 1026 true (flip 2) (read b2) yv2 ws angular2 = true :=
  linkFull yt2 yc2 (by decide +kernel)
theorem mid2 : intermediateOK angular2 = true := by decide +kernel
theorem yc99_0 : block (columnOK true (flip 99) yv2 ws angular99) 0 1 = true := by decide +kernel
theorem yc99_1 : block (columnOK true (flip 99) yv2 ws angular99) 1 1 = true := by decide +kernel
theorem yc99_2 : block (columnOK true (flip 99) yv2 ws angular99) 2 1 = true := by decide +kernel
theorem yc99_3 : block (columnOK true (flip 99) yv2 ws angular99) 3 1 = true := by decide +kernel
theorem yc99_4 : block (columnOK true (flip 99) yv2 ws angular99) 4 1 = true := by decide +kernel
theorem yc99_5 : block (columnOK true (flip 99) yv2 ws angular99) 5 1 = true := by decide +kernel
theorem yc99_6 : block (columnOK true (flip 99) yv2 ws angular99) 6 1 = true := by decide +kernel
theorem yc99_7 : block (columnOK true (flip 99) yv2 ws angular99) 7 1 = true := by decide +kernel
theorem yc99_8 : block (columnOK true (flip 99) yv2 ws angular99) 8 1 = true := by decide +kernel
theorem yc99_9 : block (columnOK true (flip 99) yv2 ws angular99) 9 1 = true := by decide +kernel
theorem yc99_10 : block (columnOK true (flip 99) yv2 ws angular99) 10 1 = true := by decide +kernel
theorem yc99_11 : block (columnOK true (flip 99) yv2 ws angular99) 11 1 = true := by decide +kernel
theorem yc99_12 : block (columnOK true (flip 99) yv2 ws angular99) 12 1 = true := by decide +kernel
theorem yc99_13 : block (columnOK true (flip 99) yv2 ws angular99) 13 1 = true := by decide +kernel
theorem yc99_14 : block (columnOK true (flip 99) yv2 ws angular99) 14 1 = true := by decide +kernel
theorem yc99_15 : block (columnOK true (flip 99) yv2 ws angular99) 15 1 = true := by decide +kernel
theorem yc99_16 : block (columnOK true (flip 99) yv2 ws angular99) 16 1 = true := by decide +kernel
theorem yc99_17 : block (columnOK true (flip 99) yv2 ws angular99) 17 1 = true := by decide +kernel
theorem yc99_18 : block (columnOK true (flip 99) yv2 ws angular99) 18 1 = true := by decide +kernel
theorem yc99_19 : block (columnOK true (flip 99) yv2 ws angular99) 19 1 = true := by decide +kernel
theorem yc99_20 : block (columnOK true (flip 99) yv2 ws angular99) 20 1 = true := by decide +kernel
theorem yc99_21 : block (columnOK true (flip 99) yv2 ws angular99) 21 1 = true := by decide +kernel
theorem yc99_22 : block (columnOK true (flip 99) yv2 ws angular99) 22 1 = true := by decide +kernel
theorem yc99_23 : block (columnOK true (flip 99) yv2 ws angular99) 23 1 = true := by decide +kernel
theorem yc99_24 : block (columnOK true (flip 99) yv2 ws angular99) 24 1 = true := by decide +kernel
theorem yc99_25 : block (columnOK true (flip 99) yv2 ws angular99) 25 1 = true := by decide +kernel
theorem yc99_26 : block (columnOK true (flip 99) yv2 ws angular99) 26 1 = true := by decide +kernel
theorem yc99_27 : block (columnOK true (flip 99) yv2 ws angular99) 27 1 = true := by decide +kernel
theorem yc99_28 : block (columnOK true (flip 99) yv2 ws angular99) 28 1 = true := by decide +kernel
theorem yc99_29 : block (columnOK true (flip 99) yv2 ws angular99) 29 1 = true := by decide +kernel
theorem yc99_30 : block (columnOK true (flip 99) yv2 ws angular99) 30 1 = true := by decide +kernel
theorem yc99_31 : block (columnOK true (flip 99) yv2 ws angular99) 31 1 = true := by decide +kernel
theorem yc99_32 : block (columnOK true (flip 99) yv2 ws angular99) 32 1 = true := by decide +kernel
theorem yc99_33 : block (columnOK true (flip 99) yv2 ws angular99) 33 1 = true := by decide +kernel
theorem yc99_34 : block (columnOK true (flip 99) yv2 ws angular99) 34 1 = true := by decide +kernel
theorem yc99_35 : block (columnOK true (flip 99) yv2 ws angular99) 35 1 = true := by decide +kernel
theorem yc99_36 : block (columnOK true (flip 99) yv2 ws angular99) 36 1 = true := by decide +kernel
theorem yc99_37 : block (columnOK true (flip 99) yv2 ws angular99) 37 1 = true := by decide +kernel
theorem yc99_38 : block (columnOK true (flip 99) yv2 ws angular99) 38 1 = true := by decide +kernel
theorem yc99_39 : block (columnOK true (flip 99) yv2 ws angular99) 39 1 = true := by decide +kernel
theorem yc99_40 : block (columnOK true (flip 99) yv2 ws angular99) 40 1 = true := by decide +kernel
theorem yc99_41 : block (columnOK true (flip 99) yv2 ws angular99) 41 1 = true := by decide +kernel
theorem yc99_42 : block (columnOK true (flip 99) yv2 ws angular99) 42 1 = true := by decide +kernel
theorem yc99_43 : block (columnOK true (flip 99) yv2 ws angular99) 43 1 = true := by decide +kernel
theorem yc99_44 : block (columnOK true (flip 99) yv2 ws angular99) 44 1 = true := by decide +kernel
theorem yc99_45 : block (columnOK true (flip 99) yv2 ws angular99) 45 1 = true := by decide +kernel
theorem yc99_46 : block (columnOK true (flip 99) yv2 ws angular99) 46 1 = true := by decide +kernel
theorem yc99_47 : block (columnOK true (flip 99) yv2 ws angular99) 47 1 = true := by decide +kernel
theorem yc99_48 : block (columnOK true (flip 99) yv2 ws angular99) 48 1 = true := by decide +kernel
theorem yc99_49 : block (columnOK true (flip 99) yv2 ws angular99) 49 1 = true := by decide +kernel
theorem yc99_50 : block (columnOK true (flip 99) yv2 ws angular99) 50 1 = true := by decide +kernel
theorem yc99_51 : block (columnOK true (flip 99) yv2 ws angular99) 51 1 = true := by decide +kernel
theorem yc99_52 : block (columnOK true (flip 99) yv2 ws angular99) 52 1 = true := by decide +kernel
theorem yc99_53 : block (columnOK true (flip 99) yv2 ws angular99) 53 1 = true := by decide +kernel
theorem yc99_54 : block (columnOK true (flip 99) yv2 ws angular99) 54 1 = true := by decide +kernel
theorem yc99_55 : block (columnOK true (flip 99) yv2 ws angular99) 55 1 = true := by decide +kernel
theorem yc99_56 : block (columnOK true (flip 99) yv2 ws angular99) 56 1 = true := by decide +kernel
theorem yc99_57 : block (columnOK true (flip 99) yv2 ws angular99) 57 1 = true := by decide +kernel
theorem yc99_58 : block (columnOK true (flip 99) yv2 ws angular99) 58 1 = true := by decide +kernel
theorem yc99_59 : block (columnOK true (flip 99) yv2 ws angular99) 59 1 = true := by decide +kernel
theorem yc99_60 : block (columnOK true (flip 99) yv2 ws angular99) 60 1 = true := by decide +kernel
theorem yc99 : every (columnOK true (flip 99) yv2 ws angular99) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc99_0 yc99_1 rfl rfl) yc99_2 rfl rfl) yc99_3 rfl rfl) yc99_4 rfl rfl) yc99_5 rfl rfl) yc99_6 rfl rfl) yc99_7 rfl rfl) yc99_8 rfl rfl) yc99_9 rfl rfl) yc99_10 rfl rfl) yc99_11 rfl rfl) yc99_12 rfl rfl) yc99_13 rfl rfl) yc99_14 rfl rfl) yc99_15 rfl rfl) yc99_16 rfl rfl) yc99_17 rfl rfl) yc99_18 rfl rfl) yc99_19 rfl rfl) yc99_20 rfl rfl) yc99_21 rfl rfl) yc99_22 rfl rfl) yc99_23 rfl rfl) yc99_24 rfl rfl) yc99_25 rfl rfl) yc99_26 rfl rfl) yc99_27 rfl rfl) yc99_28 rfl rfl) yc99_29 rfl rfl) yc99_30 rfl rfl) yc99_31 rfl rfl) yc99_32 rfl rfl) yc99_33 rfl rfl) yc99_34 rfl rfl) yc99_35 rfl rfl) yc99_36 rfl rfl) yc99_37 rfl rfl) yc99_38 rfl rfl) yc99_39 rfl rfl) yc99_40 rfl rfl) yc99_41 rfl rfl) yc99_42 rfl rfl) yc99_43 rfl rfl) yc99_44 rfl rfl) yc99_45 rfl rfl) yc99_46 rfl rfl) yc99_47 rfl rfl) yc99_48 rfl rfl) yc99_49 rfl rfl) yc99_50 rfl rfl) yc99_51 rfl rfl) yc99_52 rfl rfl) yc99_53 rfl rfl) yc99_54 rfl rfl) yc99_55 rfl rfl) yc99_56 rfl rfl) yc99_57 rfl rfl) yc99_58 rfl rfl) yc99_59 rfl rfl) yc99_60 rfl rfl)
theorem yl99 : link 1026 true (flip 99) (read b2) yv2 ws angular99 = true :=
  linkFull yt2 yc99 (by decide +kernel)
theorem mid99 : intermediateOK angular99 = true := by decide +kernel
