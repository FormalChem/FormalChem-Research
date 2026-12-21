import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a48 : Data := yReal 48
def b48 : Data := yImag 48
theorem yr48_0 : block (angChecks 48 a48 b48) 0 34 = true := angBlock_to_block 48 a48 b48 0 34 (by decide +kernel)
theorem yr48_1 : block (angChecks 48 a48 b48) 34 34 = true := angBlock_to_block 48 a48 b48 34 34 (by decide +kernel)
theorem yr48_2 : block (angChecks 48 a48 b48) 68 34 = true := angBlock_to_block 48 a48 b48 68 34 (by decide +kernel)
theorem yr48_3 : block (angChecks 48 a48 b48) 102 34 = true := angBlock_to_block 48 a48 b48 102 34 (by decide +kernel)
theorem yr48_4 : block (angChecks 48 a48 b48) 136 34 = true := angBlock_to_block 48 a48 b48 136 34 (by decide +kernel)
theorem yr48_5 : block (angChecks 48 a48 b48) 170 34 = true := angBlock_to_block 48 a48 b48 170 34 (by decide +kernel)
theorem yr48_6 : block (angChecks 48 a48 b48) 204 34 = true := angBlock_to_block 48 a48 b48 204 34 (by decide +kernel)
theorem yr48_7 : block (angChecks 48 a48 b48) 238 34 = true := angBlock_to_block 48 a48 b48 238 34 (by decide +kernel)
theorem yr48_8 : block (angChecks 48 a48 b48) 272 34 = true := angBlock_to_block 48 a48 b48 272 34 (by decide +kernel)
theorem yr48_9 : block (angChecks 48 a48 b48) 306 34 = true := angBlock_to_block 48 a48 b48 306 34 (by decide +kernel)
theorem yr48_10 : block (angChecks 48 a48 b48) 340 34 = true := angBlock_to_block 48 a48 b48 340 34 (by decide +kernel)
theorem yr48_11 : block (angChecks 48 a48 b48) 374 34 = true := angBlock_to_block 48 a48 b48 374 34 (by decide +kernel)
theorem yr48_12 : block (angChecks 48 a48 b48) 408 34 = true := angBlock_to_block 48 a48 b48 408 34 (by decide +kernel)
theorem yr48_13 : block (angChecks 48 a48 b48) 442 34 = true := angBlock_to_block 48 a48 b48 442 34 (by decide +kernel)
theorem yr48_14 : block (angChecks 48 a48 b48) 476 34 = true := angBlock_to_block 48 a48 b48 476 34 (by decide +kernel)
theorem yr48_15 : block (angChecks 48 a48 b48) 510 34 = true := angBlock_to_block 48 a48 b48 510 34 (by decide +kernel)
theorem yr48_16 : block (angChecks 48 a48 b48) 544 34 = true := angBlock_to_block 48 a48 b48 544 34 (by decide +kernel)
theorem yr48_17 : block (angChecks 48 a48 b48) 578 34 = true := angBlock_to_block 48 a48 b48 578 34 (by decide +kernel)
theorem yr48_18 : block (angChecks 48 a48 b48) 612 34 = true := angBlock_to_block 48 a48 b48 612 34 (by decide +kernel)
theorem yr48_19 : block (angChecks 48 a48 b48) 646 34 = true := angBlock_to_block 48 a48 b48 646 34 (by decide +kernel)
theorem yr48_20 : block (angChecks 48 a48 b48) 680 34 = true := angBlock_to_block 48 a48 b48 680 34 (by decide +kernel)
theorem yr48_21 : block (angChecks 48 a48 b48) 714 34 = true := angBlock_to_block 48 a48 b48 714 34 (by decide +kernel)
theorem yr48_22 : block (angChecks 48 a48 b48) 748 34 = true := angBlock_to_block 48 a48 b48 748 34 (by decide +kernel)
theorem yr48_23 : block (angChecks 48 a48 b48) 782 34 = true := angBlock_to_block 48 a48 b48 782 34 (by decide +kernel)
theorem yr48_24 : block (angChecks 48 a48 b48) 816 34 = true := angBlock_to_block 48 a48 b48 816 34 (by decide +kernel)
theorem yr48_25 : block (angChecks 48 a48 b48) 850 34 = true := angBlock_to_block 48 a48 b48 850 34 (by decide +kernel)
theorem yr48_26 : block (angChecks 48 a48 b48) 884 34 = true := angBlock_to_block 48 a48 b48 884 34 (by decide +kernel)
theorem yr48_27 : block (angChecks 48 a48 b48) 918 34 = true := angBlock_to_block 48 a48 b48 918 34 (by decide +kernel)
theorem yr48_28 : block (angChecks 48 a48 b48) 952 34 = true := angBlock_to_block 48 a48 b48 952 34 (by decide +kernel)
theorem yr48_29 : block (angChecks 48 a48 b48) 986 34 = true := angBlock_to_block 48 a48 b48 986 34 (by decide +kernel)
theorem yr48_30 : block (angChecks 48 a48 b48) 1020 6 = true := angBlock_to_block 48 a48 b48 1020 6 (by decide +kernel)
theorem yr48 : angularOK (ycell 48) (read a48) (read b48) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr48_0 yr48_1 rfl rfl) yr48_2 rfl rfl) yr48_3 rfl rfl) yr48_4 rfl rfl) yr48_5 rfl rfl) yr48_6 rfl rfl) yr48_7 rfl rfl) yr48_8 rfl rfl) yr48_9 rfl rfl) yr48_10 rfl rfl) yr48_11 rfl rfl) yr48_12 rfl rfl) yr48_13 rfl rfl) yr48_14 rfl rfl) yr48_15 rfl rfl) yr48_16 rfl rfl) yr48_17 rfl rfl) yr48_18 rfl rfl) yr48_19 rfl rfl) yr48_20 rfl rfl) yr48_21 rfl rfl) yr48_22 rfl rfl) yr48_23 rfl rfl) yr48_24 rfl rfl) yr48_25 rfl rfl) yr48_26 rfl rfl) yr48_27 rfl rfl) yr48_28 rfl rfl) yr48_29 rfl rfl) yr48_30 rfl rfl) (by decide +kernel)

def yv48 : PackedRows := yPacked 48
theorem yt48_0 : block (taylorOK (read b48) yv48) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 0 65 (by decide +kernel)
theorem yt48_1 : block (taylorOK (read b48) yv48) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 65 65 (by decide +kernel)
theorem yt48_2 : block (taylorOK (read b48) yv48) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 130 65 (by decide +kernel)
theorem yt48_3 : block (taylorOK (read b48) yv48) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 195 65 (by decide +kernel)
theorem yt48_4 : block (taylorOK (read b48) yv48) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 260 65 (by decide +kernel)
theorem yt48_5 : block (taylorOK (read b48) yv48) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 325 65 (by decide +kernel)
theorem yt48_6 : block (taylorOK (read b48) yv48) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 390 65 (by decide +kernel)
theorem yt48_7 : block (taylorOK (read b48) yv48) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 455 65 (by decide +kernel)
theorem yt48_8 : block (taylorOK (read b48) yv48) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 520 65 (by decide +kernel)
theorem yt48_9 : block (taylorOK (read b48) yv48) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 585 65 (by decide +kernel)
theorem yt48_10 : block (taylorOK (read b48) yv48) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 650 65 (by decide +kernel)
theorem yt48_11 : block (taylorOK (read b48) yv48) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 715 65 (by decide +kernel)
theorem yt48_12 : block (taylorOK (read b48) yv48) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 780 65 (by decide +kernel)
theorem yt48_13 : block (taylorOK (read b48) yv48) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 845 65 (by decide +kernel)
theorem yt48_14 : block (taylorOK (read b48) yv48) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 910 65 (by decide +kernel)
theorem yt48_15 : block (taylorOK (read b48) yv48) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b48 yv48 975 51 (by decide +kernel)
theorem yt48 : every (taylorOK (read b48) yv48) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt48_0 yt48_1 rfl rfl) yt48_2 rfl rfl) yt48_3 rfl rfl) yt48_4 rfl rfl) yt48_5 rfl rfl) yt48_6 rfl rfl) yt48_7 rfl rfl) yt48_8 rfl rfl) yt48_9 rfl rfl) yt48_10 rfl rfl) yt48_11 rfl rfl) yt48_12 rfl rfl) yt48_13 rfl rfl) yt48_14 rfl rfl) yt48_15 rfl rfl)
theorem yc48_0 : block (columnOK true (flip 48) yv48 ws angular48) 0 1 = true := by decide +kernel
theorem yc48_1 : block (columnOK true (flip 48) yv48 ws angular48) 1 1 = true := by decide +kernel
theorem yc48_2 : block (columnOK true (flip 48) yv48 ws angular48) 2 1 = true := by decide +kernel
theorem yc48_3 : block (columnOK true (flip 48) yv48 ws angular48) 3 1 = true := by decide +kernel
theorem yc48_4 : block (columnOK true (flip 48) yv48 ws angular48) 4 1 = true := by decide +kernel
theorem yc48_5 : block (columnOK true (flip 48) yv48 ws angular48) 5 1 = true := by decide +kernel
theorem yc48_6 : block (columnOK true (flip 48) yv48 ws angular48) 6 1 = true := by decide +kernel
theorem yc48_7 : block (columnOK true (flip 48) yv48 ws angular48) 7 1 = true := by decide +kernel
theorem yc48_8 : block (columnOK true (flip 48) yv48 ws angular48) 8 1 = true := by decide +kernel
theorem yc48_9 : block (columnOK true (flip 48) yv48 ws angular48) 9 1 = true := by decide +kernel
theorem yc48_10 : block (columnOK true (flip 48) yv48 ws angular48) 10 1 = true := by decide +kernel
theorem yc48_11 : block (columnOK true (flip 48) yv48 ws angular48) 11 1 = true := by decide +kernel
theorem yc48_12 : block (columnOK true (flip 48) yv48 ws angular48) 12 1 = true := by decide +kernel
theorem yc48_13 : block (columnOK true (flip 48) yv48 ws angular48) 13 1 = true := by decide +kernel
theorem yc48_14 : block (columnOK true (flip 48) yv48 ws angular48) 14 1 = true := by decide +kernel
theorem yc48_15 : block (columnOK true (flip 48) yv48 ws angular48) 15 1 = true := by decide +kernel
theorem yc48_16 : block (columnOK true (flip 48) yv48 ws angular48) 16 1 = true := by decide +kernel
theorem yc48_17 : block (columnOK true (flip 48) yv48 ws angular48) 17 1 = true := by decide +kernel
theorem yc48_18 : block (columnOK true (flip 48) yv48 ws angular48) 18 1 = true := by decide +kernel
theorem yc48_19 : block (columnOK true (flip 48) yv48 ws angular48) 19 1 = true := by decide +kernel
theorem yc48_20 : block (columnOK true (flip 48) yv48 ws angular48) 20 1 = true := by decide +kernel
theorem yc48_21 : block (columnOK true (flip 48) yv48 ws angular48) 21 1 = true := by decide +kernel
theorem yc48_22 : block (columnOK true (flip 48) yv48 ws angular48) 22 1 = true := by decide +kernel
theorem yc48_23 : block (columnOK true (flip 48) yv48 ws angular48) 23 1 = true := by decide +kernel
theorem yc48_24 : block (columnOK true (flip 48) yv48 ws angular48) 24 1 = true := by decide +kernel
theorem yc48_25 : block (columnOK true (flip 48) yv48 ws angular48) 25 1 = true := by decide +kernel
theorem yc48_26 : block (columnOK true (flip 48) yv48 ws angular48) 26 1 = true := by decide +kernel
theorem yc48_27 : block (columnOK true (flip 48) yv48 ws angular48) 27 1 = true := by decide +kernel
theorem yc48_28 : block (columnOK true (flip 48) yv48 ws angular48) 28 1 = true := by decide +kernel
theorem yc48_29 : block (columnOK true (flip 48) yv48 ws angular48) 29 1 = true := by decide +kernel
theorem yc48_30 : block (columnOK true (flip 48) yv48 ws angular48) 30 1 = true := by decide +kernel
theorem yc48_31 : block (columnOK true (flip 48) yv48 ws angular48) 31 1 = true := by decide +kernel
theorem yc48_32 : block (columnOK true (flip 48) yv48 ws angular48) 32 1 = true := by decide +kernel
theorem yc48_33 : block (columnOK true (flip 48) yv48 ws angular48) 33 1 = true := by decide +kernel
theorem yc48_34 : block (columnOK true (flip 48) yv48 ws angular48) 34 1 = true := by decide +kernel
theorem yc48_35 : block (columnOK true (flip 48) yv48 ws angular48) 35 1 = true := by decide +kernel
theorem yc48_36 : block (columnOK true (flip 48) yv48 ws angular48) 36 1 = true := by decide +kernel
theorem yc48_37 : block (columnOK true (flip 48) yv48 ws angular48) 37 1 = true := by decide +kernel
theorem yc48_38 : block (columnOK true (flip 48) yv48 ws angular48) 38 1 = true := by decide +kernel
theorem yc48_39 : block (columnOK true (flip 48) yv48 ws angular48) 39 1 = true := by decide +kernel
theorem yc48_40 : block (columnOK true (flip 48) yv48 ws angular48) 40 1 = true := by decide +kernel
theorem yc48_41 : block (columnOK true (flip 48) yv48 ws angular48) 41 1 = true := by decide +kernel
theorem yc48_42 : block (columnOK true (flip 48) yv48 ws angular48) 42 1 = true := by decide +kernel
theorem yc48_43 : block (columnOK true (flip 48) yv48 ws angular48) 43 1 = true := by decide +kernel
theorem yc48_44 : block (columnOK true (flip 48) yv48 ws angular48) 44 1 = true := by decide +kernel
theorem yc48_45 : block (columnOK true (flip 48) yv48 ws angular48) 45 1 = true := by decide +kernel
theorem yc48_46 : block (columnOK true (flip 48) yv48 ws angular48) 46 1 = true := by decide +kernel
theorem yc48_47 : block (columnOK true (flip 48) yv48 ws angular48) 47 1 = true := by decide +kernel
theorem yc48_48 : block (columnOK true (flip 48) yv48 ws angular48) 48 1 = true := by decide +kernel
theorem yc48_49 : block (columnOK true (flip 48) yv48 ws angular48) 49 1 = true := by decide +kernel
theorem yc48_50 : block (columnOK true (flip 48) yv48 ws angular48) 50 1 = true := by decide +kernel
theorem yc48_51 : block (columnOK true (flip 48) yv48 ws angular48) 51 1 = true := by decide +kernel
theorem yc48_52 : block (columnOK true (flip 48) yv48 ws angular48) 52 1 = true := by decide +kernel
theorem yc48_53 : block (columnOK true (flip 48) yv48 ws angular48) 53 1 = true := by decide +kernel
theorem yc48_54 : block (columnOK true (flip 48) yv48 ws angular48) 54 1 = true := by decide +kernel
theorem yc48_55 : block (columnOK true (flip 48) yv48 ws angular48) 55 1 = true := by decide +kernel
theorem yc48_56 : block (columnOK true (flip 48) yv48 ws angular48) 56 1 = true := by decide +kernel
theorem yc48_57 : block (columnOK true (flip 48) yv48 ws angular48) 57 1 = true := by decide +kernel
theorem yc48_58 : block (columnOK true (flip 48) yv48 ws angular48) 58 1 = true := by decide +kernel
theorem yc48_59 : block (columnOK true (flip 48) yv48 ws angular48) 59 1 = true := by decide +kernel
theorem yc48_60 : block (columnOK true (flip 48) yv48 ws angular48) 60 1 = true := by decide +kernel
theorem yc48 : every (columnOK true (flip 48) yv48 ws angular48) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc48_0 yc48_1 rfl rfl) yc48_2 rfl rfl) yc48_3 rfl rfl) yc48_4 rfl rfl) yc48_5 rfl rfl) yc48_6 rfl rfl) yc48_7 rfl rfl) yc48_8 rfl rfl) yc48_9 rfl rfl) yc48_10 rfl rfl) yc48_11 rfl rfl) yc48_12 rfl rfl) yc48_13 rfl rfl) yc48_14 rfl rfl) yc48_15 rfl rfl) yc48_16 rfl rfl) yc48_17 rfl rfl) yc48_18 rfl rfl) yc48_19 rfl rfl) yc48_20 rfl rfl) yc48_21 rfl rfl) yc48_22 rfl rfl) yc48_23 rfl rfl) yc48_24 rfl rfl) yc48_25 rfl rfl) yc48_26 rfl rfl) yc48_27 rfl rfl) yc48_28 rfl rfl) yc48_29 rfl rfl) yc48_30 rfl rfl) yc48_31 rfl rfl) yc48_32 rfl rfl) yc48_33 rfl rfl) yc48_34 rfl rfl) yc48_35 rfl rfl) yc48_36 rfl rfl) yc48_37 rfl rfl) yc48_38 rfl rfl) yc48_39 rfl rfl) yc48_40 rfl rfl) yc48_41 rfl rfl) yc48_42 rfl rfl) yc48_43 rfl rfl) yc48_44 rfl rfl) yc48_45 rfl rfl) yc48_46 rfl rfl) yc48_47 rfl rfl) yc48_48 rfl rfl) yc48_49 rfl rfl) yc48_50 rfl rfl) yc48_51 rfl rfl) yc48_52 rfl rfl) yc48_53 rfl rfl) yc48_54 rfl rfl) yc48_55 rfl rfl) yc48_56 rfl rfl) yc48_57 rfl rfl) yc48_58 rfl rfl) yc48_59 rfl rfl) yc48_60 rfl rfl)
theorem yl48 : link 1026 true (flip 48) (read b48) yv48 ws angular48 = true :=
  linkFull yt48 yc48 (by decide +kernel)
theorem mid48 : intermediateOK angular48 = true := by decide +kernel
theorem yc145_0 : block (columnOK true (flip 145) yv48 ws angular145) 0 1 = true := by decide +kernel
theorem yc145_1 : block (columnOK true (flip 145) yv48 ws angular145) 1 1 = true := by decide +kernel
theorem yc145_2 : block (columnOK true (flip 145) yv48 ws angular145) 2 1 = true := by decide +kernel
theorem yc145_3 : block (columnOK true (flip 145) yv48 ws angular145) 3 1 = true := by decide +kernel
theorem yc145_4 : block (columnOK true (flip 145) yv48 ws angular145) 4 1 = true := by decide +kernel
theorem yc145_5 : block (columnOK true (flip 145) yv48 ws angular145) 5 1 = true := by decide +kernel
theorem yc145_6 : block (columnOK true (flip 145) yv48 ws angular145) 6 1 = true := by decide +kernel
theorem yc145_7 : block (columnOK true (flip 145) yv48 ws angular145) 7 1 = true := by decide +kernel
theorem yc145_8 : block (columnOK true (flip 145) yv48 ws angular145) 8 1 = true := by decide +kernel
theorem yc145_9 : block (columnOK true (flip 145) yv48 ws angular145) 9 1 = true := by decide +kernel
theorem yc145_10 : block (columnOK true (flip 145) yv48 ws angular145) 10 1 = true := by decide +kernel
theorem yc145_11 : block (columnOK true (flip 145) yv48 ws angular145) 11 1 = true := by decide +kernel
theorem yc145_12 : block (columnOK true (flip 145) yv48 ws angular145) 12 1 = true := by decide +kernel
theorem yc145_13 : block (columnOK true (flip 145) yv48 ws angular145) 13 1 = true := by decide +kernel
theorem yc145_14 : block (columnOK true (flip 145) yv48 ws angular145) 14 1 = true := by decide +kernel
theorem yc145_15 : block (columnOK true (flip 145) yv48 ws angular145) 15 1 = true := by decide +kernel
theorem yc145_16 : block (columnOK true (flip 145) yv48 ws angular145) 16 1 = true := by decide +kernel
theorem yc145_17 : block (columnOK true (flip 145) yv48 ws angular145) 17 1 = true := by decide +kernel
theorem yc145_18 : block (columnOK true (flip 145) yv48 ws angular145) 18 1 = true := by decide +kernel
theorem yc145_19 : block (columnOK true (flip 145) yv48 ws angular145) 19 1 = true := by decide +kernel
theorem yc145_20 : block (columnOK true (flip 145) yv48 ws angular145) 20 1 = true := by decide +kernel
theorem yc145_21 : block (columnOK true (flip 145) yv48 ws angular145) 21 1 = true := by decide +kernel
theorem yc145_22 : block (columnOK true (flip 145) yv48 ws angular145) 22 1 = true := by decide +kernel
theorem yc145_23 : block (columnOK true (flip 145) yv48 ws angular145) 23 1 = true := by decide +kernel
theorem yc145_24 : block (columnOK true (flip 145) yv48 ws angular145) 24 1 = true := by decide +kernel
theorem yc145_25 : block (columnOK true (flip 145) yv48 ws angular145) 25 1 = true := by decide +kernel
theorem yc145_26 : block (columnOK true (flip 145) yv48 ws angular145) 26 1 = true := by decide +kernel
theorem yc145_27 : block (columnOK true (flip 145) yv48 ws angular145) 27 1 = true := by decide +kernel
theorem yc145_28 : block (columnOK true (flip 145) yv48 ws angular145) 28 1 = true := by decide +kernel
theorem yc145_29 : block (columnOK true (flip 145) yv48 ws angular145) 29 1 = true := by decide +kernel
theorem yc145_30 : block (columnOK true (flip 145) yv48 ws angular145) 30 1 = true := by decide +kernel
theorem yc145_31 : block (columnOK true (flip 145) yv48 ws angular145) 31 1 = true := by decide +kernel
theorem yc145_32 : block (columnOK true (flip 145) yv48 ws angular145) 32 1 = true := by decide +kernel
theorem yc145_33 : block (columnOK true (flip 145) yv48 ws angular145) 33 1 = true := by decide +kernel
theorem yc145_34 : block (columnOK true (flip 145) yv48 ws angular145) 34 1 = true := by decide +kernel
theorem yc145_35 : block (columnOK true (flip 145) yv48 ws angular145) 35 1 = true := by decide +kernel
theorem yc145_36 : block (columnOK true (flip 145) yv48 ws angular145) 36 1 = true := by decide +kernel
theorem yc145_37 : block (columnOK true (flip 145) yv48 ws angular145) 37 1 = true := by decide +kernel
theorem yc145_38 : block (columnOK true (flip 145) yv48 ws angular145) 38 1 = true := by decide +kernel
theorem yc145_39 : block (columnOK true (flip 145) yv48 ws angular145) 39 1 = true := by decide +kernel
theorem yc145_40 : block (columnOK true (flip 145) yv48 ws angular145) 40 1 = true := by decide +kernel
theorem yc145_41 : block (columnOK true (flip 145) yv48 ws angular145) 41 1 = true := by decide +kernel
theorem yc145_42 : block (columnOK true (flip 145) yv48 ws angular145) 42 1 = true := by decide +kernel
theorem yc145_43 : block (columnOK true (flip 145) yv48 ws angular145) 43 1 = true := by decide +kernel
theorem yc145_44 : block (columnOK true (flip 145) yv48 ws angular145) 44 1 = true := by decide +kernel
theorem yc145_45 : block (columnOK true (flip 145) yv48 ws angular145) 45 1 = true := by decide +kernel
theorem yc145_46 : block (columnOK true (flip 145) yv48 ws angular145) 46 1 = true := by decide +kernel
theorem yc145_47 : block (columnOK true (flip 145) yv48 ws angular145) 47 1 = true := by decide +kernel
theorem yc145_48 : block (columnOK true (flip 145) yv48 ws angular145) 48 1 = true := by decide +kernel
theorem yc145_49 : block (columnOK true (flip 145) yv48 ws angular145) 49 1 = true := by decide +kernel
theorem yc145_50 : block (columnOK true (flip 145) yv48 ws angular145) 50 1 = true := by decide +kernel
theorem yc145_51 : block (columnOK true (flip 145) yv48 ws angular145) 51 1 = true := by decide +kernel
theorem yc145_52 : block (columnOK true (flip 145) yv48 ws angular145) 52 1 = true := by decide +kernel
theorem yc145_53 : block (columnOK true (flip 145) yv48 ws angular145) 53 1 = true := by decide +kernel
theorem yc145_54 : block (columnOK true (flip 145) yv48 ws angular145) 54 1 = true := by decide +kernel
theorem yc145_55 : block (columnOK true (flip 145) yv48 ws angular145) 55 1 = true := by decide +kernel
theorem yc145_56 : block (columnOK true (flip 145) yv48 ws angular145) 56 1 = true := by decide +kernel
theorem yc145_57 : block (columnOK true (flip 145) yv48 ws angular145) 57 1 = true := by decide +kernel
theorem yc145_58 : block (columnOK true (flip 145) yv48 ws angular145) 58 1 = true := by decide +kernel
theorem yc145_59 : block (columnOK true (flip 145) yv48 ws angular145) 59 1 = true := by decide +kernel
theorem yc145_60 : block (columnOK true (flip 145) yv48 ws angular145) 60 1 = true := by decide +kernel
theorem yc145 : every (columnOK true (flip 145) yv48 ws angular145) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc145_0 yc145_1 rfl rfl) yc145_2 rfl rfl) yc145_3 rfl rfl) yc145_4 rfl rfl) yc145_5 rfl rfl) yc145_6 rfl rfl) yc145_7 rfl rfl) yc145_8 rfl rfl) yc145_9 rfl rfl) yc145_10 rfl rfl) yc145_11 rfl rfl) yc145_12 rfl rfl) yc145_13 rfl rfl) yc145_14 rfl rfl) yc145_15 rfl rfl) yc145_16 rfl rfl) yc145_17 rfl rfl) yc145_18 rfl rfl) yc145_19 rfl rfl) yc145_20 rfl rfl) yc145_21 rfl rfl) yc145_22 rfl rfl) yc145_23 rfl rfl) yc145_24 rfl rfl) yc145_25 rfl rfl) yc145_26 rfl rfl) yc145_27 rfl rfl) yc145_28 rfl rfl) yc145_29 rfl rfl) yc145_30 rfl rfl) yc145_31 rfl rfl) yc145_32 rfl rfl) yc145_33 rfl rfl) yc145_34 rfl rfl) yc145_35 rfl rfl) yc145_36 rfl rfl) yc145_37 rfl rfl) yc145_38 rfl rfl) yc145_39 rfl rfl) yc145_40 rfl rfl) yc145_41 rfl rfl) yc145_42 rfl rfl) yc145_43 rfl rfl) yc145_44 rfl rfl) yc145_45 rfl rfl) yc145_46 rfl rfl) yc145_47 rfl rfl) yc145_48 rfl rfl) yc145_49 rfl rfl) yc145_50 rfl rfl) yc145_51 rfl rfl) yc145_52 rfl rfl) yc145_53 rfl rfl) yc145_54 rfl rfl) yc145_55 rfl rfl) yc145_56 rfl rfl) yc145_57 rfl rfl) yc145_58 rfl rfl) yc145_59 rfl rfl) yc145_60 rfl rfl)
theorem yl145 : link 1026 true (flip 145) (read b48) yv48 ws angular145 = true :=
  linkFull yt48 yc145 (by decide +kernel)
theorem mid145 : intermediateOK angular145 = true := by decide +kernel
