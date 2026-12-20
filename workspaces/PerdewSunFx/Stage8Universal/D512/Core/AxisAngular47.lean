import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a47 : Data := yReal 47
def b47 : Data := yImag 47
theorem yr47_0 : block (angChecks 47 a47 b47) 0 34 = true := angBlock_to_block 47 a47 b47 0 34 (by decide +kernel)
theorem yr47_1 : block (angChecks 47 a47 b47) 34 34 = true := angBlock_to_block 47 a47 b47 34 34 (by decide +kernel)
theorem yr47_2 : block (angChecks 47 a47 b47) 68 34 = true := angBlock_to_block 47 a47 b47 68 34 (by decide +kernel)
theorem yr47_3 : block (angChecks 47 a47 b47) 102 34 = true := angBlock_to_block 47 a47 b47 102 34 (by decide +kernel)
theorem yr47_4 : block (angChecks 47 a47 b47) 136 34 = true := angBlock_to_block 47 a47 b47 136 34 (by decide +kernel)
theorem yr47_5 : block (angChecks 47 a47 b47) 170 34 = true := angBlock_to_block 47 a47 b47 170 34 (by decide +kernel)
theorem yr47_6 : block (angChecks 47 a47 b47) 204 34 = true := angBlock_to_block 47 a47 b47 204 34 (by decide +kernel)
theorem yr47_7 : block (angChecks 47 a47 b47) 238 34 = true := angBlock_to_block 47 a47 b47 238 34 (by decide +kernel)
theorem yr47_8 : block (angChecks 47 a47 b47) 272 34 = true := angBlock_to_block 47 a47 b47 272 34 (by decide +kernel)
theorem yr47_9 : block (angChecks 47 a47 b47) 306 34 = true := angBlock_to_block 47 a47 b47 306 34 (by decide +kernel)
theorem yr47_10 : block (angChecks 47 a47 b47) 340 34 = true := angBlock_to_block 47 a47 b47 340 34 (by decide +kernel)
theorem yr47_11 : block (angChecks 47 a47 b47) 374 34 = true := angBlock_to_block 47 a47 b47 374 34 (by decide +kernel)
theorem yr47_12 : block (angChecks 47 a47 b47) 408 34 = true := angBlock_to_block 47 a47 b47 408 34 (by decide +kernel)
theorem yr47_13 : block (angChecks 47 a47 b47) 442 34 = true := angBlock_to_block 47 a47 b47 442 34 (by decide +kernel)
theorem yr47_14 : block (angChecks 47 a47 b47) 476 34 = true := angBlock_to_block 47 a47 b47 476 34 (by decide +kernel)
theorem yr47_15 : block (angChecks 47 a47 b47) 510 34 = true := angBlock_to_block 47 a47 b47 510 34 (by decide +kernel)
theorem yr47_16 : block (angChecks 47 a47 b47) 544 34 = true := angBlock_to_block 47 a47 b47 544 34 (by decide +kernel)
theorem yr47_17 : block (angChecks 47 a47 b47) 578 34 = true := angBlock_to_block 47 a47 b47 578 34 (by decide +kernel)
theorem yr47_18 : block (angChecks 47 a47 b47) 612 34 = true := angBlock_to_block 47 a47 b47 612 34 (by decide +kernel)
theorem yr47_19 : block (angChecks 47 a47 b47) 646 34 = true := angBlock_to_block 47 a47 b47 646 34 (by decide +kernel)
theorem yr47_20 : block (angChecks 47 a47 b47) 680 34 = true := angBlock_to_block 47 a47 b47 680 34 (by decide +kernel)
theorem yr47_21 : block (angChecks 47 a47 b47) 714 34 = true := angBlock_to_block 47 a47 b47 714 34 (by decide +kernel)
theorem yr47_22 : block (angChecks 47 a47 b47) 748 34 = true := angBlock_to_block 47 a47 b47 748 34 (by decide +kernel)
theorem yr47_23 : block (angChecks 47 a47 b47) 782 34 = true := angBlock_to_block 47 a47 b47 782 34 (by decide +kernel)
theorem yr47_24 : block (angChecks 47 a47 b47) 816 34 = true := angBlock_to_block 47 a47 b47 816 34 (by decide +kernel)
theorem yr47_25 : block (angChecks 47 a47 b47) 850 34 = true := angBlock_to_block 47 a47 b47 850 34 (by decide +kernel)
theorem yr47_26 : block (angChecks 47 a47 b47) 884 34 = true := angBlock_to_block 47 a47 b47 884 34 (by decide +kernel)
theorem yr47_27 : block (angChecks 47 a47 b47) 918 34 = true := angBlock_to_block 47 a47 b47 918 34 (by decide +kernel)
theorem yr47_28 : block (angChecks 47 a47 b47) 952 34 = true := angBlock_to_block 47 a47 b47 952 34 (by decide +kernel)
theorem yr47_29 : block (angChecks 47 a47 b47) 986 34 = true := angBlock_to_block 47 a47 b47 986 34 (by decide +kernel)
theorem yr47_30 : block (angChecks 47 a47 b47) 1020 6 = true := angBlock_to_block 47 a47 b47 1020 6 (by decide +kernel)
theorem yr47 : angularOK (ycell 47) (read a47) (read b47) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr47_0 yr47_1 rfl rfl) yr47_2 rfl rfl) yr47_3 rfl rfl) yr47_4 rfl rfl) yr47_5 rfl rfl) yr47_6 rfl rfl) yr47_7 rfl rfl) yr47_8 rfl rfl) yr47_9 rfl rfl) yr47_10 rfl rfl) yr47_11 rfl rfl) yr47_12 rfl rfl) yr47_13 rfl rfl) yr47_14 rfl rfl) yr47_15 rfl rfl) yr47_16 rfl rfl) yr47_17 rfl rfl) yr47_18 rfl rfl) yr47_19 rfl rfl) yr47_20 rfl rfl) yr47_21 rfl rfl) yr47_22 rfl rfl) yr47_23 rfl rfl) yr47_24 rfl rfl) yr47_25 rfl rfl) yr47_26 rfl rfl) yr47_27 rfl rfl) yr47_28 rfl rfl) yr47_29 rfl rfl) yr47_30 rfl rfl) (by decide +kernel)

def yv47 : PackedRows := yPacked 47
theorem yt47_0 : block (taylorOK (read b47) yv47) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 0 65 (by decide +kernel)
theorem yt47_1 : block (taylorOK (read b47) yv47) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 65 65 (by decide +kernel)
theorem yt47_2 : block (taylorOK (read b47) yv47) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 130 65 (by decide +kernel)
theorem yt47_3 : block (taylorOK (read b47) yv47) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 195 65 (by decide +kernel)
theorem yt47_4 : block (taylorOK (read b47) yv47) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 260 65 (by decide +kernel)
theorem yt47_5 : block (taylorOK (read b47) yv47) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 325 65 (by decide +kernel)
theorem yt47_6 : block (taylorOK (read b47) yv47) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 390 65 (by decide +kernel)
theorem yt47_7 : block (taylorOK (read b47) yv47) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 455 65 (by decide +kernel)
theorem yt47_8 : block (taylorOK (read b47) yv47) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 520 65 (by decide +kernel)
theorem yt47_9 : block (taylorOK (read b47) yv47) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 585 65 (by decide +kernel)
theorem yt47_10 : block (taylorOK (read b47) yv47) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 650 65 (by decide +kernel)
theorem yt47_11 : block (taylorOK (read b47) yv47) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 715 65 (by decide +kernel)
theorem yt47_12 : block (taylorOK (read b47) yv47) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 780 65 (by decide +kernel)
theorem yt47_13 : block (taylorOK (read b47) yv47) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 845 65 (by decide +kernel)
theorem yt47_14 : block (taylorOK (read b47) yv47) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 910 65 (by decide +kernel)
theorem yt47_15 : block (taylorOK (read b47) yv47) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b47 yv47 975 51 (by decide +kernel)
theorem yt47 : every (taylorOK (read b47) yv47) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt47_0 yt47_1 rfl rfl) yt47_2 rfl rfl) yt47_3 rfl rfl) yt47_4 rfl rfl) yt47_5 rfl rfl) yt47_6 rfl rfl) yt47_7 rfl rfl) yt47_8 rfl rfl) yt47_9 rfl rfl) yt47_10 rfl rfl) yt47_11 rfl rfl) yt47_12 rfl rfl) yt47_13 rfl rfl) yt47_14 rfl rfl) yt47_15 rfl rfl)
theorem yc47_0 : block (columnOK true (flip 47) yv47 ws angular47) 0 1 = true := by decide +kernel
theorem yc47_1 : block (columnOK true (flip 47) yv47 ws angular47) 1 1 = true := by decide +kernel
theorem yc47_2 : block (columnOK true (flip 47) yv47 ws angular47) 2 1 = true := by decide +kernel
theorem yc47_3 : block (columnOK true (flip 47) yv47 ws angular47) 3 1 = true := by decide +kernel
theorem yc47_4 : block (columnOK true (flip 47) yv47 ws angular47) 4 1 = true := by decide +kernel
theorem yc47_5 : block (columnOK true (flip 47) yv47 ws angular47) 5 1 = true := by decide +kernel
theorem yc47_6 : block (columnOK true (flip 47) yv47 ws angular47) 6 1 = true := by decide +kernel
theorem yc47_7 : block (columnOK true (flip 47) yv47 ws angular47) 7 1 = true := by decide +kernel
theorem yc47_8 : block (columnOK true (flip 47) yv47 ws angular47) 8 1 = true := by decide +kernel
theorem yc47_9 : block (columnOK true (flip 47) yv47 ws angular47) 9 1 = true := by decide +kernel
theorem yc47_10 : block (columnOK true (flip 47) yv47 ws angular47) 10 1 = true := by decide +kernel
theorem yc47_11 : block (columnOK true (flip 47) yv47 ws angular47) 11 1 = true := by decide +kernel
theorem yc47_12 : block (columnOK true (flip 47) yv47 ws angular47) 12 1 = true := by decide +kernel
theorem yc47_13 : block (columnOK true (flip 47) yv47 ws angular47) 13 1 = true := by decide +kernel
theorem yc47_14 : block (columnOK true (flip 47) yv47 ws angular47) 14 1 = true := by decide +kernel
theorem yc47_15 : block (columnOK true (flip 47) yv47 ws angular47) 15 1 = true := by decide +kernel
theorem yc47_16 : block (columnOK true (flip 47) yv47 ws angular47) 16 1 = true := by decide +kernel
theorem yc47_17 : block (columnOK true (flip 47) yv47 ws angular47) 17 1 = true := by decide +kernel
theorem yc47_18 : block (columnOK true (flip 47) yv47 ws angular47) 18 1 = true := by decide +kernel
theorem yc47_19 : block (columnOK true (flip 47) yv47 ws angular47) 19 1 = true := by decide +kernel
theorem yc47_20 : block (columnOK true (flip 47) yv47 ws angular47) 20 1 = true := by decide +kernel
theorem yc47_21 : block (columnOK true (flip 47) yv47 ws angular47) 21 1 = true := by decide +kernel
theorem yc47_22 : block (columnOK true (flip 47) yv47 ws angular47) 22 1 = true := by decide +kernel
theorem yc47_23 : block (columnOK true (flip 47) yv47 ws angular47) 23 1 = true := by decide +kernel
theorem yc47_24 : block (columnOK true (flip 47) yv47 ws angular47) 24 1 = true := by decide +kernel
theorem yc47_25 : block (columnOK true (flip 47) yv47 ws angular47) 25 1 = true := by decide +kernel
theorem yc47_26 : block (columnOK true (flip 47) yv47 ws angular47) 26 1 = true := by decide +kernel
theorem yc47_27 : block (columnOK true (flip 47) yv47 ws angular47) 27 1 = true := by decide +kernel
theorem yc47_28 : block (columnOK true (flip 47) yv47 ws angular47) 28 1 = true := by decide +kernel
theorem yc47_29 : block (columnOK true (flip 47) yv47 ws angular47) 29 1 = true := by decide +kernel
theorem yc47_30 : block (columnOK true (flip 47) yv47 ws angular47) 30 1 = true := by decide +kernel
theorem yc47_31 : block (columnOK true (flip 47) yv47 ws angular47) 31 1 = true := by decide +kernel
theorem yc47_32 : block (columnOK true (flip 47) yv47 ws angular47) 32 1 = true := by decide +kernel
theorem yc47_33 : block (columnOK true (flip 47) yv47 ws angular47) 33 1 = true := by decide +kernel
theorem yc47_34 : block (columnOK true (flip 47) yv47 ws angular47) 34 1 = true := by decide +kernel
theorem yc47_35 : block (columnOK true (flip 47) yv47 ws angular47) 35 1 = true := by decide +kernel
theorem yc47_36 : block (columnOK true (flip 47) yv47 ws angular47) 36 1 = true := by decide +kernel
theorem yc47_37 : block (columnOK true (flip 47) yv47 ws angular47) 37 1 = true := by decide +kernel
theorem yc47_38 : block (columnOK true (flip 47) yv47 ws angular47) 38 1 = true := by decide +kernel
theorem yc47_39 : block (columnOK true (flip 47) yv47 ws angular47) 39 1 = true := by decide +kernel
theorem yc47_40 : block (columnOK true (flip 47) yv47 ws angular47) 40 1 = true := by decide +kernel
theorem yc47_41 : block (columnOK true (flip 47) yv47 ws angular47) 41 1 = true := by decide +kernel
theorem yc47_42 : block (columnOK true (flip 47) yv47 ws angular47) 42 1 = true := by decide +kernel
theorem yc47_43 : block (columnOK true (flip 47) yv47 ws angular47) 43 1 = true := by decide +kernel
theorem yc47_44 : block (columnOK true (flip 47) yv47 ws angular47) 44 1 = true := by decide +kernel
theorem yc47_45 : block (columnOK true (flip 47) yv47 ws angular47) 45 1 = true := by decide +kernel
theorem yc47_46 : block (columnOK true (flip 47) yv47 ws angular47) 46 1 = true := by decide +kernel
theorem yc47_47 : block (columnOK true (flip 47) yv47 ws angular47) 47 1 = true := by decide +kernel
theorem yc47_48 : block (columnOK true (flip 47) yv47 ws angular47) 48 1 = true := by decide +kernel
theorem yc47_49 : block (columnOK true (flip 47) yv47 ws angular47) 49 1 = true := by decide +kernel
theorem yc47_50 : block (columnOK true (flip 47) yv47 ws angular47) 50 1 = true := by decide +kernel
theorem yc47_51 : block (columnOK true (flip 47) yv47 ws angular47) 51 1 = true := by decide +kernel
theorem yc47_52 : block (columnOK true (flip 47) yv47 ws angular47) 52 1 = true := by decide +kernel
theorem yc47_53 : block (columnOK true (flip 47) yv47 ws angular47) 53 1 = true := by decide +kernel
theorem yc47_54 : block (columnOK true (flip 47) yv47 ws angular47) 54 1 = true := by decide +kernel
theorem yc47_55 : block (columnOK true (flip 47) yv47 ws angular47) 55 1 = true := by decide +kernel
theorem yc47_56 : block (columnOK true (flip 47) yv47 ws angular47) 56 1 = true := by decide +kernel
theorem yc47_57 : block (columnOK true (flip 47) yv47 ws angular47) 57 1 = true := by decide +kernel
theorem yc47_58 : block (columnOK true (flip 47) yv47 ws angular47) 58 1 = true := by decide +kernel
theorem yc47_59 : block (columnOK true (flip 47) yv47 ws angular47) 59 1 = true := by decide +kernel
theorem yc47_60 : block (columnOK true (flip 47) yv47 ws angular47) 60 1 = true := by decide +kernel
theorem yc47 : every (columnOK true (flip 47) yv47 ws angular47) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc47_0 yc47_1 rfl rfl) yc47_2 rfl rfl) yc47_3 rfl rfl) yc47_4 rfl rfl) yc47_5 rfl rfl) yc47_6 rfl rfl) yc47_7 rfl rfl) yc47_8 rfl rfl) yc47_9 rfl rfl) yc47_10 rfl rfl) yc47_11 rfl rfl) yc47_12 rfl rfl) yc47_13 rfl rfl) yc47_14 rfl rfl) yc47_15 rfl rfl) yc47_16 rfl rfl) yc47_17 rfl rfl) yc47_18 rfl rfl) yc47_19 rfl rfl) yc47_20 rfl rfl) yc47_21 rfl rfl) yc47_22 rfl rfl) yc47_23 rfl rfl) yc47_24 rfl rfl) yc47_25 rfl rfl) yc47_26 rfl rfl) yc47_27 rfl rfl) yc47_28 rfl rfl) yc47_29 rfl rfl) yc47_30 rfl rfl) yc47_31 rfl rfl) yc47_32 rfl rfl) yc47_33 rfl rfl) yc47_34 rfl rfl) yc47_35 rfl rfl) yc47_36 rfl rfl) yc47_37 rfl rfl) yc47_38 rfl rfl) yc47_39 rfl rfl) yc47_40 rfl rfl) yc47_41 rfl rfl) yc47_42 rfl rfl) yc47_43 rfl rfl) yc47_44 rfl rfl) yc47_45 rfl rfl) yc47_46 rfl rfl) yc47_47 rfl rfl) yc47_48 rfl rfl) yc47_49 rfl rfl) yc47_50 rfl rfl) yc47_51 rfl rfl) yc47_52 rfl rfl) yc47_53 rfl rfl) yc47_54 rfl rfl) yc47_55 rfl rfl) yc47_56 rfl rfl) yc47_57 rfl rfl) yc47_58 rfl rfl) yc47_59 rfl rfl) yc47_60 rfl rfl)
theorem yl47 : link 1026 true (flip 47) (read b47) yv47 ws angular47 = true :=
  linkFull yt47 yc47 (by decide +kernel)
theorem mid47 : intermediateOK angular47 = true := by decide +kernel
theorem yc144_0 : block (columnOK true (flip 144) yv47 ws angular144) 0 1 = true := by decide +kernel
theorem yc144_1 : block (columnOK true (flip 144) yv47 ws angular144) 1 1 = true := by decide +kernel
theorem yc144_2 : block (columnOK true (flip 144) yv47 ws angular144) 2 1 = true := by decide +kernel
theorem yc144_3 : block (columnOK true (flip 144) yv47 ws angular144) 3 1 = true := by decide +kernel
theorem yc144_4 : block (columnOK true (flip 144) yv47 ws angular144) 4 1 = true := by decide +kernel
theorem yc144_5 : block (columnOK true (flip 144) yv47 ws angular144) 5 1 = true := by decide +kernel
theorem yc144_6 : block (columnOK true (flip 144) yv47 ws angular144) 6 1 = true := by decide +kernel
theorem yc144_7 : block (columnOK true (flip 144) yv47 ws angular144) 7 1 = true := by decide +kernel
theorem yc144_8 : block (columnOK true (flip 144) yv47 ws angular144) 8 1 = true := by decide +kernel
theorem yc144_9 : block (columnOK true (flip 144) yv47 ws angular144) 9 1 = true := by decide +kernel
theorem yc144_10 : block (columnOK true (flip 144) yv47 ws angular144) 10 1 = true := by decide +kernel
theorem yc144_11 : block (columnOK true (flip 144) yv47 ws angular144) 11 1 = true := by decide +kernel
theorem yc144_12 : block (columnOK true (flip 144) yv47 ws angular144) 12 1 = true := by decide +kernel
theorem yc144_13 : block (columnOK true (flip 144) yv47 ws angular144) 13 1 = true := by decide +kernel
theorem yc144_14 : block (columnOK true (flip 144) yv47 ws angular144) 14 1 = true := by decide +kernel
theorem yc144_15 : block (columnOK true (flip 144) yv47 ws angular144) 15 1 = true := by decide +kernel
theorem yc144_16 : block (columnOK true (flip 144) yv47 ws angular144) 16 1 = true := by decide +kernel
theorem yc144_17 : block (columnOK true (flip 144) yv47 ws angular144) 17 1 = true := by decide +kernel
theorem yc144_18 : block (columnOK true (flip 144) yv47 ws angular144) 18 1 = true := by decide +kernel
theorem yc144_19 : block (columnOK true (flip 144) yv47 ws angular144) 19 1 = true := by decide +kernel
theorem yc144_20 : block (columnOK true (flip 144) yv47 ws angular144) 20 1 = true := by decide +kernel
theorem yc144_21 : block (columnOK true (flip 144) yv47 ws angular144) 21 1 = true := by decide +kernel
theorem yc144_22 : block (columnOK true (flip 144) yv47 ws angular144) 22 1 = true := by decide +kernel
theorem yc144_23 : block (columnOK true (flip 144) yv47 ws angular144) 23 1 = true := by decide +kernel
theorem yc144_24 : block (columnOK true (flip 144) yv47 ws angular144) 24 1 = true := by decide +kernel
theorem yc144_25 : block (columnOK true (flip 144) yv47 ws angular144) 25 1 = true := by decide +kernel
theorem yc144_26 : block (columnOK true (flip 144) yv47 ws angular144) 26 1 = true := by decide +kernel
theorem yc144_27 : block (columnOK true (flip 144) yv47 ws angular144) 27 1 = true := by decide +kernel
theorem yc144_28 : block (columnOK true (flip 144) yv47 ws angular144) 28 1 = true := by decide +kernel
theorem yc144_29 : block (columnOK true (flip 144) yv47 ws angular144) 29 1 = true := by decide +kernel
theorem yc144_30 : block (columnOK true (flip 144) yv47 ws angular144) 30 1 = true := by decide +kernel
theorem yc144_31 : block (columnOK true (flip 144) yv47 ws angular144) 31 1 = true := by decide +kernel
theorem yc144_32 : block (columnOK true (flip 144) yv47 ws angular144) 32 1 = true := by decide +kernel
theorem yc144_33 : block (columnOK true (flip 144) yv47 ws angular144) 33 1 = true := by decide +kernel
theorem yc144_34 : block (columnOK true (flip 144) yv47 ws angular144) 34 1 = true := by decide +kernel
theorem yc144_35 : block (columnOK true (flip 144) yv47 ws angular144) 35 1 = true := by decide +kernel
theorem yc144_36 : block (columnOK true (flip 144) yv47 ws angular144) 36 1 = true := by decide +kernel
theorem yc144_37 : block (columnOK true (flip 144) yv47 ws angular144) 37 1 = true := by decide +kernel
theorem yc144_38 : block (columnOK true (flip 144) yv47 ws angular144) 38 1 = true := by decide +kernel
theorem yc144_39 : block (columnOK true (flip 144) yv47 ws angular144) 39 1 = true := by decide +kernel
theorem yc144_40 : block (columnOK true (flip 144) yv47 ws angular144) 40 1 = true := by decide +kernel
theorem yc144_41 : block (columnOK true (flip 144) yv47 ws angular144) 41 1 = true := by decide +kernel
theorem yc144_42 : block (columnOK true (flip 144) yv47 ws angular144) 42 1 = true := by decide +kernel
theorem yc144_43 : block (columnOK true (flip 144) yv47 ws angular144) 43 1 = true := by decide +kernel
theorem yc144_44 : block (columnOK true (flip 144) yv47 ws angular144) 44 1 = true := by decide +kernel
theorem yc144_45 : block (columnOK true (flip 144) yv47 ws angular144) 45 1 = true := by decide +kernel
theorem yc144_46 : block (columnOK true (flip 144) yv47 ws angular144) 46 1 = true := by decide +kernel
theorem yc144_47 : block (columnOK true (flip 144) yv47 ws angular144) 47 1 = true := by decide +kernel
theorem yc144_48 : block (columnOK true (flip 144) yv47 ws angular144) 48 1 = true := by decide +kernel
theorem yc144_49 : block (columnOK true (flip 144) yv47 ws angular144) 49 1 = true := by decide +kernel
theorem yc144_50 : block (columnOK true (flip 144) yv47 ws angular144) 50 1 = true := by decide +kernel
theorem yc144_51 : block (columnOK true (flip 144) yv47 ws angular144) 51 1 = true := by decide +kernel
theorem yc144_52 : block (columnOK true (flip 144) yv47 ws angular144) 52 1 = true := by decide +kernel
theorem yc144_53 : block (columnOK true (flip 144) yv47 ws angular144) 53 1 = true := by decide +kernel
theorem yc144_54 : block (columnOK true (flip 144) yv47 ws angular144) 54 1 = true := by decide +kernel
theorem yc144_55 : block (columnOK true (flip 144) yv47 ws angular144) 55 1 = true := by decide +kernel
theorem yc144_56 : block (columnOK true (flip 144) yv47 ws angular144) 56 1 = true := by decide +kernel
theorem yc144_57 : block (columnOK true (flip 144) yv47 ws angular144) 57 1 = true := by decide +kernel
theorem yc144_58 : block (columnOK true (flip 144) yv47 ws angular144) 58 1 = true := by decide +kernel
theorem yc144_59 : block (columnOK true (flip 144) yv47 ws angular144) 59 1 = true := by decide +kernel
theorem yc144_60 : block (columnOK true (flip 144) yv47 ws angular144) 60 1 = true := by decide +kernel
theorem yc144 : every (columnOK true (flip 144) yv47 ws angular144) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc144_0 yc144_1 rfl rfl) yc144_2 rfl rfl) yc144_3 rfl rfl) yc144_4 rfl rfl) yc144_5 rfl rfl) yc144_6 rfl rfl) yc144_7 rfl rfl) yc144_8 rfl rfl) yc144_9 rfl rfl) yc144_10 rfl rfl) yc144_11 rfl rfl) yc144_12 rfl rfl) yc144_13 rfl rfl) yc144_14 rfl rfl) yc144_15 rfl rfl) yc144_16 rfl rfl) yc144_17 rfl rfl) yc144_18 rfl rfl) yc144_19 rfl rfl) yc144_20 rfl rfl) yc144_21 rfl rfl) yc144_22 rfl rfl) yc144_23 rfl rfl) yc144_24 rfl rfl) yc144_25 rfl rfl) yc144_26 rfl rfl) yc144_27 rfl rfl) yc144_28 rfl rfl) yc144_29 rfl rfl) yc144_30 rfl rfl) yc144_31 rfl rfl) yc144_32 rfl rfl) yc144_33 rfl rfl) yc144_34 rfl rfl) yc144_35 rfl rfl) yc144_36 rfl rfl) yc144_37 rfl rfl) yc144_38 rfl rfl) yc144_39 rfl rfl) yc144_40 rfl rfl) yc144_41 rfl rfl) yc144_42 rfl rfl) yc144_43 rfl rfl) yc144_44 rfl rfl) yc144_45 rfl rfl) yc144_46 rfl rfl) yc144_47 rfl rfl) yc144_48 rfl rfl) yc144_49 rfl rfl) yc144_50 rfl rfl) yc144_51 rfl rfl) yc144_52 rfl rfl) yc144_53 rfl rfl) yc144_54 rfl rfl) yc144_55 rfl rfl) yc144_56 rfl rfl) yc144_57 rfl rfl) yc144_58 rfl rfl) yc144_59 rfl rfl) yc144_60 rfl rfl)
theorem yl144 : link 1026 true (flip 144) (read b47) yv47 ws angular144 = true :=
  linkFull yt47 yc144 (by decide +kernel)
theorem mid144 : intermediateOK angular144 = true := by decide +kernel
