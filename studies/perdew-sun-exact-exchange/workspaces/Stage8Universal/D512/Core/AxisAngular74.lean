import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a74 : Data := yReal 74
def b74 : Data := yImag 74
theorem yr74_0 : block (angChecks 74 a74 b74) 0 34 = true := angBlock_to_block 74 a74 b74 0 34 (by decide +kernel)
theorem yr74_1 : block (angChecks 74 a74 b74) 34 34 = true := angBlock_to_block 74 a74 b74 34 34 (by decide +kernel)
theorem yr74_2 : block (angChecks 74 a74 b74) 68 34 = true := angBlock_to_block 74 a74 b74 68 34 (by decide +kernel)
theorem yr74_3 : block (angChecks 74 a74 b74) 102 34 = true := angBlock_to_block 74 a74 b74 102 34 (by decide +kernel)
theorem yr74_4 : block (angChecks 74 a74 b74) 136 34 = true := angBlock_to_block 74 a74 b74 136 34 (by decide +kernel)
theorem yr74_5 : block (angChecks 74 a74 b74) 170 34 = true := angBlock_to_block 74 a74 b74 170 34 (by decide +kernel)
theorem yr74_6 : block (angChecks 74 a74 b74) 204 34 = true := angBlock_to_block 74 a74 b74 204 34 (by decide +kernel)
theorem yr74_7 : block (angChecks 74 a74 b74) 238 34 = true := angBlock_to_block 74 a74 b74 238 34 (by decide +kernel)
theorem yr74_8 : block (angChecks 74 a74 b74) 272 34 = true := angBlock_to_block 74 a74 b74 272 34 (by decide +kernel)
theorem yr74_9 : block (angChecks 74 a74 b74) 306 34 = true := angBlock_to_block 74 a74 b74 306 34 (by decide +kernel)
theorem yr74_10 : block (angChecks 74 a74 b74) 340 34 = true := angBlock_to_block 74 a74 b74 340 34 (by decide +kernel)
theorem yr74_11 : block (angChecks 74 a74 b74) 374 34 = true := angBlock_to_block 74 a74 b74 374 34 (by decide +kernel)
theorem yr74_12 : block (angChecks 74 a74 b74) 408 34 = true := angBlock_to_block 74 a74 b74 408 34 (by decide +kernel)
theorem yr74_13 : block (angChecks 74 a74 b74) 442 34 = true := angBlock_to_block 74 a74 b74 442 34 (by decide +kernel)
theorem yr74_14 : block (angChecks 74 a74 b74) 476 34 = true := angBlock_to_block 74 a74 b74 476 34 (by decide +kernel)
theorem yr74_15 : block (angChecks 74 a74 b74) 510 34 = true := angBlock_to_block 74 a74 b74 510 34 (by decide +kernel)
theorem yr74_16 : block (angChecks 74 a74 b74) 544 34 = true := angBlock_to_block 74 a74 b74 544 34 (by decide +kernel)
theorem yr74_17 : block (angChecks 74 a74 b74) 578 34 = true := angBlock_to_block 74 a74 b74 578 34 (by decide +kernel)
theorem yr74_18 : block (angChecks 74 a74 b74) 612 34 = true := angBlock_to_block 74 a74 b74 612 34 (by decide +kernel)
theorem yr74_19 : block (angChecks 74 a74 b74) 646 34 = true := angBlock_to_block 74 a74 b74 646 34 (by decide +kernel)
theorem yr74_20 : block (angChecks 74 a74 b74) 680 34 = true := angBlock_to_block 74 a74 b74 680 34 (by decide +kernel)
theorem yr74_21 : block (angChecks 74 a74 b74) 714 34 = true := angBlock_to_block 74 a74 b74 714 34 (by decide +kernel)
theorem yr74_22 : block (angChecks 74 a74 b74) 748 34 = true := angBlock_to_block 74 a74 b74 748 34 (by decide +kernel)
theorem yr74_23 : block (angChecks 74 a74 b74) 782 34 = true := angBlock_to_block 74 a74 b74 782 34 (by decide +kernel)
theorem yr74_24 : block (angChecks 74 a74 b74) 816 34 = true := angBlock_to_block 74 a74 b74 816 34 (by decide +kernel)
theorem yr74_25 : block (angChecks 74 a74 b74) 850 34 = true := angBlock_to_block 74 a74 b74 850 34 (by decide +kernel)
theorem yr74_26 : block (angChecks 74 a74 b74) 884 34 = true := angBlock_to_block 74 a74 b74 884 34 (by decide +kernel)
theorem yr74_27 : block (angChecks 74 a74 b74) 918 34 = true := angBlock_to_block 74 a74 b74 918 34 (by decide +kernel)
theorem yr74_28 : block (angChecks 74 a74 b74) 952 34 = true := angBlock_to_block 74 a74 b74 952 34 (by decide +kernel)
theorem yr74_29 : block (angChecks 74 a74 b74) 986 34 = true := angBlock_to_block 74 a74 b74 986 34 (by decide +kernel)
theorem yr74_30 : block (angChecks 74 a74 b74) 1020 6 = true := angBlock_to_block 74 a74 b74 1020 6 (by decide +kernel)
theorem yr74 : angularOK (ycell 74) (read a74) (read b74) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr74_0 yr74_1 rfl rfl) yr74_2 rfl rfl) yr74_3 rfl rfl) yr74_4 rfl rfl) yr74_5 rfl rfl) yr74_6 rfl rfl) yr74_7 rfl rfl) yr74_8 rfl rfl) yr74_9 rfl rfl) yr74_10 rfl rfl) yr74_11 rfl rfl) yr74_12 rfl rfl) yr74_13 rfl rfl) yr74_14 rfl rfl) yr74_15 rfl rfl) yr74_16 rfl rfl) yr74_17 rfl rfl) yr74_18 rfl rfl) yr74_19 rfl rfl) yr74_20 rfl rfl) yr74_21 rfl rfl) yr74_22 rfl rfl) yr74_23 rfl rfl) yr74_24 rfl rfl) yr74_25 rfl rfl) yr74_26 rfl rfl) yr74_27 rfl rfl) yr74_28 rfl rfl) yr74_29 rfl rfl) yr74_30 rfl rfl) (by decide +kernel)

def yv74 : PackedRows := yPacked 74
theorem yt74_0 : block (taylorOK (read b74) yv74) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 0 65 (by decide +kernel)
theorem yt74_1 : block (taylorOK (read b74) yv74) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 65 65 (by decide +kernel)
theorem yt74_2 : block (taylorOK (read b74) yv74) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 130 65 (by decide +kernel)
theorem yt74_3 : block (taylorOK (read b74) yv74) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 195 65 (by decide +kernel)
theorem yt74_4 : block (taylorOK (read b74) yv74) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 260 65 (by decide +kernel)
theorem yt74_5 : block (taylorOK (read b74) yv74) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 325 65 (by decide +kernel)
theorem yt74_6 : block (taylorOK (read b74) yv74) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 390 65 (by decide +kernel)
theorem yt74_7 : block (taylorOK (read b74) yv74) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 455 65 (by decide +kernel)
theorem yt74_8 : block (taylorOK (read b74) yv74) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 520 65 (by decide +kernel)
theorem yt74_9 : block (taylorOK (read b74) yv74) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 585 65 (by decide +kernel)
theorem yt74_10 : block (taylorOK (read b74) yv74) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 650 65 (by decide +kernel)
theorem yt74_11 : block (taylorOK (read b74) yv74) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 715 65 (by decide +kernel)
theorem yt74_12 : block (taylorOK (read b74) yv74) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 780 65 (by decide +kernel)
theorem yt74_13 : block (taylorOK (read b74) yv74) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 845 65 (by decide +kernel)
theorem yt74_14 : block (taylorOK (read b74) yv74) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 910 65 (by decide +kernel)
theorem yt74_15 : block (taylorOK (read b74) yv74) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b74 yv74 975 51 (by decide +kernel)
theorem yt74 : every (taylorOK (read b74) yv74) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt74_0 yt74_1 rfl rfl) yt74_2 rfl rfl) yt74_3 rfl rfl) yt74_4 rfl rfl) yt74_5 rfl rfl) yt74_6 rfl rfl) yt74_7 rfl rfl) yt74_8 rfl rfl) yt74_9 rfl rfl) yt74_10 rfl rfl) yt74_11 rfl rfl) yt74_12 rfl rfl) yt74_13 rfl rfl) yt74_14 rfl rfl) yt74_15 rfl rfl)
theorem yc74_0 : block (columnOK true (flip 74) yv74 ws angular74) 0 1 = true := by decide +kernel
theorem yc74_1 : block (columnOK true (flip 74) yv74 ws angular74) 1 1 = true := by decide +kernel
theorem yc74_2 : block (columnOK true (flip 74) yv74 ws angular74) 2 1 = true := by decide +kernel
theorem yc74_3 : block (columnOK true (flip 74) yv74 ws angular74) 3 1 = true := by decide +kernel
theorem yc74_4 : block (columnOK true (flip 74) yv74 ws angular74) 4 1 = true := by decide +kernel
theorem yc74_5 : block (columnOK true (flip 74) yv74 ws angular74) 5 1 = true := by decide +kernel
theorem yc74_6 : block (columnOK true (flip 74) yv74 ws angular74) 6 1 = true := by decide +kernel
theorem yc74_7 : block (columnOK true (flip 74) yv74 ws angular74) 7 1 = true := by decide +kernel
theorem yc74_8 : block (columnOK true (flip 74) yv74 ws angular74) 8 1 = true := by decide +kernel
theorem yc74_9 : block (columnOK true (flip 74) yv74 ws angular74) 9 1 = true := by decide +kernel
theorem yc74_10 : block (columnOK true (flip 74) yv74 ws angular74) 10 1 = true := by decide +kernel
theorem yc74_11 : block (columnOK true (flip 74) yv74 ws angular74) 11 1 = true := by decide +kernel
theorem yc74_12 : block (columnOK true (flip 74) yv74 ws angular74) 12 1 = true := by decide +kernel
theorem yc74_13 : block (columnOK true (flip 74) yv74 ws angular74) 13 1 = true := by decide +kernel
theorem yc74_14 : block (columnOK true (flip 74) yv74 ws angular74) 14 1 = true := by decide +kernel
theorem yc74_15 : block (columnOK true (flip 74) yv74 ws angular74) 15 1 = true := by decide +kernel
theorem yc74_16 : block (columnOK true (flip 74) yv74 ws angular74) 16 1 = true := by decide +kernel
theorem yc74_17 : block (columnOK true (flip 74) yv74 ws angular74) 17 1 = true := by decide +kernel
theorem yc74_18 : block (columnOK true (flip 74) yv74 ws angular74) 18 1 = true := by decide +kernel
theorem yc74_19 : block (columnOK true (flip 74) yv74 ws angular74) 19 1 = true := by decide +kernel
theorem yc74_20 : block (columnOK true (flip 74) yv74 ws angular74) 20 1 = true := by decide +kernel
theorem yc74_21 : block (columnOK true (flip 74) yv74 ws angular74) 21 1 = true := by decide +kernel
theorem yc74_22 : block (columnOK true (flip 74) yv74 ws angular74) 22 1 = true := by decide +kernel
theorem yc74_23 : block (columnOK true (flip 74) yv74 ws angular74) 23 1 = true := by decide +kernel
theorem yc74_24 : block (columnOK true (flip 74) yv74 ws angular74) 24 1 = true := by decide +kernel
theorem yc74_25 : block (columnOK true (flip 74) yv74 ws angular74) 25 1 = true := by decide +kernel
theorem yc74_26 : block (columnOK true (flip 74) yv74 ws angular74) 26 1 = true := by decide +kernel
theorem yc74_27 : block (columnOK true (flip 74) yv74 ws angular74) 27 1 = true := by decide +kernel
theorem yc74_28 : block (columnOK true (flip 74) yv74 ws angular74) 28 1 = true := by decide +kernel
theorem yc74_29 : block (columnOK true (flip 74) yv74 ws angular74) 29 1 = true := by decide +kernel
theorem yc74_30 : block (columnOK true (flip 74) yv74 ws angular74) 30 1 = true := by decide +kernel
theorem yc74_31 : block (columnOK true (flip 74) yv74 ws angular74) 31 1 = true := by decide +kernel
theorem yc74_32 : block (columnOK true (flip 74) yv74 ws angular74) 32 1 = true := by decide +kernel
theorem yc74_33 : block (columnOK true (flip 74) yv74 ws angular74) 33 1 = true := by decide +kernel
theorem yc74_34 : block (columnOK true (flip 74) yv74 ws angular74) 34 1 = true := by decide +kernel
theorem yc74_35 : block (columnOK true (flip 74) yv74 ws angular74) 35 1 = true := by decide +kernel
theorem yc74_36 : block (columnOK true (flip 74) yv74 ws angular74) 36 1 = true := by decide +kernel
theorem yc74_37 : block (columnOK true (flip 74) yv74 ws angular74) 37 1 = true := by decide +kernel
theorem yc74_38 : block (columnOK true (flip 74) yv74 ws angular74) 38 1 = true := by decide +kernel
theorem yc74_39 : block (columnOK true (flip 74) yv74 ws angular74) 39 1 = true := by decide +kernel
theorem yc74_40 : block (columnOK true (flip 74) yv74 ws angular74) 40 1 = true := by decide +kernel
theorem yc74_41 : block (columnOK true (flip 74) yv74 ws angular74) 41 1 = true := by decide +kernel
theorem yc74_42 : block (columnOK true (flip 74) yv74 ws angular74) 42 1 = true := by decide +kernel
theorem yc74_43 : block (columnOK true (flip 74) yv74 ws angular74) 43 1 = true := by decide +kernel
theorem yc74_44 : block (columnOK true (flip 74) yv74 ws angular74) 44 1 = true := by decide +kernel
theorem yc74_45 : block (columnOK true (flip 74) yv74 ws angular74) 45 1 = true := by decide +kernel
theorem yc74_46 : block (columnOK true (flip 74) yv74 ws angular74) 46 1 = true := by decide +kernel
theorem yc74_47 : block (columnOK true (flip 74) yv74 ws angular74) 47 1 = true := by decide +kernel
theorem yc74_48 : block (columnOK true (flip 74) yv74 ws angular74) 48 1 = true := by decide +kernel
theorem yc74_49 : block (columnOK true (flip 74) yv74 ws angular74) 49 1 = true := by decide +kernel
theorem yc74_50 : block (columnOK true (flip 74) yv74 ws angular74) 50 1 = true := by decide +kernel
theorem yc74_51 : block (columnOK true (flip 74) yv74 ws angular74) 51 1 = true := by decide +kernel
theorem yc74_52 : block (columnOK true (flip 74) yv74 ws angular74) 52 1 = true := by decide +kernel
theorem yc74_53 : block (columnOK true (flip 74) yv74 ws angular74) 53 1 = true := by decide +kernel
theorem yc74_54 : block (columnOK true (flip 74) yv74 ws angular74) 54 1 = true := by decide +kernel
theorem yc74_55 : block (columnOK true (flip 74) yv74 ws angular74) 55 1 = true := by decide +kernel
theorem yc74_56 : block (columnOK true (flip 74) yv74 ws angular74) 56 1 = true := by decide +kernel
theorem yc74_57 : block (columnOK true (flip 74) yv74 ws angular74) 57 1 = true := by decide +kernel
theorem yc74_58 : block (columnOK true (flip 74) yv74 ws angular74) 58 1 = true := by decide +kernel
theorem yc74_59 : block (columnOK true (flip 74) yv74 ws angular74) 59 1 = true := by decide +kernel
theorem yc74_60 : block (columnOK true (flip 74) yv74 ws angular74) 60 1 = true := by decide +kernel
theorem yc74 : every (columnOK true (flip 74) yv74 ws angular74) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc74_0 yc74_1 rfl rfl) yc74_2 rfl rfl) yc74_3 rfl rfl) yc74_4 rfl rfl) yc74_5 rfl rfl) yc74_6 rfl rfl) yc74_7 rfl rfl) yc74_8 rfl rfl) yc74_9 rfl rfl) yc74_10 rfl rfl) yc74_11 rfl rfl) yc74_12 rfl rfl) yc74_13 rfl rfl) yc74_14 rfl rfl) yc74_15 rfl rfl) yc74_16 rfl rfl) yc74_17 rfl rfl) yc74_18 rfl rfl) yc74_19 rfl rfl) yc74_20 rfl rfl) yc74_21 rfl rfl) yc74_22 rfl rfl) yc74_23 rfl rfl) yc74_24 rfl rfl) yc74_25 rfl rfl) yc74_26 rfl rfl) yc74_27 rfl rfl) yc74_28 rfl rfl) yc74_29 rfl rfl) yc74_30 rfl rfl) yc74_31 rfl rfl) yc74_32 rfl rfl) yc74_33 rfl rfl) yc74_34 rfl rfl) yc74_35 rfl rfl) yc74_36 rfl rfl) yc74_37 rfl rfl) yc74_38 rfl rfl) yc74_39 rfl rfl) yc74_40 rfl rfl) yc74_41 rfl rfl) yc74_42 rfl rfl) yc74_43 rfl rfl) yc74_44 rfl rfl) yc74_45 rfl rfl) yc74_46 rfl rfl) yc74_47 rfl rfl) yc74_48 rfl rfl) yc74_49 rfl rfl) yc74_50 rfl rfl) yc74_51 rfl rfl) yc74_52 rfl rfl) yc74_53 rfl rfl) yc74_54 rfl rfl) yc74_55 rfl rfl) yc74_56 rfl rfl) yc74_57 rfl rfl) yc74_58 rfl rfl) yc74_59 rfl rfl) yc74_60 rfl rfl)
theorem yl74 : link 1026 true (flip 74) (read b74) yv74 ws angular74 = true :=
  linkFull yt74 yc74 (by decide +kernel)
theorem mid74 : intermediateOK angular74 = true := by decide +kernel
theorem yc171_0 : block (columnOK true (flip 171) yv74 ws angular171) 0 1 = true := by decide +kernel
theorem yc171_1 : block (columnOK true (flip 171) yv74 ws angular171) 1 1 = true := by decide +kernel
theorem yc171_2 : block (columnOK true (flip 171) yv74 ws angular171) 2 1 = true := by decide +kernel
theorem yc171_3 : block (columnOK true (flip 171) yv74 ws angular171) 3 1 = true := by decide +kernel
theorem yc171_4 : block (columnOK true (flip 171) yv74 ws angular171) 4 1 = true := by decide +kernel
theorem yc171_5 : block (columnOK true (flip 171) yv74 ws angular171) 5 1 = true := by decide +kernel
theorem yc171_6 : block (columnOK true (flip 171) yv74 ws angular171) 6 1 = true := by decide +kernel
theorem yc171_7 : block (columnOK true (flip 171) yv74 ws angular171) 7 1 = true := by decide +kernel
theorem yc171_8 : block (columnOK true (flip 171) yv74 ws angular171) 8 1 = true := by decide +kernel
theorem yc171_9 : block (columnOK true (flip 171) yv74 ws angular171) 9 1 = true := by decide +kernel
theorem yc171_10 : block (columnOK true (flip 171) yv74 ws angular171) 10 1 = true := by decide +kernel
theorem yc171_11 : block (columnOK true (flip 171) yv74 ws angular171) 11 1 = true := by decide +kernel
theorem yc171_12 : block (columnOK true (flip 171) yv74 ws angular171) 12 1 = true := by decide +kernel
theorem yc171_13 : block (columnOK true (flip 171) yv74 ws angular171) 13 1 = true := by decide +kernel
theorem yc171_14 : block (columnOK true (flip 171) yv74 ws angular171) 14 1 = true := by decide +kernel
theorem yc171_15 : block (columnOK true (flip 171) yv74 ws angular171) 15 1 = true := by decide +kernel
theorem yc171_16 : block (columnOK true (flip 171) yv74 ws angular171) 16 1 = true := by decide +kernel
theorem yc171_17 : block (columnOK true (flip 171) yv74 ws angular171) 17 1 = true := by decide +kernel
theorem yc171_18 : block (columnOK true (flip 171) yv74 ws angular171) 18 1 = true := by decide +kernel
theorem yc171_19 : block (columnOK true (flip 171) yv74 ws angular171) 19 1 = true := by decide +kernel
theorem yc171_20 : block (columnOK true (flip 171) yv74 ws angular171) 20 1 = true := by decide +kernel
theorem yc171_21 : block (columnOK true (flip 171) yv74 ws angular171) 21 1 = true := by decide +kernel
theorem yc171_22 : block (columnOK true (flip 171) yv74 ws angular171) 22 1 = true := by decide +kernel
theorem yc171_23 : block (columnOK true (flip 171) yv74 ws angular171) 23 1 = true := by decide +kernel
theorem yc171_24 : block (columnOK true (flip 171) yv74 ws angular171) 24 1 = true := by decide +kernel
theorem yc171_25 : block (columnOK true (flip 171) yv74 ws angular171) 25 1 = true := by decide +kernel
theorem yc171_26 : block (columnOK true (flip 171) yv74 ws angular171) 26 1 = true := by decide +kernel
theorem yc171_27 : block (columnOK true (flip 171) yv74 ws angular171) 27 1 = true := by decide +kernel
theorem yc171_28 : block (columnOK true (flip 171) yv74 ws angular171) 28 1 = true := by decide +kernel
theorem yc171_29 : block (columnOK true (flip 171) yv74 ws angular171) 29 1 = true := by decide +kernel
theorem yc171_30 : block (columnOK true (flip 171) yv74 ws angular171) 30 1 = true := by decide +kernel
theorem yc171_31 : block (columnOK true (flip 171) yv74 ws angular171) 31 1 = true := by decide +kernel
theorem yc171_32 : block (columnOK true (flip 171) yv74 ws angular171) 32 1 = true := by decide +kernel
theorem yc171_33 : block (columnOK true (flip 171) yv74 ws angular171) 33 1 = true := by decide +kernel
theorem yc171_34 : block (columnOK true (flip 171) yv74 ws angular171) 34 1 = true := by decide +kernel
theorem yc171_35 : block (columnOK true (flip 171) yv74 ws angular171) 35 1 = true := by decide +kernel
theorem yc171_36 : block (columnOK true (flip 171) yv74 ws angular171) 36 1 = true := by decide +kernel
theorem yc171_37 : block (columnOK true (flip 171) yv74 ws angular171) 37 1 = true := by decide +kernel
theorem yc171_38 : block (columnOK true (flip 171) yv74 ws angular171) 38 1 = true := by decide +kernel
theorem yc171_39 : block (columnOK true (flip 171) yv74 ws angular171) 39 1 = true := by decide +kernel
theorem yc171_40 : block (columnOK true (flip 171) yv74 ws angular171) 40 1 = true := by decide +kernel
theorem yc171_41 : block (columnOK true (flip 171) yv74 ws angular171) 41 1 = true := by decide +kernel
theorem yc171_42 : block (columnOK true (flip 171) yv74 ws angular171) 42 1 = true := by decide +kernel
theorem yc171_43 : block (columnOK true (flip 171) yv74 ws angular171) 43 1 = true := by decide +kernel
theorem yc171_44 : block (columnOK true (flip 171) yv74 ws angular171) 44 1 = true := by decide +kernel
theorem yc171_45 : block (columnOK true (flip 171) yv74 ws angular171) 45 1 = true := by decide +kernel
theorem yc171_46 : block (columnOK true (flip 171) yv74 ws angular171) 46 1 = true := by decide +kernel
theorem yc171_47 : block (columnOK true (flip 171) yv74 ws angular171) 47 1 = true := by decide +kernel
theorem yc171_48 : block (columnOK true (flip 171) yv74 ws angular171) 48 1 = true := by decide +kernel
theorem yc171_49 : block (columnOK true (flip 171) yv74 ws angular171) 49 1 = true := by decide +kernel
theorem yc171_50 : block (columnOK true (flip 171) yv74 ws angular171) 50 1 = true := by decide +kernel
theorem yc171_51 : block (columnOK true (flip 171) yv74 ws angular171) 51 1 = true := by decide +kernel
theorem yc171_52 : block (columnOK true (flip 171) yv74 ws angular171) 52 1 = true := by decide +kernel
theorem yc171_53 : block (columnOK true (flip 171) yv74 ws angular171) 53 1 = true := by decide +kernel
theorem yc171_54 : block (columnOK true (flip 171) yv74 ws angular171) 54 1 = true := by decide +kernel
theorem yc171_55 : block (columnOK true (flip 171) yv74 ws angular171) 55 1 = true := by decide +kernel
theorem yc171_56 : block (columnOK true (flip 171) yv74 ws angular171) 56 1 = true := by decide +kernel
theorem yc171_57 : block (columnOK true (flip 171) yv74 ws angular171) 57 1 = true := by decide +kernel
theorem yc171_58 : block (columnOK true (flip 171) yv74 ws angular171) 58 1 = true := by decide +kernel
theorem yc171_59 : block (columnOK true (flip 171) yv74 ws angular171) 59 1 = true := by decide +kernel
theorem yc171_60 : block (columnOK true (flip 171) yv74 ws angular171) 60 1 = true := by decide +kernel
theorem yc171 : every (columnOK true (flip 171) yv74 ws angular171) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc171_0 yc171_1 rfl rfl) yc171_2 rfl rfl) yc171_3 rfl rfl) yc171_4 rfl rfl) yc171_5 rfl rfl) yc171_6 rfl rfl) yc171_7 rfl rfl) yc171_8 rfl rfl) yc171_9 rfl rfl) yc171_10 rfl rfl) yc171_11 rfl rfl) yc171_12 rfl rfl) yc171_13 rfl rfl) yc171_14 rfl rfl) yc171_15 rfl rfl) yc171_16 rfl rfl) yc171_17 rfl rfl) yc171_18 rfl rfl) yc171_19 rfl rfl) yc171_20 rfl rfl) yc171_21 rfl rfl) yc171_22 rfl rfl) yc171_23 rfl rfl) yc171_24 rfl rfl) yc171_25 rfl rfl) yc171_26 rfl rfl) yc171_27 rfl rfl) yc171_28 rfl rfl) yc171_29 rfl rfl) yc171_30 rfl rfl) yc171_31 rfl rfl) yc171_32 rfl rfl) yc171_33 rfl rfl) yc171_34 rfl rfl) yc171_35 rfl rfl) yc171_36 rfl rfl) yc171_37 rfl rfl) yc171_38 rfl rfl) yc171_39 rfl rfl) yc171_40 rfl rfl) yc171_41 rfl rfl) yc171_42 rfl rfl) yc171_43 rfl rfl) yc171_44 rfl rfl) yc171_45 rfl rfl) yc171_46 rfl rfl) yc171_47 rfl rfl) yc171_48 rfl rfl) yc171_49 rfl rfl) yc171_50 rfl rfl) yc171_51 rfl rfl) yc171_52 rfl rfl) yc171_53 rfl rfl) yc171_54 rfl rfl) yc171_55 rfl rfl) yc171_56 rfl rfl) yc171_57 rfl rfl) yc171_58 rfl rfl) yc171_59 rfl rfl) yc171_60 rfl rfl)
theorem yl171 : link 1026 true (flip 171) (read b74) yv74 ws angular171 = true :=
  linkFull yt74 yc171 (by decide +kernel)
theorem mid171 : intermediateOK angular171 = true := by decide +kernel
