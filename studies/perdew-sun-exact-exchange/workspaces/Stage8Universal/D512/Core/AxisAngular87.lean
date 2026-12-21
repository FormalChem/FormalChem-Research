import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a87 : Data := yReal 87
def b87 : Data := yImag 87
theorem yr87_0 : block (angChecks 87 a87 b87) 0 34 = true := angBlock_to_block 87 a87 b87 0 34 (by decide +kernel)
theorem yr87_1 : block (angChecks 87 a87 b87) 34 34 = true := angBlock_to_block 87 a87 b87 34 34 (by decide +kernel)
theorem yr87_2 : block (angChecks 87 a87 b87) 68 34 = true := angBlock_to_block 87 a87 b87 68 34 (by decide +kernel)
theorem yr87_3 : block (angChecks 87 a87 b87) 102 34 = true := angBlock_to_block 87 a87 b87 102 34 (by decide +kernel)
theorem yr87_4 : block (angChecks 87 a87 b87) 136 34 = true := angBlock_to_block 87 a87 b87 136 34 (by decide +kernel)
theorem yr87_5 : block (angChecks 87 a87 b87) 170 34 = true := angBlock_to_block 87 a87 b87 170 34 (by decide +kernel)
theorem yr87_6 : block (angChecks 87 a87 b87) 204 34 = true := angBlock_to_block 87 a87 b87 204 34 (by decide +kernel)
theorem yr87_7 : block (angChecks 87 a87 b87) 238 34 = true := angBlock_to_block 87 a87 b87 238 34 (by decide +kernel)
theorem yr87_8 : block (angChecks 87 a87 b87) 272 34 = true := angBlock_to_block 87 a87 b87 272 34 (by decide +kernel)
theorem yr87_9 : block (angChecks 87 a87 b87) 306 34 = true := angBlock_to_block 87 a87 b87 306 34 (by decide +kernel)
theorem yr87_10 : block (angChecks 87 a87 b87) 340 34 = true := angBlock_to_block 87 a87 b87 340 34 (by decide +kernel)
theorem yr87_11 : block (angChecks 87 a87 b87) 374 34 = true := angBlock_to_block 87 a87 b87 374 34 (by decide +kernel)
theorem yr87_12 : block (angChecks 87 a87 b87) 408 34 = true := angBlock_to_block 87 a87 b87 408 34 (by decide +kernel)
theorem yr87_13 : block (angChecks 87 a87 b87) 442 34 = true := angBlock_to_block 87 a87 b87 442 34 (by decide +kernel)
theorem yr87_14 : block (angChecks 87 a87 b87) 476 34 = true := angBlock_to_block 87 a87 b87 476 34 (by decide +kernel)
theorem yr87_15 : block (angChecks 87 a87 b87) 510 34 = true := angBlock_to_block 87 a87 b87 510 34 (by decide +kernel)
theorem yr87_16 : block (angChecks 87 a87 b87) 544 34 = true := angBlock_to_block 87 a87 b87 544 34 (by decide +kernel)
theorem yr87_17 : block (angChecks 87 a87 b87) 578 34 = true := angBlock_to_block 87 a87 b87 578 34 (by decide +kernel)
theorem yr87_18 : block (angChecks 87 a87 b87) 612 34 = true := angBlock_to_block 87 a87 b87 612 34 (by decide +kernel)
theorem yr87_19 : block (angChecks 87 a87 b87) 646 34 = true := angBlock_to_block 87 a87 b87 646 34 (by decide +kernel)
theorem yr87_20 : block (angChecks 87 a87 b87) 680 34 = true := angBlock_to_block 87 a87 b87 680 34 (by decide +kernel)
theorem yr87_21 : block (angChecks 87 a87 b87) 714 34 = true := angBlock_to_block 87 a87 b87 714 34 (by decide +kernel)
theorem yr87_22 : block (angChecks 87 a87 b87) 748 34 = true := angBlock_to_block 87 a87 b87 748 34 (by decide +kernel)
theorem yr87_23 : block (angChecks 87 a87 b87) 782 34 = true := angBlock_to_block 87 a87 b87 782 34 (by decide +kernel)
theorem yr87_24 : block (angChecks 87 a87 b87) 816 34 = true := angBlock_to_block 87 a87 b87 816 34 (by decide +kernel)
theorem yr87_25 : block (angChecks 87 a87 b87) 850 34 = true := angBlock_to_block 87 a87 b87 850 34 (by decide +kernel)
theorem yr87_26 : block (angChecks 87 a87 b87) 884 34 = true := angBlock_to_block 87 a87 b87 884 34 (by decide +kernel)
theorem yr87_27 : block (angChecks 87 a87 b87) 918 34 = true := angBlock_to_block 87 a87 b87 918 34 (by decide +kernel)
theorem yr87_28 : block (angChecks 87 a87 b87) 952 34 = true := angBlock_to_block 87 a87 b87 952 34 (by decide +kernel)
theorem yr87_29 : block (angChecks 87 a87 b87) 986 34 = true := angBlock_to_block 87 a87 b87 986 34 (by decide +kernel)
theorem yr87_30 : block (angChecks 87 a87 b87) 1020 6 = true := angBlock_to_block 87 a87 b87 1020 6 (by decide +kernel)
theorem yr87 : angularOK (ycell 87) (read a87) (read b87) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr87_0 yr87_1 rfl rfl) yr87_2 rfl rfl) yr87_3 rfl rfl) yr87_4 rfl rfl) yr87_5 rfl rfl) yr87_6 rfl rfl) yr87_7 rfl rfl) yr87_8 rfl rfl) yr87_9 rfl rfl) yr87_10 rfl rfl) yr87_11 rfl rfl) yr87_12 rfl rfl) yr87_13 rfl rfl) yr87_14 rfl rfl) yr87_15 rfl rfl) yr87_16 rfl rfl) yr87_17 rfl rfl) yr87_18 rfl rfl) yr87_19 rfl rfl) yr87_20 rfl rfl) yr87_21 rfl rfl) yr87_22 rfl rfl) yr87_23 rfl rfl) yr87_24 rfl rfl) yr87_25 rfl rfl) yr87_26 rfl rfl) yr87_27 rfl rfl) yr87_28 rfl rfl) yr87_29 rfl rfl) yr87_30 rfl rfl) (by decide +kernel)

def yv87 : PackedRows := yPacked 87
theorem yt87_0 : block (taylorOK (read b87) yv87) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 0 65 (by decide +kernel)
theorem yt87_1 : block (taylorOK (read b87) yv87) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 65 65 (by decide +kernel)
theorem yt87_2 : block (taylorOK (read b87) yv87) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 130 65 (by decide +kernel)
theorem yt87_3 : block (taylorOK (read b87) yv87) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 195 65 (by decide +kernel)
theorem yt87_4 : block (taylorOK (read b87) yv87) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 260 65 (by decide +kernel)
theorem yt87_5 : block (taylorOK (read b87) yv87) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 325 65 (by decide +kernel)
theorem yt87_6 : block (taylorOK (read b87) yv87) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 390 65 (by decide +kernel)
theorem yt87_7 : block (taylorOK (read b87) yv87) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 455 65 (by decide +kernel)
theorem yt87_8 : block (taylorOK (read b87) yv87) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 520 65 (by decide +kernel)
theorem yt87_9 : block (taylorOK (read b87) yv87) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 585 65 (by decide +kernel)
theorem yt87_10 : block (taylorOK (read b87) yv87) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 650 65 (by decide +kernel)
theorem yt87_11 : block (taylorOK (read b87) yv87) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 715 65 (by decide +kernel)
theorem yt87_12 : block (taylorOK (read b87) yv87) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 780 65 (by decide +kernel)
theorem yt87_13 : block (taylorOK (read b87) yv87) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 845 65 (by decide +kernel)
theorem yt87_14 : block (taylorOK (read b87) yv87) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 910 65 (by decide +kernel)
theorem yt87_15 : block (taylorOK (read b87) yv87) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b87 yv87 975 51 (by decide +kernel)
theorem yt87 : every (taylorOK (read b87) yv87) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt87_0 yt87_1 rfl rfl) yt87_2 rfl rfl) yt87_3 rfl rfl) yt87_4 rfl rfl) yt87_5 rfl rfl) yt87_6 rfl rfl) yt87_7 rfl rfl) yt87_8 rfl rfl) yt87_9 rfl rfl) yt87_10 rfl rfl) yt87_11 rfl rfl) yt87_12 rfl rfl) yt87_13 rfl rfl) yt87_14 rfl rfl) yt87_15 rfl rfl)
theorem yc87_0 : block (columnOK true (flip 87) yv87 ws angular87) 0 1 = true := by decide +kernel
theorem yc87_1 : block (columnOK true (flip 87) yv87 ws angular87) 1 1 = true := by decide +kernel
theorem yc87_2 : block (columnOK true (flip 87) yv87 ws angular87) 2 1 = true := by decide +kernel
theorem yc87_3 : block (columnOK true (flip 87) yv87 ws angular87) 3 1 = true := by decide +kernel
theorem yc87_4 : block (columnOK true (flip 87) yv87 ws angular87) 4 1 = true := by decide +kernel
theorem yc87_5 : block (columnOK true (flip 87) yv87 ws angular87) 5 1 = true := by decide +kernel
theorem yc87_6 : block (columnOK true (flip 87) yv87 ws angular87) 6 1 = true := by decide +kernel
theorem yc87_7 : block (columnOK true (flip 87) yv87 ws angular87) 7 1 = true := by decide +kernel
theorem yc87_8 : block (columnOK true (flip 87) yv87 ws angular87) 8 1 = true := by decide +kernel
theorem yc87_9 : block (columnOK true (flip 87) yv87 ws angular87) 9 1 = true := by decide +kernel
theorem yc87_10 : block (columnOK true (flip 87) yv87 ws angular87) 10 1 = true := by decide +kernel
theorem yc87_11 : block (columnOK true (flip 87) yv87 ws angular87) 11 1 = true := by decide +kernel
theorem yc87_12 : block (columnOK true (flip 87) yv87 ws angular87) 12 1 = true := by decide +kernel
theorem yc87_13 : block (columnOK true (flip 87) yv87 ws angular87) 13 1 = true := by decide +kernel
theorem yc87_14 : block (columnOK true (flip 87) yv87 ws angular87) 14 1 = true := by decide +kernel
theorem yc87_15 : block (columnOK true (flip 87) yv87 ws angular87) 15 1 = true := by decide +kernel
theorem yc87_16 : block (columnOK true (flip 87) yv87 ws angular87) 16 1 = true := by decide +kernel
theorem yc87_17 : block (columnOK true (flip 87) yv87 ws angular87) 17 1 = true := by decide +kernel
theorem yc87_18 : block (columnOK true (flip 87) yv87 ws angular87) 18 1 = true := by decide +kernel
theorem yc87_19 : block (columnOK true (flip 87) yv87 ws angular87) 19 1 = true := by decide +kernel
theorem yc87_20 : block (columnOK true (flip 87) yv87 ws angular87) 20 1 = true := by decide +kernel
theorem yc87_21 : block (columnOK true (flip 87) yv87 ws angular87) 21 1 = true := by decide +kernel
theorem yc87_22 : block (columnOK true (flip 87) yv87 ws angular87) 22 1 = true := by decide +kernel
theorem yc87_23 : block (columnOK true (flip 87) yv87 ws angular87) 23 1 = true := by decide +kernel
theorem yc87_24 : block (columnOK true (flip 87) yv87 ws angular87) 24 1 = true := by decide +kernel
theorem yc87_25 : block (columnOK true (flip 87) yv87 ws angular87) 25 1 = true := by decide +kernel
theorem yc87_26 : block (columnOK true (flip 87) yv87 ws angular87) 26 1 = true := by decide +kernel
theorem yc87_27 : block (columnOK true (flip 87) yv87 ws angular87) 27 1 = true := by decide +kernel
theorem yc87_28 : block (columnOK true (flip 87) yv87 ws angular87) 28 1 = true := by decide +kernel
theorem yc87_29 : block (columnOK true (flip 87) yv87 ws angular87) 29 1 = true := by decide +kernel
theorem yc87_30 : block (columnOK true (flip 87) yv87 ws angular87) 30 1 = true := by decide +kernel
theorem yc87_31 : block (columnOK true (flip 87) yv87 ws angular87) 31 1 = true := by decide +kernel
theorem yc87_32 : block (columnOK true (flip 87) yv87 ws angular87) 32 1 = true := by decide +kernel
theorem yc87_33 : block (columnOK true (flip 87) yv87 ws angular87) 33 1 = true := by decide +kernel
theorem yc87_34 : block (columnOK true (flip 87) yv87 ws angular87) 34 1 = true := by decide +kernel
theorem yc87_35 : block (columnOK true (flip 87) yv87 ws angular87) 35 1 = true := by decide +kernel
theorem yc87_36 : block (columnOK true (flip 87) yv87 ws angular87) 36 1 = true := by decide +kernel
theorem yc87_37 : block (columnOK true (flip 87) yv87 ws angular87) 37 1 = true := by decide +kernel
theorem yc87_38 : block (columnOK true (flip 87) yv87 ws angular87) 38 1 = true := by decide +kernel
theorem yc87_39 : block (columnOK true (flip 87) yv87 ws angular87) 39 1 = true := by decide +kernel
theorem yc87_40 : block (columnOK true (flip 87) yv87 ws angular87) 40 1 = true := by decide +kernel
theorem yc87_41 : block (columnOK true (flip 87) yv87 ws angular87) 41 1 = true := by decide +kernel
theorem yc87_42 : block (columnOK true (flip 87) yv87 ws angular87) 42 1 = true := by decide +kernel
theorem yc87_43 : block (columnOK true (flip 87) yv87 ws angular87) 43 1 = true := by decide +kernel
theorem yc87_44 : block (columnOK true (flip 87) yv87 ws angular87) 44 1 = true := by decide +kernel
theorem yc87_45 : block (columnOK true (flip 87) yv87 ws angular87) 45 1 = true := by decide +kernel
theorem yc87_46 : block (columnOK true (flip 87) yv87 ws angular87) 46 1 = true := by decide +kernel
theorem yc87_47 : block (columnOK true (flip 87) yv87 ws angular87) 47 1 = true := by decide +kernel
theorem yc87_48 : block (columnOK true (flip 87) yv87 ws angular87) 48 1 = true := by decide +kernel
theorem yc87_49 : block (columnOK true (flip 87) yv87 ws angular87) 49 1 = true := by decide +kernel
theorem yc87_50 : block (columnOK true (flip 87) yv87 ws angular87) 50 1 = true := by decide +kernel
theorem yc87_51 : block (columnOK true (flip 87) yv87 ws angular87) 51 1 = true := by decide +kernel
theorem yc87_52 : block (columnOK true (flip 87) yv87 ws angular87) 52 1 = true := by decide +kernel
theorem yc87_53 : block (columnOK true (flip 87) yv87 ws angular87) 53 1 = true := by decide +kernel
theorem yc87_54 : block (columnOK true (flip 87) yv87 ws angular87) 54 1 = true := by decide +kernel
theorem yc87_55 : block (columnOK true (flip 87) yv87 ws angular87) 55 1 = true := by decide +kernel
theorem yc87_56 : block (columnOK true (flip 87) yv87 ws angular87) 56 1 = true := by decide +kernel
theorem yc87_57 : block (columnOK true (flip 87) yv87 ws angular87) 57 1 = true := by decide +kernel
theorem yc87_58 : block (columnOK true (flip 87) yv87 ws angular87) 58 1 = true := by decide +kernel
theorem yc87_59 : block (columnOK true (flip 87) yv87 ws angular87) 59 1 = true := by decide +kernel
theorem yc87_60 : block (columnOK true (flip 87) yv87 ws angular87) 60 1 = true := by decide +kernel
theorem yc87 : every (columnOK true (flip 87) yv87 ws angular87) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc87_0 yc87_1 rfl rfl) yc87_2 rfl rfl) yc87_3 rfl rfl) yc87_4 rfl rfl) yc87_5 rfl rfl) yc87_6 rfl rfl) yc87_7 rfl rfl) yc87_8 rfl rfl) yc87_9 rfl rfl) yc87_10 rfl rfl) yc87_11 rfl rfl) yc87_12 rfl rfl) yc87_13 rfl rfl) yc87_14 rfl rfl) yc87_15 rfl rfl) yc87_16 rfl rfl) yc87_17 rfl rfl) yc87_18 rfl rfl) yc87_19 rfl rfl) yc87_20 rfl rfl) yc87_21 rfl rfl) yc87_22 rfl rfl) yc87_23 rfl rfl) yc87_24 rfl rfl) yc87_25 rfl rfl) yc87_26 rfl rfl) yc87_27 rfl rfl) yc87_28 rfl rfl) yc87_29 rfl rfl) yc87_30 rfl rfl) yc87_31 rfl rfl) yc87_32 rfl rfl) yc87_33 rfl rfl) yc87_34 rfl rfl) yc87_35 rfl rfl) yc87_36 rfl rfl) yc87_37 rfl rfl) yc87_38 rfl rfl) yc87_39 rfl rfl) yc87_40 rfl rfl) yc87_41 rfl rfl) yc87_42 rfl rfl) yc87_43 rfl rfl) yc87_44 rfl rfl) yc87_45 rfl rfl) yc87_46 rfl rfl) yc87_47 rfl rfl) yc87_48 rfl rfl) yc87_49 rfl rfl) yc87_50 rfl rfl) yc87_51 rfl rfl) yc87_52 rfl rfl) yc87_53 rfl rfl) yc87_54 rfl rfl) yc87_55 rfl rfl) yc87_56 rfl rfl) yc87_57 rfl rfl) yc87_58 rfl rfl) yc87_59 rfl rfl) yc87_60 rfl rfl)
theorem yl87 : link 1026 true (flip 87) (read b87) yv87 ws angular87 = true :=
  linkFull yt87 yc87 (by decide +kernel)
theorem mid87 : intermediateOK angular87 = true := by decide +kernel
theorem yc184_0 : block (columnOK true (flip 184) yv87 ws angular184) 0 1 = true := by decide +kernel
theorem yc184_1 : block (columnOK true (flip 184) yv87 ws angular184) 1 1 = true := by decide +kernel
theorem yc184_2 : block (columnOK true (flip 184) yv87 ws angular184) 2 1 = true := by decide +kernel
theorem yc184_3 : block (columnOK true (flip 184) yv87 ws angular184) 3 1 = true := by decide +kernel
theorem yc184_4 : block (columnOK true (flip 184) yv87 ws angular184) 4 1 = true := by decide +kernel
theorem yc184_5 : block (columnOK true (flip 184) yv87 ws angular184) 5 1 = true := by decide +kernel
theorem yc184_6 : block (columnOK true (flip 184) yv87 ws angular184) 6 1 = true := by decide +kernel
theorem yc184_7 : block (columnOK true (flip 184) yv87 ws angular184) 7 1 = true := by decide +kernel
theorem yc184_8 : block (columnOK true (flip 184) yv87 ws angular184) 8 1 = true := by decide +kernel
theorem yc184_9 : block (columnOK true (flip 184) yv87 ws angular184) 9 1 = true := by decide +kernel
theorem yc184_10 : block (columnOK true (flip 184) yv87 ws angular184) 10 1 = true := by decide +kernel
theorem yc184_11 : block (columnOK true (flip 184) yv87 ws angular184) 11 1 = true := by decide +kernel
theorem yc184_12 : block (columnOK true (flip 184) yv87 ws angular184) 12 1 = true := by decide +kernel
theorem yc184_13 : block (columnOK true (flip 184) yv87 ws angular184) 13 1 = true := by decide +kernel
theorem yc184_14 : block (columnOK true (flip 184) yv87 ws angular184) 14 1 = true := by decide +kernel
theorem yc184_15 : block (columnOK true (flip 184) yv87 ws angular184) 15 1 = true := by decide +kernel
theorem yc184_16 : block (columnOK true (flip 184) yv87 ws angular184) 16 1 = true := by decide +kernel
theorem yc184_17 : block (columnOK true (flip 184) yv87 ws angular184) 17 1 = true := by decide +kernel
theorem yc184_18 : block (columnOK true (flip 184) yv87 ws angular184) 18 1 = true := by decide +kernel
theorem yc184_19 : block (columnOK true (flip 184) yv87 ws angular184) 19 1 = true := by decide +kernel
theorem yc184_20 : block (columnOK true (flip 184) yv87 ws angular184) 20 1 = true := by decide +kernel
theorem yc184_21 : block (columnOK true (flip 184) yv87 ws angular184) 21 1 = true := by decide +kernel
theorem yc184_22 : block (columnOK true (flip 184) yv87 ws angular184) 22 1 = true := by decide +kernel
theorem yc184_23 : block (columnOK true (flip 184) yv87 ws angular184) 23 1 = true := by decide +kernel
theorem yc184_24 : block (columnOK true (flip 184) yv87 ws angular184) 24 1 = true := by decide +kernel
theorem yc184_25 : block (columnOK true (flip 184) yv87 ws angular184) 25 1 = true := by decide +kernel
theorem yc184_26 : block (columnOK true (flip 184) yv87 ws angular184) 26 1 = true := by decide +kernel
theorem yc184_27 : block (columnOK true (flip 184) yv87 ws angular184) 27 1 = true := by decide +kernel
theorem yc184_28 : block (columnOK true (flip 184) yv87 ws angular184) 28 1 = true := by decide +kernel
theorem yc184_29 : block (columnOK true (flip 184) yv87 ws angular184) 29 1 = true := by decide +kernel
theorem yc184_30 : block (columnOK true (flip 184) yv87 ws angular184) 30 1 = true := by decide +kernel
theorem yc184_31 : block (columnOK true (flip 184) yv87 ws angular184) 31 1 = true := by decide +kernel
theorem yc184_32 : block (columnOK true (flip 184) yv87 ws angular184) 32 1 = true := by decide +kernel
theorem yc184_33 : block (columnOK true (flip 184) yv87 ws angular184) 33 1 = true := by decide +kernel
theorem yc184_34 : block (columnOK true (flip 184) yv87 ws angular184) 34 1 = true := by decide +kernel
theorem yc184_35 : block (columnOK true (flip 184) yv87 ws angular184) 35 1 = true := by decide +kernel
theorem yc184_36 : block (columnOK true (flip 184) yv87 ws angular184) 36 1 = true := by decide +kernel
theorem yc184_37 : block (columnOK true (flip 184) yv87 ws angular184) 37 1 = true := by decide +kernel
theorem yc184_38 : block (columnOK true (flip 184) yv87 ws angular184) 38 1 = true := by decide +kernel
theorem yc184_39 : block (columnOK true (flip 184) yv87 ws angular184) 39 1 = true := by decide +kernel
theorem yc184_40 : block (columnOK true (flip 184) yv87 ws angular184) 40 1 = true := by decide +kernel
theorem yc184_41 : block (columnOK true (flip 184) yv87 ws angular184) 41 1 = true := by decide +kernel
theorem yc184_42 : block (columnOK true (flip 184) yv87 ws angular184) 42 1 = true := by decide +kernel
theorem yc184_43 : block (columnOK true (flip 184) yv87 ws angular184) 43 1 = true := by decide +kernel
theorem yc184_44 : block (columnOK true (flip 184) yv87 ws angular184) 44 1 = true := by decide +kernel
theorem yc184_45 : block (columnOK true (flip 184) yv87 ws angular184) 45 1 = true := by decide +kernel
theorem yc184_46 : block (columnOK true (flip 184) yv87 ws angular184) 46 1 = true := by decide +kernel
theorem yc184_47 : block (columnOK true (flip 184) yv87 ws angular184) 47 1 = true := by decide +kernel
theorem yc184_48 : block (columnOK true (flip 184) yv87 ws angular184) 48 1 = true := by decide +kernel
theorem yc184_49 : block (columnOK true (flip 184) yv87 ws angular184) 49 1 = true := by decide +kernel
theorem yc184_50 : block (columnOK true (flip 184) yv87 ws angular184) 50 1 = true := by decide +kernel
theorem yc184_51 : block (columnOK true (flip 184) yv87 ws angular184) 51 1 = true := by decide +kernel
theorem yc184_52 : block (columnOK true (flip 184) yv87 ws angular184) 52 1 = true := by decide +kernel
theorem yc184_53 : block (columnOK true (flip 184) yv87 ws angular184) 53 1 = true := by decide +kernel
theorem yc184_54 : block (columnOK true (flip 184) yv87 ws angular184) 54 1 = true := by decide +kernel
theorem yc184_55 : block (columnOK true (flip 184) yv87 ws angular184) 55 1 = true := by decide +kernel
theorem yc184_56 : block (columnOK true (flip 184) yv87 ws angular184) 56 1 = true := by decide +kernel
theorem yc184_57 : block (columnOK true (flip 184) yv87 ws angular184) 57 1 = true := by decide +kernel
theorem yc184_58 : block (columnOK true (flip 184) yv87 ws angular184) 58 1 = true := by decide +kernel
theorem yc184_59 : block (columnOK true (flip 184) yv87 ws angular184) 59 1 = true := by decide +kernel
theorem yc184_60 : block (columnOK true (flip 184) yv87 ws angular184) 60 1 = true := by decide +kernel
theorem yc184 : every (columnOK true (flip 184) yv87 ws angular184) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc184_0 yc184_1 rfl rfl) yc184_2 rfl rfl) yc184_3 rfl rfl) yc184_4 rfl rfl) yc184_5 rfl rfl) yc184_6 rfl rfl) yc184_7 rfl rfl) yc184_8 rfl rfl) yc184_9 rfl rfl) yc184_10 rfl rfl) yc184_11 rfl rfl) yc184_12 rfl rfl) yc184_13 rfl rfl) yc184_14 rfl rfl) yc184_15 rfl rfl) yc184_16 rfl rfl) yc184_17 rfl rfl) yc184_18 rfl rfl) yc184_19 rfl rfl) yc184_20 rfl rfl) yc184_21 rfl rfl) yc184_22 rfl rfl) yc184_23 rfl rfl) yc184_24 rfl rfl) yc184_25 rfl rfl) yc184_26 rfl rfl) yc184_27 rfl rfl) yc184_28 rfl rfl) yc184_29 rfl rfl) yc184_30 rfl rfl) yc184_31 rfl rfl) yc184_32 rfl rfl) yc184_33 rfl rfl) yc184_34 rfl rfl) yc184_35 rfl rfl) yc184_36 rfl rfl) yc184_37 rfl rfl) yc184_38 rfl rfl) yc184_39 rfl rfl) yc184_40 rfl rfl) yc184_41 rfl rfl) yc184_42 rfl rfl) yc184_43 rfl rfl) yc184_44 rfl rfl) yc184_45 rfl rfl) yc184_46 rfl rfl) yc184_47 rfl rfl) yc184_48 rfl rfl) yc184_49 rfl rfl) yc184_50 rfl rfl) yc184_51 rfl rfl) yc184_52 rfl rfl) yc184_53 rfl rfl) yc184_54 rfl rfl) yc184_55 rfl rfl) yc184_56 rfl rfl) yc184_57 rfl rfl) yc184_58 rfl rfl) yc184_59 rfl rfl) yc184_60 rfl rfl)
theorem yl184 : link 1026 true (flip 184) (read b87) yv87 ws angular184 = true :=
  linkFull yt87 yc184 (by decide +kernel)
theorem mid184 : intermediateOK angular184 = true := by decide +kernel
