import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a29 : Data := yReal 29
def b29 : Data := yImag 29
theorem yr29_0 : block (angChecks 29 a29 b29) 0 34 = true := angBlock_to_block 29 a29 b29 0 34 (by decide +kernel)
theorem yr29_1 : block (angChecks 29 a29 b29) 34 34 = true := angBlock_to_block 29 a29 b29 34 34 (by decide +kernel)
theorem yr29_2 : block (angChecks 29 a29 b29) 68 34 = true := angBlock_to_block 29 a29 b29 68 34 (by decide +kernel)
theorem yr29_3 : block (angChecks 29 a29 b29) 102 34 = true := angBlock_to_block 29 a29 b29 102 34 (by decide +kernel)
theorem yr29_4 : block (angChecks 29 a29 b29) 136 34 = true := angBlock_to_block 29 a29 b29 136 34 (by decide +kernel)
theorem yr29_5 : block (angChecks 29 a29 b29) 170 34 = true := angBlock_to_block 29 a29 b29 170 34 (by decide +kernel)
theorem yr29_6 : block (angChecks 29 a29 b29) 204 34 = true := angBlock_to_block 29 a29 b29 204 34 (by decide +kernel)
theorem yr29_7 : block (angChecks 29 a29 b29) 238 34 = true := angBlock_to_block 29 a29 b29 238 34 (by decide +kernel)
theorem yr29_8 : block (angChecks 29 a29 b29) 272 34 = true := angBlock_to_block 29 a29 b29 272 34 (by decide +kernel)
theorem yr29_9 : block (angChecks 29 a29 b29) 306 34 = true := angBlock_to_block 29 a29 b29 306 34 (by decide +kernel)
theorem yr29_10 : block (angChecks 29 a29 b29) 340 34 = true := angBlock_to_block 29 a29 b29 340 34 (by decide +kernel)
theorem yr29_11 : block (angChecks 29 a29 b29) 374 34 = true := angBlock_to_block 29 a29 b29 374 34 (by decide +kernel)
theorem yr29_12 : block (angChecks 29 a29 b29) 408 34 = true := angBlock_to_block 29 a29 b29 408 34 (by decide +kernel)
theorem yr29_13 : block (angChecks 29 a29 b29) 442 34 = true := angBlock_to_block 29 a29 b29 442 34 (by decide +kernel)
theorem yr29_14 : block (angChecks 29 a29 b29) 476 34 = true := angBlock_to_block 29 a29 b29 476 34 (by decide +kernel)
theorem yr29_15 : block (angChecks 29 a29 b29) 510 34 = true := angBlock_to_block 29 a29 b29 510 34 (by decide +kernel)
theorem yr29_16 : block (angChecks 29 a29 b29) 544 34 = true := angBlock_to_block 29 a29 b29 544 34 (by decide +kernel)
theorem yr29_17 : block (angChecks 29 a29 b29) 578 34 = true := angBlock_to_block 29 a29 b29 578 34 (by decide +kernel)
theorem yr29_18 : block (angChecks 29 a29 b29) 612 34 = true := angBlock_to_block 29 a29 b29 612 34 (by decide +kernel)
theorem yr29_19 : block (angChecks 29 a29 b29) 646 34 = true := angBlock_to_block 29 a29 b29 646 34 (by decide +kernel)
theorem yr29_20 : block (angChecks 29 a29 b29) 680 34 = true := angBlock_to_block 29 a29 b29 680 34 (by decide +kernel)
theorem yr29_21 : block (angChecks 29 a29 b29) 714 34 = true := angBlock_to_block 29 a29 b29 714 34 (by decide +kernel)
theorem yr29_22 : block (angChecks 29 a29 b29) 748 34 = true := angBlock_to_block 29 a29 b29 748 34 (by decide +kernel)
theorem yr29_23 : block (angChecks 29 a29 b29) 782 34 = true := angBlock_to_block 29 a29 b29 782 34 (by decide +kernel)
theorem yr29_24 : block (angChecks 29 a29 b29) 816 34 = true := angBlock_to_block 29 a29 b29 816 34 (by decide +kernel)
theorem yr29_25 : block (angChecks 29 a29 b29) 850 34 = true := angBlock_to_block 29 a29 b29 850 34 (by decide +kernel)
theorem yr29_26 : block (angChecks 29 a29 b29) 884 34 = true := angBlock_to_block 29 a29 b29 884 34 (by decide +kernel)
theorem yr29_27 : block (angChecks 29 a29 b29) 918 34 = true := angBlock_to_block 29 a29 b29 918 34 (by decide +kernel)
theorem yr29_28 : block (angChecks 29 a29 b29) 952 34 = true := angBlock_to_block 29 a29 b29 952 34 (by decide +kernel)
theorem yr29_29 : block (angChecks 29 a29 b29) 986 34 = true := angBlock_to_block 29 a29 b29 986 34 (by decide +kernel)
theorem yr29_30 : block (angChecks 29 a29 b29) 1020 6 = true := angBlock_to_block 29 a29 b29 1020 6 (by decide +kernel)
theorem yr29 : angularOK (ycell 29) (read a29) (read b29) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr29_0 yr29_1 rfl rfl) yr29_2 rfl rfl) yr29_3 rfl rfl) yr29_4 rfl rfl) yr29_5 rfl rfl) yr29_6 rfl rfl) yr29_7 rfl rfl) yr29_8 rfl rfl) yr29_9 rfl rfl) yr29_10 rfl rfl) yr29_11 rfl rfl) yr29_12 rfl rfl) yr29_13 rfl rfl) yr29_14 rfl rfl) yr29_15 rfl rfl) yr29_16 rfl rfl) yr29_17 rfl rfl) yr29_18 rfl rfl) yr29_19 rfl rfl) yr29_20 rfl rfl) yr29_21 rfl rfl) yr29_22 rfl rfl) yr29_23 rfl rfl) yr29_24 rfl rfl) yr29_25 rfl rfl) yr29_26 rfl rfl) yr29_27 rfl rfl) yr29_28 rfl rfl) yr29_29 rfl rfl) yr29_30 rfl rfl) (by decide +kernel)

def yv29 : PackedRows := yPacked 29
theorem yt29_0 : block (taylorOK (read b29) yv29) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 0 65 (by decide +kernel)
theorem yt29_1 : block (taylorOK (read b29) yv29) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 65 65 (by decide +kernel)
theorem yt29_2 : block (taylorOK (read b29) yv29) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 130 65 (by decide +kernel)
theorem yt29_3 : block (taylorOK (read b29) yv29) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 195 65 (by decide +kernel)
theorem yt29_4 : block (taylorOK (read b29) yv29) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 260 65 (by decide +kernel)
theorem yt29_5 : block (taylorOK (read b29) yv29) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 325 65 (by decide +kernel)
theorem yt29_6 : block (taylorOK (read b29) yv29) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 390 65 (by decide +kernel)
theorem yt29_7 : block (taylorOK (read b29) yv29) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 455 65 (by decide +kernel)
theorem yt29_8 : block (taylorOK (read b29) yv29) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 520 65 (by decide +kernel)
theorem yt29_9 : block (taylorOK (read b29) yv29) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 585 65 (by decide +kernel)
theorem yt29_10 : block (taylorOK (read b29) yv29) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 650 65 (by decide +kernel)
theorem yt29_11 : block (taylorOK (read b29) yv29) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 715 65 (by decide +kernel)
theorem yt29_12 : block (taylorOK (read b29) yv29) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 780 65 (by decide +kernel)
theorem yt29_13 : block (taylorOK (read b29) yv29) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 845 65 (by decide +kernel)
theorem yt29_14 : block (taylorOK (read b29) yv29) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 910 65 (by decide +kernel)
theorem yt29_15 : block (taylorOK (read b29) yv29) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b29 yv29 975 51 (by decide +kernel)
theorem yt29 : every (taylorOK (read b29) yv29) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt29_0 yt29_1 rfl rfl) yt29_2 rfl rfl) yt29_3 rfl rfl) yt29_4 rfl rfl) yt29_5 rfl rfl) yt29_6 rfl rfl) yt29_7 rfl rfl) yt29_8 rfl rfl) yt29_9 rfl rfl) yt29_10 rfl rfl) yt29_11 rfl rfl) yt29_12 rfl rfl) yt29_13 rfl rfl) yt29_14 rfl rfl) yt29_15 rfl rfl)
theorem yc29_0 : block (columnOK true (flip 29) yv29 ws angular29) 0 1 = true := by decide +kernel
theorem yc29_1 : block (columnOK true (flip 29) yv29 ws angular29) 1 1 = true := by decide +kernel
theorem yc29_2 : block (columnOK true (flip 29) yv29 ws angular29) 2 1 = true := by decide +kernel
theorem yc29_3 : block (columnOK true (flip 29) yv29 ws angular29) 3 1 = true := by decide +kernel
theorem yc29_4 : block (columnOK true (flip 29) yv29 ws angular29) 4 1 = true := by decide +kernel
theorem yc29_5 : block (columnOK true (flip 29) yv29 ws angular29) 5 1 = true := by decide +kernel
theorem yc29_6 : block (columnOK true (flip 29) yv29 ws angular29) 6 1 = true := by decide +kernel
theorem yc29_7 : block (columnOK true (flip 29) yv29 ws angular29) 7 1 = true := by decide +kernel
theorem yc29_8 : block (columnOK true (flip 29) yv29 ws angular29) 8 1 = true := by decide +kernel
theorem yc29_9 : block (columnOK true (flip 29) yv29 ws angular29) 9 1 = true := by decide +kernel
theorem yc29_10 : block (columnOK true (flip 29) yv29 ws angular29) 10 1 = true := by decide +kernel
theorem yc29_11 : block (columnOK true (flip 29) yv29 ws angular29) 11 1 = true := by decide +kernel
theorem yc29_12 : block (columnOK true (flip 29) yv29 ws angular29) 12 1 = true := by decide +kernel
theorem yc29_13 : block (columnOK true (flip 29) yv29 ws angular29) 13 1 = true := by decide +kernel
theorem yc29_14 : block (columnOK true (flip 29) yv29 ws angular29) 14 1 = true := by decide +kernel
theorem yc29_15 : block (columnOK true (flip 29) yv29 ws angular29) 15 1 = true := by decide +kernel
theorem yc29_16 : block (columnOK true (flip 29) yv29 ws angular29) 16 1 = true := by decide +kernel
theorem yc29_17 : block (columnOK true (flip 29) yv29 ws angular29) 17 1 = true := by decide +kernel
theorem yc29_18 : block (columnOK true (flip 29) yv29 ws angular29) 18 1 = true := by decide +kernel
theorem yc29_19 : block (columnOK true (flip 29) yv29 ws angular29) 19 1 = true := by decide +kernel
theorem yc29_20 : block (columnOK true (flip 29) yv29 ws angular29) 20 1 = true := by decide +kernel
theorem yc29_21 : block (columnOK true (flip 29) yv29 ws angular29) 21 1 = true := by decide +kernel
theorem yc29_22 : block (columnOK true (flip 29) yv29 ws angular29) 22 1 = true := by decide +kernel
theorem yc29_23 : block (columnOK true (flip 29) yv29 ws angular29) 23 1 = true := by decide +kernel
theorem yc29_24 : block (columnOK true (flip 29) yv29 ws angular29) 24 1 = true := by decide +kernel
theorem yc29_25 : block (columnOK true (flip 29) yv29 ws angular29) 25 1 = true := by decide +kernel
theorem yc29_26 : block (columnOK true (flip 29) yv29 ws angular29) 26 1 = true := by decide +kernel
theorem yc29_27 : block (columnOK true (flip 29) yv29 ws angular29) 27 1 = true := by decide +kernel
theorem yc29_28 : block (columnOK true (flip 29) yv29 ws angular29) 28 1 = true := by decide +kernel
theorem yc29_29 : block (columnOK true (flip 29) yv29 ws angular29) 29 1 = true := by decide +kernel
theorem yc29_30 : block (columnOK true (flip 29) yv29 ws angular29) 30 1 = true := by decide +kernel
theorem yc29_31 : block (columnOK true (flip 29) yv29 ws angular29) 31 1 = true := by decide +kernel
theorem yc29_32 : block (columnOK true (flip 29) yv29 ws angular29) 32 1 = true := by decide +kernel
theorem yc29_33 : block (columnOK true (flip 29) yv29 ws angular29) 33 1 = true := by decide +kernel
theorem yc29_34 : block (columnOK true (flip 29) yv29 ws angular29) 34 1 = true := by decide +kernel
theorem yc29_35 : block (columnOK true (flip 29) yv29 ws angular29) 35 1 = true := by decide +kernel
theorem yc29_36 : block (columnOK true (flip 29) yv29 ws angular29) 36 1 = true := by decide +kernel
theorem yc29_37 : block (columnOK true (flip 29) yv29 ws angular29) 37 1 = true := by decide +kernel
theorem yc29_38 : block (columnOK true (flip 29) yv29 ws angular29) 38 1 = true := by decide +kernel
theorem yc29_39 : block (columnOK true (flip 29) yv29 ws angular29) 39 1 = true := by decide +kernel
theorem yc29_40 : block (columnOK true (flip 29) yv29 ws angular29) 40 1 = true := by decide +kernel
theorem yc29_41 : block (columnOK true (flip 29) yv29 ws angular29) 41 1 = true := by decide +kernel
theorem yc29_42 : block (columnOK true (flip 29) yv29 ws angular29) 42 1 = true := by decide +kernel
theorem yc29_43 : block (columnOK true (flip 29) yv29 ws angular29) 43 1 = true := by decide +kernel
theorem yc29_44 : block (columnOK true (flip 29) yv29 ws angular29) 44 1 = true := by decide +kernel
theorem yc29_45 : block (columnOK true (flip 29) yv29 ws angular29) 45 1 = true := by decide +kernel
theorem yc29_46 : block (columnOK true (flip 29) yv29 ws angular29) 46 1 = true := by decide +kernel
theorem yc29_47 : block (columnOK true (flip 29) yv29 ws angular29) 47 1 = true := by decide +kernel
theorem yc29_48 : block (columnOK true (flip 29) yv29 ws angular29) 48 1 = true := by decide +kernel
theorem yc29_49 : block (columnOK true (flip 29) yv29 ws angular29) 49 1 = true := by decide +kernel
theorem yc29_50 : block (columnOK true (flip 29) yv29 ws angular29) 50 1 = true := by decide +kernel
theorem yc29_51 : block (columnOK true (flip 29) yv29 ws angular29) 51 1 = true := by decide +kernel
theorem yc29_52 : block (columnOK true (flip 29) yv29 ws angular29) 52 1 = true := by decide +kernel
theorem yc29_53 : block (columnOK true (flip 29) yv29 ws angular29) 53 1 = true := by decide +kernel
theorem yc29_54 : block (columnOK true (flip 29) yv29 ws angular29) 54 1 = true := by decide +kernel
theorem yc29_55 : block (columnOK true (flip 29) yv29 ws angular29) 55 1 = true := by decide +kernel
theorem yc29_56 : block (columnOK true (flip 29) yv29 ws angular29) 56 1 = true := by decide +kernel
theorem yc29_57 : block (columnOK true (flip 29) yv29 ws angular29) 57 1 = true := by decide +kernel
theorem yc29_58 : block (columnOK true (flip 29) yv29 ws angular29) 58 1 = true := by decide +kernel
theorem yc29_59 : block (columnOK true (flip 29) yv29 ws angular29) 59 1 = true := by decide +kernel
theorem yc29_60 : block (columnOK true (flip 29) yv29 ws angular29) 60 1 = true := by decide +kernel
theorem yc29 : every (columnOK true (flip 29) yv29 ws angular29) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc29_0 yc29_1 rfl rfl) yc29_2 rfl rfl) yc29_3 rfl rfl) yc29_4 rfl rfl) yc29_5 rfl rfl) yc29_6 rfl rfl) yc29_7 rfl rfl) yc29_8 rfl rfl) yc29_9 rfl rfl) yc29_10 rfl rfl) yc29_11 rfl rfl) yc29_12 rfl rfl) yc29_13 rfl rfl) yc29_14 rfl rfl) yc29_15 rfl rfl) yc29_16 rfl rfl) yc29_17 rfl rfl) yc29_18 rfl rfl) yc29_19 rfl rfl) yc29_20 rfl rfl) yc29_21 rfl rfl) yc29_22 rfl rfl) yc29_23 rfl rfl) yc29_24 rfl rfl) yc29_25 rfl rfl) yc29_26 rfl rfl) yc29_27 rfl rfl) yc29_28 rfl rfl) yc29_29 rfl rfl) yc29_30 rfl rfl) yc29_31 rfl rfl) yc29_32 rfl rfl) yc29_33 rfl rfl) yc29_34 rfl rfl) yc29_35 rfl rfl) yc29_36 rfl rfl) yc29_37 rfl rfl) yc29_38 rfl rfl) yc29_39 rfl rfl) yc29_40 rfl rfl) yc29_41 rfl rfl) yc29_42 rfl rfl) yc29_43 rfl rfl) yc29_44 rfl rfl) yc29_45 rfl rfl) yc29_46 rfl rfl) yc29_47 rfl rfl) yc29_48 rfl rfl) yc29_49 rfl rfl) yc29_50 rfl rfl) yc29_51 rfl rfl) yc29_52 rfl rfl) yc29_53 rfl rfl) yc29_54 rfl rfl) yc29_55 rfl rfl) yc29_56 rfl rfl) yc29_57 rfl rfl) yc29_58 rfl rfl) yc29_59 rfl rfl) yc29_60 rfl rfl)
theorem yl29 : link 1026 true (flip 29) (read b29) yv29 ws angular29 = true :=
  linkFull yt29 yc29 (by decide +kernel)
theorem mid29 : intermediateOK angular29 = true := by decide +kernel
theorem yc126_0 : block (columnOK true (flip 126) yv29 ws angular126) 0 1 = true := by decide +kernel
theorem yc126_1 : block (columnOK true (flip 126) yv29 ws angular126) 1 1 = true := by decide +kernel
theorem yc126_2 : block (columnOK true (flip 126) yv29 ws angular126) 2 1 = true := by decide +kernel
theorem yc126_3 : block (columnOK true (flip 126) yv29 ws angular126) 3 1 = true := by decide +kernel
theorem yc126_4 : block (columnOK true (flip 126) yv29 ws angular126) 4 1 = true := by decide +kernel
theorem yc126_5 : block (columnOK true (flip 126) yv29 ws angular126) 5 1 = true := by decide +kernel
theorem yc126_6 : block (columnOK true (flip 126) yv29 ws angular126) 6 1 = true := by decide +kernel
theorem yc126_7 : block (columnOK true (flip 126) yv29 ws angular126) 7 1 = true := by decide +kernel
theorem yc126_8 : block (columnOK true (flip 126) yv29 ws angular126) 8 1 = true := by decide +kernel
theorem yc126_9 : block (columnOK true (flip 126) yv29 ws angular126) 9 1 = true := by decide +kernel
theorem yc126_10 : block (columnOK true (flip 126) yv29 ws angular126) 10 1 = true := by decide +kernel
theorem yc126_11 : block (columnOK true (flip 126) yv29 ws angular126) 11 1 = true := by decide +kernel
theorem yc126_12 : block (columnOK true (flip 126) yv29 ws angular126) 12 1 = true := by decide +kernel
theorem yc126_13 : block (columnOK true (flip 126) yv29 ws angular126) 13 1 = true := by decide +kernel
theorem yc126_14 : block (columnOK true (flip 126) yv29 ws angular126) 14 1 = true := by decide +kernel
theorem yc126_15 : block (columnOK true (flip 126) yv29 ws angular126) 15 1 = true := by decide +kernel
theorem yc126_16 : block (columnOK true (flip 126) yv29 ws angular126) 16 1 = true := by decide +kernel
theorem yc126_17 : block (columnOK true (flip 126) yv29 ws angular126) 17 1 = true := by decide +kernel
theorem yc126_18 : block (columnOK true (flip 126) yv29 ws angular126) 18 1 = true := by decide +kernel
theorem yc126_19 : block (columnOK true (flip 126) yv29 ws angular126) 19 1 = true := by decide +kernel
theorem yc126_20 : block (columnOK true (flip 126) yv29 ws angular126) 20 1 = true := by decide +kernel
theorem yc126_21 : block (columnOK true (flip 126) yv29 ws angular126) 21 1 = true := by decide +kernel
theorem yc126_22 : block (columnOK true (flip 126) yv29 ws angular126) 22 1 = true := by decide +kernel
theorem yc126_23 : block (columnOK true (flip 126) yv29 ws angular126) 23 1 = true := by decide +kernel
theorem yc126_24 : block (columnOK true (flip 126) yv29 ws angular126) 24 1 = true := by decide +kernel
theorem yc126_25 : block (columnOK true (flip 126) yv29 ws angular126) 25 1 = true := by decide +kernel
theorem yc126_26 : block (columnOK true (flip 126) yv29 ws angular126) 26 1 = true := by decide +kernel
theorem yc126_27 : block (columnOK true (flip 126) yv29 ws angular126) 27 1 = true := by decide +kernel
theorem yc126_28 : block (columnOK true (flip 126) yv29 ws angular126) 28 1 = true := by decide +kernel
theorem yc126_29 : block (columnOK true (flip 126) yv29 ws angular126) 29 1 = true := by decide +kernel
theorem yc126_30 : block (columnOK true (flip 126) yv29 ws angular126) 30 1 = true := by decide +kernel
theorem yc126_31 : block (columnOK true (flip 126) yv29 ws angular126) 31 1 = true := by decide +kernel
theorem yc126_32 : block (columnOK true (flip 126) yv29 ws angular126) 32 1 = true := by decide +kernel
theorem yc126_33 : block (columnOK true (flip 126) yv29 ws angular126) 33 1 = true := by decide +kernel
theorem yc126_34 : block (columnOK true (flip 126) yv29 ws angular126) 34 1 = true := by decide +kernel
theorem yc126_35 : block (columnOK true (flip 126) yv29 ws angular126) 35 1 = true := by decide +kernel
theorem yc126_36 : block (columnOK true (flip 126) yv29 ws angular126) 36 1 = true := by decide +kernel
theorem yc126_37 : block (columnOK true (flip 126) yv29 ws angular126) 37 1 = true := by decide +kernel
theorem yc126_38 : block (columnOK true (flip 126) yv29 ws angular126) 38 1 = true := by decide +kernel
theorem yc126_39 : block (columnOK true (flip 126) yv29 ws angular126) 39 1 = true := by decide +kernel
theorem yc126_40 : block (columnOK true (flip 126) yv29 ws angular126) 40 1 = true := by decide +kernel
theorem yc126_41 : block (columnOK true (flip 126) yv29 ws angular126) 41 1 = true := by decide +kernel
theorem yc126_42 : block (columnOK true (flip 126) yv29 ws angular126) 42 1 = true := by decide +kernel
theorem yc126_43 : block (columnOK true (flip 126) yv29 ws angular126) 43 1 = true := by decide +kernel
theorem yc126_44 : block (columnOK true (flip 126) yv29 ws angular126) 44 1 = true := by decide +kernel
theorem yc126_45 : block (columnOK true (flip 126) yv29 ws angular126) 45 1 = true := by decide +kernel
theorem yc126_46 : block (columnOK true (flip 126) yv29 ws angular126) 46 1 = true := by decide +kernel
theorem yc126_47 : block (columnOK true (flip 126) yv29 ws angular126) 47 1 = true := by decide +kernel
theorem yc126_48 : block (columnOK true (flip 126) yv29 ws angular126) 48 1 = true := by decide +kernel
theorem yc126_49 : block (columnOK true (flip 126) yv29 ws angular126) 49 1 = true := by decide +kernel
theorem yc126_50 : block (columnOK true (flip 126) yv29 ws angular126) 50 1 = true := by decide +kernel
theorem yc126_51 : block (columnOK true (flip 126) yv29 ws angular126) 51 1 = true := by decide +kernel
theorem yc126_52 : block (columnOK true (flip 126) yv29 ws angular126) 52 1 = true := by decide +kernel
theorem yc126_53 : block (columnOK true (flip 126) yv29 ws angular126) 53 1 = true := by decide +kernel
theorem yc126_54 : block (columnOK true (flip 126) yv29 ws angular126) 54 1 = true := by decide +kernel
theorem yc126_55 : block (columnOK true (flip 126) yv29 ws angular126) 55 1 = true := by decide +kernel
theorem yc126_56 : block (columnOK true (flip 126) yv29 ws angular126) 56 1 = true := by decide +kernel
theorem yc126_57 : block (columnOK true (flip 126) yv29 ws angular126) 57 1 = true := by decide +kernel
theorem yc126_58 : block (columnOK true (flip 126) yv29 ws angular126) 58 1 = true := by decide +kernel
theorem yc126_59 : block (columnOK true (flip 126) yv29 ws angular126) 59 1 = true := by decide +kernel
theorem yc126_60 : block (columnOK true (flip 126) yv29 ws angular126) 60 1 = true := by decide +kernel
theorem yc126 : every (columnOK true (flip 126) yv29 ws angular126) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc126_0 yc126_1 rfl rfl) yc126_2 rfl rfl) yc126_3 rfl rfl) yc126_4 rfl rfl) yc126_5 rfl rfl) yc126_6 rfl rfl) yc126_7 rfl rfl) yc126_8 rfl rfl) yc126_9 rfl rfl) yc126_10 rfl rfl) yc126_11 rfl rfl) yc126_12 rfl rfl) yc126_13 rfl rfl) yc126_14 rfl rfl) yc126_15 rfl rfl) yc126_16 rfl rfl) yc126_17 rfl rfl) yc126_18 rfl rfl) yc126_19 rfl rfl) yc126_20 rfl rfl) yc126_21 rfl rfl) yc126_22 rfl rfl) yc126_23 rfl rfl) yc126_24 rfl rfl) yc126_25 rfl rfl) yc126_26 rfl rfl) yc126_27 rfl rfl) yc126_28 rfl rfl) yc126_29 rfl rfl) yc126_30 rfl rfl) yc126_31 rfl rfl) yc126_32 rfl rfl) yc126_33 rfl rfl) yc126_34 rfl rfl) yc126_35 rfl rfl) yc126_36 rfl rfl) yc126_37 rfl rfl) yc126_38 rfl rfl) yc126_39 rfl rfl) yc126_40 rfl rfl) yc126_41 rfl rfl) yc126_42 rfl rfl) yc126_43 rfl rfl) yc126_44 rfl rfl) yc126_45 rfl rfl) yc126_46 rfl rfl) yc126_47 rfl rfl) yc126_48 rfl rfl) yc126_49 rfl rfl) yc126_50 rfl rfl) yc126_51 rfl rfl) yc126_52 rfl rfl) yc126_53 rfl rfl) yc126_54 rfl rfl) yc126_55 rfl rfl) yc126_56 rfl rfl) yc126_57 rfl rfl) yc126_58 rfl rfl) yc126_59 rfl rfl) yc126_60 rfl rfl)
theorem yl126 : link 1026 true (flip 126) (read b29) yv29 ws angular126 = true :=
  linkFull yt29 yc126 (by decide +kernel)
theorem mid126 : intermediateOK angular126 = true := by decide +kernel
