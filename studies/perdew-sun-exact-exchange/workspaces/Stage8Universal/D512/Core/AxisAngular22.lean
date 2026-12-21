import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a22 : Data := yReal 22
def b22 : Data := yImag 22
theorem yr22_0 : block (angChecks 22 a22 b22) 0 34 = true := angBlock_to_block 22 a22 b22 0 34 (by decide +kernel)
theorem yr22_1 : block (angChecks 22 a22 b22) 34 34 = true := angBlock_to_block 22 a22 b22 34 34 (by decide +kernel)
theorem yr22_2 : block (angChecks 22 a22 b22) 68 34 = true := angBlock_to_block 22 a22 b22 68 34 (by decide +kernel)
theorem yr22_3 : block (angChecks 22 a22 b22) 102 34 = true := angBlock_to_block 22 a22 b22 102 34 (by decide +kernel)
theorem yr22_4 : block (angChecks 22 a22 b22) 136 34 = true := angBlock_to_block 22 a22 b22 136 34 (by decide +kernel)
theorem yr22_5 : block (angChecks 22 a22 b22) 170 34 = true := angBlock_to_block 22 a22 b22 170 34 (by decide +kernel)
theorem yr22_6 : block (angChecks 22 a22 b22) 204 34 = true := angBlock_to_block 22 a22 b22 204 34 (by decide +kernel)
theorem yr22_7 : block (angChecks 22 a22 b22) 238 34 = true := angBlock_to_block 22 a22 b22 238 34 (by decide +kernel)
theorem yr22_8 : block (angChecks 22 a22 b22) 272 34 = true := angBlock_to_block 22 a22 b22 272 34 (by decide +kernel)
theorem yr22_9 : block (angChecks 22 a22 b22) 306 34 = true := angBlock_to_block 22 a22 b22 306 34 (by decide +kernel)
theorem yr22_10 : block (angChecks 22 a22 b22) 340 34 = true := angBlock_to_block 22 a22 b22 340 34 (by decide +kernel)
theorem yr22_11 : block (angChecks 22 a22 b22) 374 34 = true := angBlock_to_block 22 a22 b22 374 34 (by decide +kernel)
theorem yr22_12 : block (angChecks 22 a22 b22) 408 34 = true := angBlock_to_block 22 a22 b22 408 34 (by decide +kernel)
theorem yr22_13 : block (angChecks 22 a22 b22) 442 34 = true := angBlock_to_block 22 a22 b22 442 34 (by decide +kernel)
theorem yr22_14 : block (angChecks 22 a22 b22) 476 34 = true := angBlock_to_block 22 a22 b22 476 34 (by decide +kernel)
theorem yr22_15 : block (angChecks 22 a22 b22) 510 34 = true := angBlock_to_block 22 a22 b22 510 34 (by decide +kernel)
theorem yr22_16 : block (angChecks 22 a22 b22) 544 34 = true := angBlock_to_block 22 a22 b22 544 34 (by decide +kernel)
theorem yr22_17 : block (angChecks 22 a22 b22) 578 34 = true := angBlock_to_block 22 a22 b22 578 34 (by decide +kernel)
theorem yr22_18 : block (angChecks 22 a22 b22) 612 34 = true := angBlock_to_block 22 a22 b22 612 34 (by decide +kernel)
theorem yr22_19 : block (angChecks 22 a22 b22) 646 34 = true := angBlock_to_block 22 a22 b22 646 34 (by decide +kernel)
theorem yr22_20 : block (angChecks 22 a22 b22) 680 34 = true := angBlock_to_block 22 a22 b22 680 34 (by decide +kernel)
theorem yr22_21 : block (angChecks 22 a22 b22) 714 34 = true := angBlock_to_block 22 a22 b22 714 34 (by decide +kernel)
theorem yr22_22 : block (angChecks 22 a22 b22) 748 34 = true := angBlock_to_block 22 a22 b22 748 34 (by decide +kernel)
theorem yr22_23 : block (angChecks 22 a22 b22) 782 34 = true := angBlock_to_block 22 a22 b22 782 34 (by decide +kernel)
theorem yr22_24 : block (angChecks 22 a22 b22) 816 34 = true := angBlock_to_block 22 a22 b22 816 34 (by decide +kernel)
theorem yr22_25 : block (angChecks 22 a22 b22) 850 34 = true := angBlock_to_block 22 a22 b22 850 34 (by decide +kernel)
theorem yr22_26 : block (angChecks 22 a22 b22) 884 34 = true := angBlock_to_block 22 a22 b22 884 34 (by decide +kernel)
theorem yr22_27 : block (angChecks 22 a22 b22) 918 34 = true := angBlock_to_block 22 a22 b22 918 34 (by decide +kernel)
theorem yr22_28 : block (angChecks 22 a22 b22) 952 34 = true := angBlock_to_block 22 a22 b22 952 34 (by decide +kernel)
theorem yr22_29 : block (angChecks 22 a22 b22) 986 34 = true := angBlock_to_block 22 a22 b22 986 34 (by decide +kernel)
theorem yr22_30 : block (angChecks 22 a22 b22) 1020 6 = true := angBlock_to_block 22 a22 b22 1020 6 (by decide +kernel)
theorem yr22 : angularOK (ycell 22) (read a22) (read b22) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr22_0 yr22_1 rfl rfl) yr22_2 rfl rfl) yr22_3 rfl rfl) yr22_4 rfl rfl) yr22_5 rfl rfl) yr22_6 rfl rfl) yr22_7 rfl rfl) yr22_8 rfl rfl) yr22_9 rfl rfl) yr22_10 rfl rfl) yr22_11 rfl rfl) yr22_12 rfl rfl) yr22_13 rfl rfl) yr22_14 rfl rfl) yr22_15 rfl rfl) yr22_16 rfl rfl) yr22_17 rfl rfl) yr22_18 rfl rfl) yr22_19 rfl rfl) yr22_20 rfl rfl) yr22_21 rfl rfl) yr22_22 rfl rfl) yr22_23 rfl rfl) yr22_24 rfl rfl) yr22_25 rfl rfl) yr22_26 rfl rfl) yr22_27 rfl rfl) yr22_28 rfl rfl) yr22_29 rfl rfl) yr22_30 rfl rfl) (by decide +kernel)

def yv22 : PackedRows := yPacked 22
theorem yt22_0 : block (taylorOK (read b22) yv22) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 0 65 (by decide +kernel)
theorem yt22_1 : block (taylorOK (read b22) yv22) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 65 65 (by decide +kernel)
theorem yt22_2 : block (taylorOK (read b22) yv22) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 130 65 (by decide +kernel)
theorem yt22_3 : block (taylorOK (read b22) yv22) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 195 65 (by decide +kernel)
theorem yt22_4 : block (taylorOK (read b22) yv22) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 260 65 (by decide +kernel)
theorem yt22_5 : block (taylorOK (read b22) yv22) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 325 65 (by decide +kernel)
theorem yt22_6 : block (taylorOK (read b22) yv22) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 390 65 (by decide +kernel)
theorem yt22_7 : block (taylorOK (read b22) yv22) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 455 65 (by decide +kernel)
theorem yt22_8 : block (taylorOK (read b22) yv22) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 520 65 (by decide +kernel)
theorem yt22_9 : block (taylorOK (read b22) yv22) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 585 65 (by decide +kernel)
theorem yt22_10 : block (taylorOK (read b22) yv22) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 650 65 (by decide +kernel)
theorem yt22_11 : block (taylorOK (read b22) yv22) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 715 65 (by decide +kernel)
theorem yt22_12 : block (taylorOK (read b22) yv22) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 780 65 (by decide +kernel)
theorem yt22_13 : block (taylorOK (read b22) yv22) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 845 65 (by decide +kernel)
theorem yt22_14 : block (taylorOK (read b22) yv22) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 910 65 (by decide +kernel)
theorem yt22_15 : block (taylorOK (read b22) yv22) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b22 yv22 975 51 (by decide +kernel)
theorem yt22 : every (taylorOK (read b22) yv22) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt22_0 yt22_1 rfl rfl) yt22_2 rfl rfl) yt22_3 rfl rfl) yt22_4 rfl rfl) yt22_5 rfl rfl) yt22_6 rfl rfl) yt22_7 rfl rfl) yt22_8 rfl rfl) yt22_9 rfl rfl) yt22_10 rfl rfl) yt22_11 rfl rfl) yt22_12 rfl rfl) yt22_13 rfl rfl) yt22_14 rfl rfl) yt22_15 rfl rfl)
theorem yc22_0 : block (columnOK true (flip 22) yv22 ws angular22) 0 1 = true := by decide +kernel
theorem yc22_1 : block (columnOK true (flip 22) yv22 ws angular22) 1 1 = true := by decide +kernel
theorem yc22_2 : block (columnOK true (flip 22) yv22 ws angular22) 2 1 = true := by decide +kernel
theorem yc22_3 : block (columnOK true (flip 22) yv22 ws angular22) 3 1 = true := by decide +kernel
theorem yc22_4 : block (columnOK true (flip 22) yv22 ws angular22) 4 1 = true := by decide +kernel
theorem yc22_5 : block (columnOK true (flip 22) yv22 ws angular22) 5 1 = true := by decide +kernel
theorem yc22_6 : block (columnOK true (flip 22) yv22 ws angular22) 6 1 = true := by decide +kernel
theorem yc22_7 : block (columnOK true (flip 22) yv22 ws angular22) 7 1 = true := by decide +kernel
theorem yc22_8 : block (columnOK true (flip 22) yv22 ws angular22) 8 1 = true := by decide +kernel
theorem yc22_9 : block (columnOK true (flip 22) yv22 ws angular22) 9 1 = true := by decide +kernel
theorem yc22_10 : block (columnOK true (flip 22) yv22 ws angular22) 10 1 = true := by decide +kernel
theorem yc22_11 : block (columnOK true (flip 22) yv22 ws angular22) 11 1 = true := by decide +kernel
theorem yc22_12 : block (columnOK true (flip 22) yv22 ws angular22) 12 1 = true := by decide +kernel
theorem yc22_13 : block (columnOK true (flip 22) yv22 ws angular22) 13 1 = true := by decide +kernel
theorem yc22_14 : block (columnOK true (flip 22) yv22 ws angular22) 14 1 = true := by decide +kernel
theorem yc22_15 : block (columnOK true (flip 22) yv22 ws angular22) 15 1 = true := by decide +kernel
theorem yc22_16 : block (columnOK true (flip 22) yv22 ws angular22) 16 1 = true := by decide +kernel
theorem yc22_17 : block (columnOK true (flip 22) yv22 ws angular22) 17 1 = true := by decide +kernel
theorem yc22_18 : block (columnOK true (flip 22) yv22 ws angular22) 18 1 = true := by decide +kernel
theorem yc22_19 : block (columnOK true (flip 22) yv22 ws angular22) 19 1 = true := by decide +kernel
theorem yc22_20 : block (columnOK true (flip 22) yv22 ws angular22) 20 1 = true := by decide +kernel
theorem yc22_21 : block (columnOK true (flip 22) yv22 ws angular22) 21 1 = true := by decide +kernel
theorem yc22_22 : block (columnOK true (flip 22) yv22 ws angular22) 22 1 = true := by decide +kernel
theorem yc22_23 : block (columnOK true (flip 22) yv22 ws angular22) 23 1 = true := by decide +kernel
theorem yc22_24 : block (columnOK true (flip 22) yv22 ws angular22) 24 1 = true := by decide +kernel
theorem yc22_25 : block (columnOK true (flip 22) yv22 ws angular22) 25 1 = true := by decide +kernel
theorem yc22_26 : block (columnOK true (flip 22) yv22 ws angular22) 26 1 = true := by decide +kernel
theorem yc22_27 : block (columnOK true (flip 22) yv22 ws angular22) 27 1 = true := by decide +kernel
theorem yc22_28 : block (columnOK true (flip 22) yv22 ws angular22) 28 1 = true := by decide +kernel
theorem yc22_29 : block (columnOK true (flip 22) yv22 ws angular22) 29 1 = true := by decide +kernel
theorem yc22_30 : block (columnOK true (flip 22) yv22 ws angular22) 30 1 = true := by decide +kernel
theorem yc22_31 : block (columnOK true (flip 22) yv22 ws angular22) 31 1 = true := by decide +kernel
theorem yc22_32 : block (columnOK true (flip 22) yv22 ws angular22) 32 1 = true := by decide +kernel
theorem yc22_33 : block (columnOK true (flip 22) yv22 ws angular22) 33 1 = true := by decide +kernel
theorem yc22_34 : block (columnOK true (flip 22) yv22 ws angular22) 34 1 = true := by decide +kernel
theorem yc22_35 : block (columnOK true (flip 22) yv22 ws angular22) 35 1 = true := by decide +kernel
theorem yc22_36 : block (columnOK true (flip 22) yv22 ws angular22) 36 1 = true := by decide +kernel
theorem yc22_37 : block (columnOK true (flip 22) yv22 ws angular22) 37 1 = true := by decide +kernel
theorem yc22_38 : block (columnOK true (flip 22) yv22 ws angular22) 38 1 = true := by decide +kernel
theorem yc22_39 : block (columnOK true (flip 22) yv22 ws angular22) 39 1 = true := by decide +kernel
theorem yc22_40 : block (columnOK true (flip 22) yv22 ws angular22) 40 1 = true := by decide +kernel
theorem yc22_41 : block (columnOK true (flip 22) yv22 ws angular22) 41 1 = true := by decide +kernel
theorem yc22_42 : block (columnOK true (flip 22) yv22 ws angular22) 42 1 = true := by decide +kernel
theorem yc22_43 : block (columnOK true (flip 22) yv22 ws angular22) 43 1 = true := by decide +kernel
theorem yc22_44 : block (columnOK true (flip 22) yv22 ws angular22) 44 1 = true := by decide +kernel
theorem yc22_45 : block (columnOK true (flip 22) yv22 ws angular22) 45 1 = true := by decide +kernel
theorem yc22_46 : block (columnOK true (flip 22) yv22 ws angular22) 46 1 = true := by decide +kernel
theorem yc22_47 : block (columnOK true (flip 22) yv22 ws angular22) 47 1 = true := by decide +kernel
theorem yc22_48 : block (columnOK true (flip 22) yv22 ws angular22) 48 1 = true := by decide +kernel
theorem yc22_49 : block (columnOK true (flip 22) yv22 ws angular22) 49 1 = true := by decide +kernel
theorem yc22_50 : block (columnOK true (flip 22) yv22 ws angular22) 50 1 = true := by decide +kernel
theorem yc22_51 : block (columnOK true (flip 22) yv22 ws angular22) 51 1 = true := by decide +kernel
theorem yc22_52 : block (columnOK true (flip 22) yv22 ws angular22) 52 1 = true := by decide +kernel
theorem yc22_53 : block (columnOK true (flip 22) yv22 ws angular22) 53 1 = true := by decide +kernel
theorem yc22_54 : block (columnOK true (flip 22) yv22 ws angular22) 54 1 = true := by decide +kernel
theorem yc22_55 : block (columnOK true (flip 22) yv22 ws angular22) 55 1 = true := by decide +kernel
theorem yc22_56 : block (columnOK true (flip 22) yv22 ws angular22) 56 1 = true := by decide +kernel
theorem yc22_57 : block (columnOK true (flip 22) yv22 ws angular22) 57 1 = true := by decide +kernel
theorem yc22_58 : block (columnOK true (flip 22) yv22 ws angular22) 58 1 = true := by decide +kernel
theorem yc22_59 : block (columnOK true (flip 22) yv22 ws angular22) 59 1 = true := by decide +kernel
theorem yc22_60 : block (columnOK true (flip 22) yv22 ws angular22) 60 1 = true := by decide +kernel
theorem yc22 : every (columnOK true (flip 22) yv22 ws angular22) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc22_0 yc22_1 rfl rfl) yc22_2 rfl rfl) yc22_3 rfl rfl) yc22_4 rfl rfl) yc22_5 rfl rfl) yc22_6 rfl rfl) yc22_7 rfl rfl) yc22_8 rfl rfl) yc22_9 rfl rfl) yc22_10 rfl rfl) yc22_11 rfl rfl) yc22_12 rfl rfl) yc22_13 rfl rfl) yc22_14 rfl rfl) yc22_15 rfl rfl) yc22_16 rfl rfl) yc22_17 rfl rfl) yc22_18 rfl rfl) yc22_19 rfl rfl) yc22_20 rfl rfl) yc22_21 rfl rfl) yc22_22 rfl rfl) yc22_23 rfl rfl) yc22_24 rfl rfl) yc22_25 rfl rfl) yc22_26 rfl rfl) yc22_27 rfl rfl) yc22_28 rfl rfl) yc22_29 rfl rfl) yc22_30 rfl rfl) yc22_31 rfl rfl) yc22_32 rfl rfl) yc22_33 rfl rfl) yc22_34 rfl rfl) yc22_35 rfl rfl) yc22_36 rfl rfl) yc22_37 rfl rfl) yc22_38 rfl rfl) yc22_39 rfl rfl) yc22_40 rfl rfl) yc22_41 rfl rfl) yc22_42 rfl rfl) yc22_43 rfl rfl) yc22_44 rfl rfl) yc22_45 rfl rfl) yc22_46 rfl rfl) yc22_47 rfl rfl) yc22_48 rfl rfl) yc22_49 rfl rfl) yc22_50 rfl rfl) yc22_51 rfl rfl) yc22_52 rfl rfl) yc22_53 rfl rfl) yc22_54 rfl rfl) yc22_55 rfl rfl) yc22_56 rfl rfl) yc22_57 rfl rfl) yc22_58 rfl rfl) yc22_59 rfl rfl) yc22_60 rfl rfl)
theorem yl22 : link 1026 true (flip 22) (read b22) yv22 ws angular22 = true :=
  linkFull yt22 yc22 (by decide +kernel)
theorem mid22 : intermediateOK angular22 = true := by decide +kernel
theorem yc119_0 : block (columnOK true (flip 119) yv22 ws angular119) 0 1 = true := by decide +kernel
theorem yc119_1 : block (columnOK true (flip 119) yv22 ws angular119) 1 1 = true := by decide +kernel
theorem yc119_2 : block (columnOK true (flip 119) yv22 ws angular119) 2 1 = true := by decide +kernel
theorem yc119_3 : block (columnOK true (flip 119) yv22 ws angular119) 3 1 = true := by decide +kernel
theorem yc119_4 : block (columnOK true (flip 119) yv22 ws angular119) 4 1 = true := by decide +kernel
theorem yc119_5 : block (columnOK true (flip 119) yv22 ws angular119) 5 1 = true := by decide +kernel
theorem yc119_6 : block (columnOK true (flip 119) yv22 ws angular119) 6 1 = true := by decide +kernel
theorem yc119_7 : block (columnOK true (flip 119) yv22 ws angular119) 7 1 = true := by decide +kernel
theorem yc119_8 : block (columnOK true (flip 119) yv22 ws angular119) 8 1 = true := by decide +kernel
theorem yc119_9 : block (columnOK true (flip 119) yv22 ws angular119) 9 1 = true := by decide +kernel
theorem yc119_10 : block (columnOK true (flip 119) yv22 ws angular119) 10 1 = true := by decide +kernel
theorem yc119_11 : block (columnOK true (flip 119) yv22 ws angular119) 11 1 = true := by decide +kernel
theorem yc119_12 : block (columnOK true (flip 119) yv22 ws angular119) 12 1 = true := by decide +kernel
theorem yc119_13 : block (columnOK true (flip 119) yv22 ws angular119) 13 1 = true := by decide +kernel
theorem yc119_14 : block (columnOK true (flip 119) yv22 ws angular119) 14 1 = true := by decide +kernel
theorem yc119_15 : block (columnOK true (flip 119) yv22 ws angular119) 15 1 = true := by decide +kernel
theorem yc119_16 : block (columnOK true (flip 119) yv22 ws angular119) 16 1 = true := by decide +kernel
theorem yc119_17 : block (columnOK true (flip 119) yv22 ws angular119) 17 1 = true := by decide +kernel
theorem yc119_18 : block (columnOK true (flip 119) yv22 ws angular119) 18 1 = true := by decide +kernel
theorem yc119_19 : block (columnOK true (flip 119) yv22 ws angular119) 19 1 = true := by decide +kernel
theorem yc119_20 : block (columnOK true (flip 119) yv22 ws angular119) 20 1 = true := by decide +kernel
theorem yc119_21 : block (columnOK true (flip 119) yv22 ws angular119) 21 1 = true := by decide +kernel
theorem yc119_22 : block (columnOK true (flip 119) yv22 ws angular119) 22 1 = true := by decide +kernel
theorem yc119_23 : block (columnOK true (flip 119) yv22 ws angular119) 23 1 = true := by decide +kernel
theorem yc119_24 : block (columnOK true (flip 119) yv22 ws angular119) 24 1 = true := by decide +kernel
theorem yc119_25 : block (columnOK true (flip 119) yv22 ws angular119) 25 1 = true := by decide +kernel
theorem yc119_26 : block (columnOK true (flip 119) yv22 ws angular119) 26 1 = true := by decide +kernel
theorem yc119_27 : block (columnOK true (flip 119) yv22 ws angular119) 27 1 = true := by decide +kernel
theorem yc119_28 : block (columnOK true (flip 119) yv22 ws angular119) 28 1 = true := by decide +kernel
theorem yc119_29 : block (columnOK true (flip 119) yv22 ws angular119) 29 1 = true := by decide +kernel
theorem yc119_30 : block (columnOK true (flip 119) yv22 ws angular119) 30 1 = true := by decide +kernel
theorem yc119_31 : block (columnOK true (flip 119) yv22 ws angular119) 31 1 = true := by decide +kernel
theorem yc119_32 : block (columnOK true (flip 119) yv22 ws angular119) 32 1 = true := by decide +kernel
theorem yc119_33 : block (columnOK true (flip 119) yv22 ws angular119) 33 1 = true := by decide +kernel
theorem yc119_34 : block (columnOK true (flip 119) yv22 ws angular119) 34 1 = true := by decide +kernel
theorem yc119_35 : block (columnOK true (flip 119) yv22 ws angular119) 35 1 = true := by decide +kernel
theorem yc119_36 : block (columnOK true (flip 119) yv22 ws angular119) 36 1 = true := by decide +kernel
theorem yc119_37 : block (columnOK true (flip 119) yv22 ws angular119) 37 1 = true := by decide +kernel
theorem yc119_38 : block (columnOK true (flip 119) yv22 ws angular119) 38 1 = true := by decide +kernel
theorem yc119_39 : block (columnOK true (flip 119) yv22 ws angular119) 39 1 = true := by decide +kernel
theorem yc119_40 : block (columnOK true (flip 119) yv22 ws angular119) 40 1 = true := by decide +kernel
theorem yc119_41 : block (columnOK true (flip 119) yv22 ws angular119) 41 1 = true := by decide +kernel
theorem yc119_42 : block (columnOK true (flip 119) yv22 ws angular119) 42 1 = true := by decide +kernel
theorem yc119_43 : block (columnOK true (flip 119) yv22 ws angular119) 43 1 = true := by decide +kernel
theorem yc119_44 : block (columnOK true (flip 119) yv22 ws angular119) 44 1 = true := by decide +kernel
theorem yc119_45 : block (columnOK true (flip 119) yv22 ws angular119) 45 1 = true := by decide +kernel
theorem yc119_46 : block (columnOK true (flip 119) yv22 ws angular119) 46 1 = true := by decide +kernel
theorem yc119_47 : block (columnOK true (flip 119) yv22 ws angular119) 47 1 = true := by decide +kernel
theorem yc119_48 : block (columnOK true (flip 119) yv22 ws angular119) 48 1 = true := by decide +kernel
theorem yc119_49 : block (columnOK true (flip 119) yv22 ws angular119) 49 1 = true := by decide +kernel
theorem yc119_50 : block (columnOK true (flip 119) yv22 ws angular119) 50 1 = true := by decide +kernel
theorem yc119_51 : block (columnOK true (flip 119) yv22 ws angular119) 51 1 = true := by decide +kernel
theorem yc119_52 : block (columnOK true (flip 119) yv22 ws angular119) 52 1 = true := by decide +kernel
theorem yc119_53 : block (columnOK true (flip 119) yv22 ws angular119) 53 1 = true := by decide +kernel
theorem yc119_54 : block (columnOK true (flip 119) yv22 ws angular119) 54 1 = true := by decide +kernel
theorem yc119_55 : block (columnOK true (flip 119) yv22 ws angular119) 55 1 = true := by decide +kernel
theorem yc119_56 : block (columnOK true (flip 119) yv22 ws angular119) 56 1 = true := by decide +kernel
theorem yc119_57 : block (columnOK true (flip 119) yv22 ws angular119) 57 1 = true := by decide +kernel
theorem yc119_58 : block (columnOK true (flip 119) yv22 ws angular119) 58 1 = true := by decide +kernel
theorem yc119_59 : block (columnOK true (flip 119) yv22 ws angular119) 59 1 = true := by decide +kernel
theorem yc119_60 : block (columnOK true (flip 119) yv22 ws angular119) 60 1 = true := by decide +kernel
theorem yc119 : every (columnOK true (flip 119) yv22 ws angular119) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc119_0 yc119_1 rfl rfl) yc119_2 rfl rfl) yc119_3 rfl rfl) yc119_4 rfl rfl) yc119_5 rfl rfl) yc119_6 rfl rfl) yc119_7 rfl rfl) yc119_8 rfl rfl) yc119_9 rfl rfl) yc119_10 rfl rfl) yc119_11 rfl rfl) yc119_12 rfl rfl) yc119_13 rfl rfl) yc119_14 rfl rfl) yc119_15 rfl rfl) yc119_16 rfl rfl) yc119_17 rfl rfl) yc119_18 rfl rfl) yc119_19 rfl rfl) yc119_20 rfl rfl) yc119_21 rfl rfl) yc119_22 rfl rfl) yc119_23 rfl rfl) yc119_24 rfl rfl) yc119_25 rfl rfl) yc119_26 rfl rfl) yc119_27 rfl rfl) yc119_28 rfl rfl) yc119_29 rfl rfl) yc119_30 rfl rfl) yc119_31 rfl rfl) yc119_32 rfl rfl) yc119_33 rfl rfl) yc119_34 rfl rfl) yc119_35 rfl rfl) yc119_36 rfl rfl) yc119_37 rfl rfl) yc119_38 rfl rfl) yc119_39 rfl rfl) yc119_40 rfl rfl) yc119_41 rfl rfl) yc119_42 rfl rfl) yc119_43 rfl rfl) yc119_44 rfl rfl) yc119_45 rfl rfl) yc119_46 rfl rfl) yc119_47 rfl rfl) yc119_48 rfl rfl) yc119_49 rfl rfl) yc119_50 rfl rfl) yc119_51 rfl rfl) yc119_52 rfl rfl) yc119_53 rfl rfl) yc119_54 rfl rfl) yc119_55 rfl rfl) yc119_56 rfl rfl) yc119_57 rfl rfl) yc119_58 rfl rfl) yc119_59 rfl rfl) yc119_60 rfl rfl)
theorem yl119 : link 1026 true (flip 119) (read b22) yv22 ws angular119 = true :=
  linkFull yt22 yc119 (by decide +kernel)
theorem mid119 : intermediateOK angular119 = true := by decide +kernel
