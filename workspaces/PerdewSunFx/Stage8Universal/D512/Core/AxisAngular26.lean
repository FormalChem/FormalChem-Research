import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a26 : Data := yReal 26
def b26 : Data := yImag 26
theorem yr26_0 : block (angChecks 26 a26 b26) 0 34 = true := angBlock_to_block 26 a26 b26 0 34 (by decide +kernel)
theorem yr26_1 : block (angChecks 26 a26 b26) 34 34 = true := angBlock_to_block 26 a26 b26 34 34 (by decide +kernel)
theorem yr26_2 : block (angChecks 26 a26 b26) 68 34 = true := angBlock_to_block 26 a26 b26 68 34 (by decide +kernel)
theorem yr26_3 : block (angChecks 26 a26 b26) 102 34 = true := angBlock_to_block 26 a26 b26 102 34 (by decide +kernel)
theorem yr26_4 : block (angChecks 26 a26 b26) 136 34 = true := angBlock_to_block 26 a26 b26 136 34 (by decide +kernel)
theorem yr26_5 : block (angChecks 26 a26 b26) 170 34 = true := angBlock_to_block 26 a26 b26 170 34 (by decide +kernel)
theorem yr26_6 : block (angChecks 26 a26 b26) 204 34 = true := angBlock_to_block 26 a26 b26 204 34 (by decide +kernel)
theorem yr26_7 : block (angChecks 26 a26 b26) 238 34 = true := angBlock_to_block 26 a26 b26 238 34 (by decide +kernel)
theorem yr26_8 : block (angChecks 26 a26 b26) 272 34 = true := angBlock_to_block 26 a26 b26 272 34 (by decide +kernel)
theorem yr26_9 : block (angChecks 26 a26 b26) 306 34 = true := angBlock_to_block 26 a26 b26 306 34 (by decide +kernel)
theorem yr26_10 : block (angChecks 26 a26 b26) 340 34 = true := angBlock_to_block 26 a26 b26 340 34 (by decide +kernel)
theorem yr26_11 : block (angChecks 26 a26 b26) 374 34 = true := angBlock_to_block 26 a26 b26 374 34 (by decide +kernel)
theorem yr26_12 : block (angChecks 26 a26 b26) 408 34 = true := angBlock_to_block 26 a26 b26 408 34 (by decide +kernel)
theorem yr26_13 : block (angChecks 26 a26 b26) 442 34 = true := angBlock_to_block 26 a26 b26 442 34 (by decide +kernel)
theorem yr26_14 : block (angChecks 26 a26 b26) 476 34 = true := angBlock_to_block 26 a26 b26 476 34 (by decide +kernel)
theorem yr26_15 : block (angChecks 26 a26 b26) 510 34 = true := angBlock_to_block 26 a26 b26 510 34 (by decide +kernel)
theorem yr26_16 : block (angChecks 26 a26 b26) 544 34 = true := angBlock_to_block 26 a26 b26 544 34 (by decide +kernel)
theorem yr26_17 : block (angChecks 26 a26 b26) 578 34 = true := angBlock_to_block 26 a26 b26 578 34 (by decide +kernel)
theorem yr26_18 : block (angChecks 26 a26 b26) 612 34 = true := angBlock_to_block 26 a26 b26 612 34 (by decide +kernel)
theorem yr26_19 : block (angChecks 26 a26 b26) 646 34 = true := angBlock_to_block 26 a26 b26 646 34 (by decide +kernel)
theorem yr26_20 : block (angChecks 26 a26 b26) 680 34 = true := angBlock_to_block 26 a26 b26 680 34 (by decide +kernel)
theorem yr26_21 : block (angChecks 26 a26 b26) 714 34 = true := angBlock_to_block 26 a26 b26 714 34 (by decide +kernel)
theorem yr26_22 : block (angChecks 26 a26 b26) 748 34 = true := angBlock_to_block 26 a26 b26 748 34 (by decide +kernel)
theorem yr26_23 : block (angChecks 26 a26 b26) 782 34 = true := angBlock_to_block 26 a26 b26 782 34 (by decide +kernel)
theorem yr26_24 : block (angChecks 26 a26 b26) 816 34 = true := angBlock_to_block 26 a26 b26 816 34 (by decide +kernel)
theorem yr26_25 : block (angChecks 26 a26 b26) 850 34 = true := angBlock_to_block 26 a26 b26 850 34 (by decide +kernel)
theorem yr26_26 : block (angChecks 26 a26 b26) 884 34 = true := angBlock_to_block 26 a26 b26 884 34 (by decide +kernel)
theorem yr26_27 : block (angChecks 26 a26 b26) 918 34 = true := angBlock_to_block 26 a26 b26 918 34 (by decide +kernel)
theorem yr26_28 : block (angChecks 26 a26 b26) 952 34 = true := angBlock_to_block 26 a26 b26 952 34 (by decide +kernel)
theorem yr26_29 : block (angChecks 26 a26 b26) 986 34 = true := angBlock_to_block 26 a26 b26 986 34 (by decide +kernel)
theorem yr26_30 : block (angChecks 26 a26 b26) 1020 6 = true := angBlock_to_block 26 a26 b26 1020 6 (by decide +kernel)
theorem yr26 : angularOK (ycell 26) (read a26) (read b26) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr26_0 yr26_1 rfl rfl) yr26_2 rfl rfl) yr26_3 rfl rfl) yr26_4 rfl rfl) yr26_5 rfl rfl) yr26_6 rfl rfl) yr26_7 rfl rfl) yr26_8 rfl rfl) yr26_9 rfl rfl) yr26_10 rfl rfl) yr26_11 rfl rfl) yr26_12 rfl rfl) yr26_13 rfl rfl) yr26_14 rfl rfl) yr26_15 rfl rfl) yr26_16 rfl rfl) yr26_17 rfl rfl) yr26_18 rfl rfl) yr26_19 rfl rfl) yr26_20 rfl rfl) yr26_21 rfl rfl) yr26_22 rfl rfl) yr26_23 rfl rfl) yr26_24 rfl rfl) yr26_25 rfl rfl) yr26_26 rfl rfl) yr26_27 rfl rfl) yr26_28 rfl rfl) yr26_29 rfl rfl) yr26_30 rfl rfl) (by decide +kernel)

def yv26 : PackedRows := yPacked 26
theorem yt26_0 : block (taylorOK (read b26) yv26) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 0 65 (by decide +kernel)
theorem yt26_1 : block (taylorOK (read b26) yv26) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 65 65 (by decide +kernel)
theorem yt26_2 : block (taylorOK (read b26) yv26) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 130 65 (by decide +kernel)
theorem yt26_3 : block (taylorOK (read b26) yv26) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 195 65 (by decide +kernel)
theorem yt26_4 : block (taylorOK (read b26) yv26) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 260 65 (by decide +kernel)
theorem yt26_5 : block (taylorOK (read b26) yv26) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 325 65 (by decide +kernel)
theorem yt26_6 : block (taylorOK (read b26) yv26) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 390 65 (by decide +kernel)
theorem yt26_7 : block (taylorOK (read b26) yv26) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 455 65 (by decide +kernel)
theorem yt26_8 : block (taylorOK (read b26) yv26) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 520 65 (by decide +kernel)
theorem yt26_9 : block (taylorOK (read b26) yv26) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 585 65 (by decide +kernel)
theorem yt26_10 : block (taylorOK (read b26) yv26) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 650 65 (by decide +kernel)
theorem yt26_11 : block (taylorOK (read b26) yv26) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 715 65 (by decide +kernel)
theorem yt26_12 : block (taylorOK (read b26) yv26) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 780 65 (by decide +kernel)
theorem yt26_13 : block (taylorOK (read b26) yv26) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 845 65 (by decide +kernel)
theorem yt26_14 : block (taylorOK (read b26) yv26) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 910 65 (by decide +kernel)
theorem yt26_15 : block (taylorOK (read b26) yv26) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b26 yv26 975 51 (by decide +kernel)
theorem yt26 : every (taylorOK (read b26) yv26) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt26_0 yt26_1 rfl rfl) yt26_2 rfl rfl) yt26_3 rfl rfl) yt26_4 rfl rfl) yt26_5 rfl rfl) yt26_6 rfl rfl) yt26_7 rfl rfl) yt26_8 rfl rfl) yt26_9 rfl rfl) yt26_10 rfl rfl) yt26_11 rfl rfl) yt26_12 rfl rfl) yt26_13 rfl rfl) yt26_14 rfl rfl) yt26_15 rfl rfl)
theorem yc26_0 : block (columnOK true (flip 26) yv26 ws angular26) 0 1 = true := by decide +kernel
theorem yc26_1 : block (columnOK true (flip 26) yv26 ws angular26) 1 1 = true := by decide +kernel
theorem yc26_2 : block (columnOK true (flip 26) yv26 ws angular26) 2 1 = true := by decide +kernel
theorem yc26_3 : block (columnOK true (flip 26) yv26 ws angular26) 3 1 = true := by decide +kernel
theorem yc26_4 : block (columnOK true (flip 26) yv26 ws angular26) 4 1 = true := by decide +kernel
theorem yc26_5 : block (columnOK true (flip 26) yv26 ws angular26) 5 1 = true := by decide +kernel
theorem yc26_6 : block (columnOK true (flip 26) yv26 ws angular26) 6 1 = true := by decide +kernel
theorem yc26_7 : block (columnOK true (flip 26) yv26 ws angular26) 7 1 = true := by decide +kernel
theorem yc26_8 : block (columnOK true (flip 26) yv26 ws angular26) 8 1 = true := by decide +kernel
theorem yc26_9 : block (columnOK true (flip 26) yv26 ws angular26) 9 1 = true := by decide +kernel
theorem yc26_10 : block (columnOK true (flip 26) yv26 ws angular26) 10 1 = true := by decide +kernel
theorem yc26_11 : block (columnOK true (flip 26) yv26 ws angular26) 11 1 = true := by decide +kernel
theorem yc26_12 : block (columnOK true (flip 26) yv26 ws angular26) 12 1 = true := by decide +kernel
theorem yc26_13 : block (columnOK true (flip 26) yv26 ws angular26) 13 1 = true := by decide +kernel
theorem yc26_14 : block (columnOK true (flip 26) yv26 ws angular26) 14 1 = true := by decide +kernel
theorem yc26_15 : block (columnOK true (flip 26) yv26 ws angular26) 15 1 = true := by decide +kernel
theorem yc26_16 : block (columnOK true (flip 26) yv26 ws angular26) 16 1 = true := by decide +kernel
theorem yc26_17 : block (columnOK true (flip 26) yv26 ws angular26) 17 1 = true := by decide +kernel
theorem yc26_18 : block (columnOK true (flip 26) yv26 ws angular26) 18 1 = true := by decide +kernel
theorem yc26_19 : block (columnOK true (flip 26) yv26 ws angular26) 19 1 = true := by decide +kernel
theorem yc26_20 : block (columnOK true (flip 26) yv26 ws angular26) 20 1 = true := by decide +kernel
theorem yc26_21 : block (columnOK true (flip 26) yv26 ws angular26) 21 1 = true := by decide +kernel
theorem yc26_22 : block (columnOK true (flip 26) yv26 ws angular26) 22 1 = true := by decide +kernel
theorem yc26_23 : block (columnOK true (flip 26) yv26 ws angular26) 23 1 = true := by decide +kernel
theorem yc26_24 : block (columnOK true (flip 26) yv26 ws angular26) 24 1 = true := by decide +kernel
theorem yc26_25 : block (columnOK true (flip 26) yv26 ws angular26) 25 1 = true := by decide +kernel
theorem yc26_26 : block (columnOK true (flip 26) yv26 ws angular26) 26 1 = true := by decide +kernel
theorem yc26_27 : block (columnOK true (flip 26) yv26 ws angular26) 27 1 = true := by decide +kernel
theorem yc26_28 : block (columnOK true (flip 26) yv26 ws angular26) 28 1 = true := by decide +kernel
theorem yc26_29 : block (columnOK true (flip 26) yv26 ws angular26) 29 1 = true := by decide +kernel
theorem yc26_30 : block (columnOK true (flip 26) yv26 ws angular26) 30 1 = true := by decide +kernel
theorem yc26_31 : block (columnOK true (flip 26) yv26 ws angular26) 31 1 = true := by decide +kernel
theorem yc26_32 : block (columnOK true (flip 26) yv26 ws angular26) 32 1 = true := by decide +kernel
theorem yc26_33 : block (columnOK true (flip 26) yv26 ws angular26) 33 1 = true := by decide +kernel
theorem yc26_34 : block (columnOK true (flip 26) yv26 ws angular26) 34 1 = true := by decide +kernel
theorem yc26_35 : block (columnOK true (flip 26) yv26 ws angular26) 35 1 = true := by decide +kernel
theorem yc26_36 : block (columnOK true (flip 26) yv26 ws angular26) 36 1 = true := by decide +kernel
theorem yc26_37 : block (columnOK true (flip 26) yv26 ws angular26) 37 1 = true := by decide +kernel
theorem yc26_38 : block (columnOK true (flip 26) yv26 ws angular26) 38 1 = true := by decide +kernel
theorem yc26_39 : block (columnOK true (flip 26) yv26 ws angular26) 39 1 = true := by decide +kernel
theorem yc26_40 : block (columnOK true (flip 26) yv26 ws angular26) 40 1 = true := by decide +kernel
theorem yc26_41 : block (columnOK true (flip 26) yv26 ws angular26) 41 1 = true := by decide +kernel
theorem yc26_42 : block (columnOK true (flip 26) yv26 ws angular26) 42 1 = true := by decide +kernel
theorem yc26_43 : block (columnOK true (flip 26) yv26 ws angular26) 43 1 = true := by decide +kernel
theorem yc26_44 : block (columnOK true (flip 26) yv26 ws angular26) 44 1 = true := by decide +kernel
theorem yc26_45 : block (columnOK true (flip 26) yv26 ws angular26) 45 1 = true := by decide +kernel
theorem yc26_46 : block (columnOK true (flip 26) yv26 ws angular26) 46 1 = true := by decide +kernel
theorem yc26_47 : block (columnOK true (flip 26) yv26 ws angular26) 47 1 = true := by decide +kernel
theorem yc26_48 : block (columnOK true (flip 26) yv26 ws angular26) 48 1 = true := by decide +kernel
theorem yc26_49 : block (columnOK true (flip 26) yv26 ws angular26) 49 1 = true := by decide +kernel
theorem yc26_50 : block (columnOK true (flip 26) yv26 ws angular26) 50 1 = true := by decide +kernel
theorem yc26_51 : block (columnOK true (flip 26) yv26 ws angular26) 51 1 = true := by decide +kernel
theorem yc26_52 : block (columnOK true (flip 26) yv26 ws angular26) 52 1 = true := by decide +kernel
theorem yc26_53 : block (columnOK true (flip 26) yv26 ws angular26) 53 1 = true := by decide +kernel
theorem yc26_54 : block (columnOK true (flip 26) yv26 ws angular26) 54 1 = true := by decide +kernel
theorem yc26_55 : block (columnOK true (flip 26) yv26 ws angular26) 55 1 = true := by decide +kernel
theorem yc26_56 : block (columnOK true (flip 26) yv26 ws angular26) 56 1 = true := by decide +kernel
theorem yc26_57 : block (columnOK true (flip 26) yv26 ws angular26) 57 1 = true := by decide +kernel
theorem yc26_58 : block (columnOK true (flip 26) yv26 ws angular26) 58 1 = true := by decide +kernel
theorem yc26_59 : block (columnOK true (flip 26) yv26 ws angular26) 59 1 = true := by decide +kernel
theorem yc26_60 : block (columnOK true (flip 26) yv26 ws angular26) 60 1 = true := by decide +kernel
theorem yc26 : every (columnOK true (flip 26) yv26 ws angular26) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc26_0 yc26_1 rfl rfl) yc26_2 rfl rfl) yc26_3 rfl rfl) yc26_4 rfl rfl) yc26_5 rfl rfl) yc26_6 rfl rfl) yc26_7 rfl rfl) yc26_8 rfl rfl) yc26_9 rfl rfl) yc26_10 rfl rfl) yc26_11 rfl rfl) yc26_12 rfl rfl) yc26_13 rfl rfl) yc26_14 rfl rfl) yc26_15 rfl rfl) yc26_16 rfl rfl) yc26_17 rfl rfl) yc26_18 rfl rfl) yc26_19 rfl rfl) yc26_20 rfl rfl) yc26_21 rfl rfl) yc26_22 rfl rfl) yc26_23 rfl rfl) yc26_24 rfl rfl) yc26_25 rfl rfl) yc26_26 rfl rfl) yc26_27 rfl rfl) yc26_28 rfl rfl) yc26_29 rfl rfl) yc26_30 rfl rfl) yc26_31 rfl rfl) yc26_32 rfl rfl) yc26_33 rfl rfl) yc26_34 rfl rfl) yc26_35 rfl rfl) yc26_36 rfl rfl) yc26_37 rfl rfl) yc26_38 rfl rfl) yc26_39 rfl rfl) yc26_40 rfl rfl) yc26_41 rfl rfl) yc26_42 rfl rfl) yc26_43 rfl rfl) yc26_44 rfl rfl) yc26_45 rfl rfl) yc26_46 rfl rfl) yc26_47 rfl rfl) yc26_48 rfl rfl) yc26_49 rfl rfl) yc26_50 rfl rfl) yc26_51 rfl rfl) yc26_52 rfl rfl) yc26_53 rfl rfl) yc26_54 rfl rfl) yc26_55 rfl rfl) yc26_56 rfl rfl) yc26_57 rfl rfl) yc26_58 rfl rfl) yc26_59 rfl rfl) yc26_60 rfl rfl)
theorem yl26 : link 1026 true (flip 26) (read b26) yv26 ws angular26 = true :=
  linkFull yt26 yc26 (by decide +kernel)
theorem mid26 : intermediateOK angular26 = true := by decide +kernel
theorem yc123_0 : block (columnOK true (flip 123) yv26 ws angular123) 0 1 = true := by decide +kernel
theorem yc123_1 : block (columnOK true (flip 123) yv26 ws angular123) 1 1 = true := by decide +kernel
theorem yc123_2 : block (columnOK true (flip 123) yv26 ws angular123) 2 1 = true := by decide +kernel
theorem yc123_3 : block (columnOK true (flip 123) yv26 ws angular123) 3 1 = true := by decide +kernel
theorem yc123_4 : block (columnOK true (flip 123) yv26 ws angular123) 4 1 = true := by decide +kernel
theorem yc123_5 : block (columnOK true (flip 123) yv26 ws angular123) 5 1 = true := by decide +kernel
theorem yc123_6 : block (columnOK true (flip 123) yv26 ws angular123) 6 1 = true := by decide +kernel
theorem yc123_7 : block (columnOK true (flip 123) yv26 ws angular123) 7 1 = true := by decide +kernel
theorem yc123_8 : block (columnOK true (flip 123) yv26 ws angular123) 8 1 = true := by decide +kernel
theorem yc123_9 : block (columnOK true (flip 123) yv26 ws angular123) 9 1 = true := by decide +kernel
theorem yc123_10 : block (columnOK true (flip 123) yv26 ws angular123) 10 1 = true := by decide +kernel
theorem yc123_11 : block (columnOK true (flip 123) yv26 ws angular123) 11 1 = true := by decide +kernel
theorem yc123_12 : block (columnOK true (flip 123) yv26 ws angular123) 12 1 = true := by decide +kernel
theorem yc123_13 : block (columnOK true (flip 123) yv26 ws angular123) 13 1 = true := by decide +kernel
theorem yc123_14 : block (columnOK true (flip 123) yv26 ws angular123) 14 1 = true := by decide +kernel
theorem yc123_15 : block (columnOK true (flip 123) yv26 ws angular123) 15 1 = true := by decide +kernel
theorem yc123_16 : block (columnOK true (flip 123) yv26 ws angular123) 16 1 = true := by decide +kernel
theorem yc123_17 : block (columnOK true (flip 123) yv26 ws angular123) 17 1 = true := by decide +kernel
theorem yc123_18 : block (columnOK true (flip 123) yv26 ws angular123) 18 1 = true := by decide +kernel
theorem yc123_19 : block (columnOK true (flip 123) yv26 ws angular123) 19 1 = true := by decide +kernel
theorem yc123_20 : block (columnOK true (flip 123) yv26 ws angular123) 20 1 = true := by decide +kernel
theorem yc123_21 : block (columnOK true (flip 123) yv26 ws angular123) 21 1 = true := by decide +kernel
theorem yc123_22 : block (columnOK true (flip 123) yv26 ws angular123) 22 1 = true := by decide +kernel
theorem yc123_23 : block (columnOK true (flip 123) yv26 ws angular123) 23 1 = true := by decide +kernel
theorem yc123_24 : block (columnOK true (flip 123) yv26 ws angular123) 24 1 = true := by decide +kernel
theorem yc123_25 : block (columnOK true (flip 123) yv26 ws angular123) 25 1 = true := by decide +kernel
theorem yc123_26 : block (columnOK true (flip 123) yv26 ws angular123) 26 1 = true := by decide +kernel
theorem yc123_27 : block (columnOK true (flip 123) yv26 ws angular123) 27 1 = true := by decide +kernel
theorem yc123_28 : block (columnOK true (flip 123) yv26 ws angular123) 28 1 = true := by decide +kernel
theorem yc123_29 : block (columnOK true (flip 123) yv26 ws angular123) 29 1 = true := by decide +kernel
theorem yc123_30 : block (columnOK true (flip 123) yv26 ws angular123) 30 1 = true := by decide +kernel
theorem yc123_31 : block (columnOK true (flip 123) yv26 ws angular123) 31 1 = true := by decide +kernel
theorem yc123_32 : block (columnOK true (flip 123) yv26 ws angular123) 32 1 = true := by decide +kernel
theorem yc123_33 : block (columnOK true (flip 123) yv26 ws angular123) 33 1 = true := by decide +kernel
theorem yc123_34 : block (columnOK true (flip 123) yv26 ws angular123) 34 1 = true := by decide +kernel
theorem yc123_35 : block (columnOK true (flip 123) yv26 ws angular123) 35 1 = true := by decide +kernel
theorem yc123_36 : block (columnOK true (flip 123) yv26 ws angular123) 36 1 = true := by decide +kernel
theorem yc123_37 : block (columnOK true (flip 123) yv26 ws angular123) 37 1 = true := by decide +kernel
theorem yc123_38 : block (columnOK true (flip 123) yv26 ws angular123) 38 1 = true := by decide +kernel
theorem yc123_39 : block (columnOK true (flip 123) yv26 ws angular123) 39 1 = true := by decide +kernel
theorem yc123_40 : block (columnOK true (flip 123) yv26 ws angular123) 40 1 = true := by decide +kernel
theorem yc123_41 : block (columnOK true (flip 123) yv26 ws angular123) 41 1 = true := by decide +kernel
theorem yc123_42 : block (columnOK true (flip 123) yv26 ws angular123) 42 1 = true := by decide +kernel
theorem yc123_43 : block (columnOK true (flip 123) yv26 ws angular123) 43 1 = true := by decide +kernel
theorem yc123_44 : block (columnOK true (flip 123) yv26 ws angular123) 44 1 = true := by decide +kernel
theorem yc123_45 : block (columnOK true (flip 123) yv26 ws angular123) 45 1 = true := by decide +kernel
theorem yc123_46 : block (columnOK true (flip 123) yv26 ws angular123) 46 1 = true := by decide +kernel
theorem yc123_47 : block (columnOK true (flip 123) yv26 ws angular123) 47 1 = true := by decide +kernel
theorem yc123_48 : block (columnOK true (flip 123) yv26 ws angular123) 48 1 = true := by decide +kernel
theorem yc123_49 : block (columnOK true (flip 123) yv26 ws angular123) 49 1 = true := by decide +kernel
theorem yc123_50 : block (columnOK true (flip 123) yv26 ws angular123) 50 1 = true := by decide +kernel
theorem yc123_51 : block (columnOK true (flip 123) yv26 ws angular123) 51 1 = true := by decide +kernel
theorem yc123_52 : block (columnOK true (flip 123) yv26 ws angular123) 52 1 = true := by decide +kernel
theorem yc123_53 : block (columnOK true (flip 123) yv26 ws angular123) 53 1 = true := by decide +kernel
theorem yc123_54 : block (columnOK true (flip 123) yv26 ws angular123) 54 1 = true := by decide +kernel
theorem yc123_55 : block (columnOK true (flip 123) yv26 ws angular123) 55 1 = true := by decide +kernel
theorem yc123_56 : block (columnOK true (flip 123) yv26 ws angular123) 56 1 = true := by decide +kernel
theorem yc123_57 : block (columnOK true (flip 123) yv26 ws angular123) 57 1 = true := by decide +kernel
theorem yc123_58 : block (columnOK true (flip 123) yv26 ws angular123) 58 1 = true := by decide +kernel
theorem yc123_59 : block (columnOK true (flip 123) yv26 ws angular123) 59 1 = true := by decide +kernel
theorem yc123_60 : block (columnOK true (flip 123) yv26 ws angular123) 60 1 = true := by decide +kernel
theorem yc123 : every (columnOK true (flip 123) yv26 ws angular123) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc123_0 yc123_1 rfl rfl) yc123_2 rfl rfl) yc123_3 rfl rfl) yc123_4 rfl rfl) yc123_5 rfl rfl) yc123_6 rfl rfl) yc123_7 rfl rfl) yc123_8 rfl rfl) yc123_9 rfl rfl) yc123_10 rfl rfl) yc123_11 rfl rfl) yc123_12 rfl rfl) yc123_13 rfl rfl) yc123_14 rfl rfl) yc123_15 rfl rfl) yc123_16 rfl rfl) yc123_17 rfl rfl) yc123_18 rfl rfl) yc123_19 rfl rfl) yc123_20 rfl rfl) yc123_21 rfl rfl) yc123_22 rfl rfl) yc123_23 rfl rfl) yc123_24 rfl rfl) yc123_25 rfl rfl) yc123_26 rfl rfl) yc123_27 rfl rfl) yc123_28 rfl rfl) yc123_29 rfl rfl) yc123_30 rfl rfl) yc123_31 rfl rfl) yc123_32 rfl rfl) yc123_33 rfl rfl) yc123_34 rfl rfl) yc123_35 rfl rfl) yc123_36 rfl rfl) yc123_37 rfl rfl) yc123_38 rfl rfl) yc123_39 rfl rfl) yc123_40 rfl rfl) yc123_41 rfl rfl) yc123_42 rfl rfl) yc123_43 rfl rfl) yc123_44 rfl rfl) yc123_45 rfl rfl) yc123_46 rfl rfl) yc123_47 rfl rfl) yc123_48 rfl rfl) yc123_49 rfl rfl) yc123_50 rfl rfl) yc123_51 rfl rfl) yc123_52 rfl rfl) yc123_53 rfl rfl) yc123_54 rfl rfl) yc123_55 rfl rfl) yc123_56 rfl rfl) yc123_57 rfl rfl) yc123_58 rfl rfl) yc123_59 rfl rfl) yc123_60 rfl rfl)
theorem yl123 : link 1026 true (flip 123) (read b26) yv26 ws angular123 = true :=
  linkFull yt26 yc123 (by decide +kernel)
theorem mid123 : intermediateOK angular123 = true := by decide +kernel
