import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a33 : Data := yReal 33
def b33 : Data := yImag 33
theorem yr33_0 : block (angChecks 33 a33 b33) 0 34 = true := angBlock_to_block 33 a33 b33 0 34 (by decide +kernel)
theorem yr33_1 : block (angChecks 33 a33 b33) 34 34 = true := angBlock_to_block 33 a33 b33 34 34 (by decide +kernel)
theorem yr33_2 : block (angChecks 33 a33 b33) 68 34 = true := angBlock_to_block 33 a33 b33 68 34 (by decide +kernel)
theorem yr33_3 : block (angChecks 33 a33 b33) 102 34 = true := angBlock_to_block 33 a33 b33 102 34 (by decide +kernel)
theorem yr33_4 : block (angChecks 33 a33 b33) 136 34 = true := angBlock_to_block 33 a33 b33 136 34 (by decide +kernel)
theorem yr33_5 : block (angChecks 33 a33 b33) 170 34 = true := angBlock_to_block 33 a33 b33 170 34 (by decide +kernel)
theorem yr33_6 : block (angChecks 33 a33 b33) 204 34 = true := angBlock_to_block 33 a33 b33 204 34 (by decide +kernel)
theorem yr33_7 : block (angChecks 33 a33 b33) 238 34 = true := angBlock_to_block 33 a33 b33 238 34 (by decide +kernel)
theorem yr33_8 : block (angChecks 33 a33 b33) 272 34 = true := angBlock_to_block 33 a33 b33 272 34 (by decide +kernel)
theorem yr33_9 : block (angChecks 33 a33 b33) 306 34 = true := angBlock_to_block 33 a33 b33 306 34 (by decide +kernel)
theorem yr33_10 : block (angChecks 33 a33 b33) 340 34 = true := angBlock_to_block 33 a33 b33 340 34 (by decide +kernel)
theorem yr33_11 : block (angChecks 33 a33 b33) 374 34 = true := angBlock_to_block 33 a33 b33 374 34 (by decide +kernel)
theorem yr33_12 : block (angChecks 33 a33 b33) 408 34 = true := angBlock_to_block 33 a33 b33 408 34 (by decide +kernel)
theorem yr33_13 : block (angChecks 33 a33 b33) 442 34 = true := angBlock_to_block 33 a33 b33 442 34 (by decide +kernel)
theorem yr33_14 : block (angChecks 33 a33 b33) 476 34 = true := angBlock_to_block 33 a33 b33 476 34 (by decide +kernel)
theorem yr33_15 : block (angChecks 33 a33 b33) 510 34 = true := angBlock_to_block 33 a33 b33 510 34 (by decide +kernel)
theorem yr33_16 : block (angChecks 33 a33 b33) 544 34 = true := angBlock_to_block 33 a33 b33 544 34 (by decide +kernel)
theorem yr33_17 : block (angChecks 33 a33 b33) 578 34 = true := angBlock_to_block 33 a33 b33 578 34 (by decide +kernel)
theorem yr33_18 : block (angChecks 33 a33 b33) 612 34 = true := angBlock_to_block 33 a33 b33 612 34 (by decide +kernel)
theorem yr33_19 : block (angChecks 33 a33 b33) 646 34 = true := angBlock_to_block 33 a33 b33 646 34 (by decide +kernel)
theorem yr33_20 : block (angChecks 33 a33 b33) 680 34 = true := angBlock_to_block 33 a33 b33 680 34 (by decide +kernel)
theorem yr33_21 : block (angChecks 33 a33 b33) 714 34 = true := angBlock_to_block 33 a33 b33 714 34 (by decide +kernel)
theorem yr33_22 : block (angChecks 33 a33 b33) 748 34 = true := angBlock_to_block 33 a33 b33 748 34 (by decide +kernel)
theorem yr33_23 : block (angChecks 33 a33 b33) 782 34 = true := angBlock_to_block 33 a33 b33 782 34 (by decide +kernel)
theorem yr33_24 : block (angChecks 33 a33 b33) 816 34 = true := angBlock_to_block 33 a33 b33 816 34 (by decide +kernel)
theorem yr33_25 : block (angChecks 33 a33 b33) 850 34 = true := angBlock_to_block 33 a33 b33 850 34 (by decide +kernel)
theorem yr33_26 : block (angChecks 33 a33 b33) 884 34 = true := angBlock_to_block 33 a33 b33 884 34 (by decide +kernel)
theorem yr33_27 : block (angChecks 33 a33 b33) 918 34 = true := angBlock_to_block 33 a33 b33 918 34 (by decide +kernel)
theorem yr33_28 : block (angChecks 33 a33 b33) 952 34 = true := angBlock_to_block 33 a33 b33 952 34 (by decide +kernel)
theorem yr33_29 : block (angChecks 33 a33 b33) 986 34 = true := angBlock_to_block 33 a33 b33 986 34 (by decide +kernel)
theorem yr33_30 : block (angChecks 33 a33 b33) 1020 6 = true := angBlock_to_block 33 a33 b33 1020 6 (by decide +kernel)
theorem yr33 : angularOK (ycell 33) (read a33) (read b33) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr33_0 yr33_1 rfl rfl) yr33_2 rfl rfl) yr33_3 rfl rfl) yr33_4 rfl rfl) yr33_5 rfl rfl) yr33_6 rfl rfl) yr33_7 rfl rfl) yr33_8 rfl rfl) yr33_9 rfl rfl) yr33_10 rfl rfl) yr33_11 rfl rfl) yr33_12 rfl rfl) yr33_13 rfl rfl) yr33_14 rfl rfl) yr33_15 rfl rfl) yr33_16 rfl rfl) yr33_17 rfl rfl) yr33_18 rfl rfl) yr33_19 rfl rfl) yr33_20 rfl rfl) yr33_21 rfl rfl) yr33_22 rfl rfl) yr33_23 rfl rfl) yr33_24 rfl rfl) yr33_25 rfl rfl) yr33_26 rfl rfl) yr33_27 rfl rfl) yr33_28 rfl rfl) yr33_29 rfl rfl) yr33_30 rfl rfl) (by decide +kernel)

def yv33 : PackedRows := yPacked 33
theorem yt33_0 : block (taylorOK (read b33) yv33) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 0 65 (by decide +kernel)
theorem yt33_1 : block (taylorOK (read b33) yv33) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 65 65 (by decide +kernel)
theorem yt33_2 : block (taylorOK (read b33) yv33) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 130 65 (by decide +kernel)
theorem yt33_3 : block (taylorOK (read b33) yv33) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 195 65 (by decide +kernel)
theorem yt33_4 : block (taylorOK (read b33) yv33) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 260 65 (by decide +kernel)
theorem yt33_5 : block (taylorOK (read b33) yv33) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 325 65 (by decide +kernel)
theorem yt33_6 : block (taylorOK (read b33) yv33) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 390 65 (by decide +kernel)
theorem yt33_7 : block (taylorOK (read b33) yv33) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 455 65 (by decide +kernel)
theorem yt33_8 : block (taylorOK (read b33) yv33) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 520 65 (by decide +kernel)
theorem yt33_9 : block (taylorOK (read b33) yv33) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 585 65 (by decide +kernel)
theorem yt33_10 : block (taylorOK (read b33) yv33) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 650 65 (by decide +kernel)
theorem yt33_11 : block (taylorOK (read b33) yv33) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 715 65 (by decide +kernel)
theorem yt33_12 : block (taylorOK (read b33) yv33) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 780 65 (by decide +kernel)
theorem yt33_13 : block (taylorOK (read b33) yv33) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 845 65 (by decide +kernel)
theorem yt33_14 : block (taylorOK (read b33) yv33) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 910 65 (by decide +kernel)
theorem yt33_15 : block (taylorOK (read b33) yv33) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b33 yv33 975 51 (by decide +kernel)
theorem yt33 : every (taylorOK (read b33) yv33) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt33_0 yt33_1 rfl rfl) yt33_2 rfl rfl) yt33_3 rfl rfl) yt33_4 rfl rfl) yt33_5 rfl rfl) yt33_6 rfl rfl) yt33_7 rfl rfl) yt33_8 rfl rfl) yt33_9 rfl rfl) yt33_10 rfl rfl) yt33_11 rfl rfl) yt33_12 rfl rfl) yt33_13 rfl rfl) yt33_14 rfl rfl) yt33_15 rfl rfl)
theorem yc33_0 : block (columnOK true (flip 33) yv33 ws angular33) 0 1 = true := by decide +kernel
theorem yc33_1 : block (columnOK true (flip 33) yv33 ws angular33) 1 1 = true := by decide +kernel
theorem yc33_2 : block (columnOK true (flip 33) yv33 ws angular33) 2 1 = true := by decide +kernel
theorem yc33_3 : block (columnOK true (flip 33) yv33 ws angular33) 3 1 = true := by decide +kernel
theorem yc33_4 : block (columnOK true (flip 33) yv33 ws angular33) 4 1 = true := by decide +kernel
theorem yc33_5 : block (columnOK true (flip 33) yv33 ws angular33) 5 1 = true := by decide +kernel
theorem yc33_6 : block (columnOK true (flip 33) yv33 ws angular33) 6 1 = true := by decide +kernel
theorem yc33_7 : block (columnOK true (flip 33) yv33 ws angular33) 7 1 = true := by decide +kernel
theorem yc33_8 : block (columnOK true (flip 33) yv33 ws angular33) 8 1 = true := by decide +kernel
theorem yc33_9 : block (columnOK true (flip 33) yv33 ws angular33) 9 1 = true := by decide +kernel
theorem yc33_10 : block (columnOK true (flip 33) yv33 ws angular33) 10 1 = true := by decide +kernel
theorem yc33_11 : block (columnOK true (flip 33) yv33 ws angular33) 11 1 = true := by decide +kernel
theorem yc33_12 : block (columnOK true (flip 33) yv33 ws angular33) 12 1 = true := by decide +kernel
theorem yc33_13 : block (columnOK true (flip 33) yv33 ws angular33) 13 1 = true := by decide +kernel
theorem yc33_14 : block (columnOK true (flip 33) yv33 ws angular33) 14 1 = true := by decide +kernel
theorem yc33_15 : block (columnOK true (flip 33) yv33 ws angular33) 15 1 = true := by decide +kernel
theorem yc33_16 : block (columnOK true (flip 33) yv33 ws angular33) 16 1 = true := by decide +kernel
theorem yc33_17 : block (columnOK true (flip 33) yv33 ws angular33) 17 1 = true := by decide +kernel
theorem yc33_18 : block (columnOK true (flip 33) yv33 ws angular33) 18 1 = true := by decide +kernel
theorem yc33_19 : block (columnOK true (flip 33) yv33 ws angular33) 19 1 = true := by decide +kernel
theorem yc33_20 : block (columnOK true (flip 33) yv33 ws angular33) 20 1 = true := by decide +kernel
theorem yc33_21 : block (columnOK true (flip 33) yv33 ws angular33) 21 1 = true := by decide +kernel
theorem yc33_22 : block (columnOK true (flip 33) yv33 ws angular33) 22 1 = true := by decide +kernel
theorem yc33_23 : block (columnOK true (flip 33) yv33 ws angular33) 23 1 = true := by decide +kernel
theorem yc33_24 : block (columnOK true (flip 33) yv33 ws angular33) 24 1 = true := by decide +kernel
theorem yc33_25 : block (columnOK true (flip 33) yv33 ws angular33) 25 1 = true := by decide +kernel
theorem yc33_26 : block (columnOK true (flip 33) yv33 ws angular33) 26 1 = true := by decide +kernel
theorem yc33_27 : block (columnOK true (flip 33) yv33 ws angular33) 27 1 = true := by decide +kernel
theorem yc33_28 : block (columnOK true (flip 33) yv33 ws angular33) 28 1 = true := by decide +kernel
theorem yc33_29 : block (columnOK true (flip 33) yv33 ws angular33) 29 1 = true := by decide +kernel
theorem yc33_30 : block (columnOK true (flip 33) yv33 ws angular33) 30 1 = true := by decide +kernel
theorem yc33_31 : block (columnOK true (flip 33) yv33 ws angular33) 31 1 = true := by decide +kernel
theorem yc33_32 : block (columnOK true (flip 33) yv33 ws angular33) 32 1 = true := by decide +kernel
theorem yc33_33 : block (columnOK true (flip 33) yv33 ws angular33) 33 1 = true := by decide +kernel
theorem yc33_34 : block (columnOK true (flip 33) yv33 ws angular33) 34 1 = true := by decide +kernel
theorem yc33_35 : block (columnOK true (flip 33) yv33 ws angular33) 35 1 = true := by decide +kernel
theorem yc33_36 : block (columnOK true (flip 33) yv33 ws angular33) 36 1 = true := by decide +kernel
theorem yc33_37 : block (columnOK true (flip 33) yv33 ws angular33) 37 1 = true := by decide +kernel
theorem yc33_38 : block (columnOK true (flip 33) yv33 ws angular33) 38 1 = true := by decide +kernel
theorem yc33_39 : block (columnOK true (flip 33) yv33 ws angular33) 39 1 = true := by decide +kernel
theorem yc33_40 : block (columnOK true (flip 33) yv33 ws angular33) 40 1 = true := by decide +kernel
theorem yc33_41 : block (columnOK true (flip 33) yv33 ws angular33) 41 1 = true := by decide +kernel
theorem yc33_42 : block (columnOK true (flip 33) yv33 ws angular33) 42 1 = true := by decide +kernel
theorem yc33_43 : block (columnOK true (flip 33) yv33 ws angular33) 43 1 = true := by decide +kernel
theorem yc33_44 : block (columnOK true (flip 33) yv33 ws angular33) 44 1 = true := by decide +kernel
theorem yc33_45 : block (columnOK true (flip 33) yv33 ws angular33) 45 1 = true := by decide +kernel
theorem yc33_46 : block (columnOK true (flip 33) yv33 ws angular33) 46 1 = true := by decide +kernel
theorem yc33_47 : block (columnOK true (flip 33) yv33 ws angular33) 47 1 = true := by decide +kernel
theorem yc33_48 : block (columnOK true (flip 33) yv33 ws angular33) 48 1 = true := by decide +kernel
theorem yc33_49 : block (columnOK true (flip 33) yv33 ws angular33) 49 1 = true := by decide +kernel
theorem yc33_50 : block (columnOK true (flip 33) yv33 ws angular33) 50 1 = true := by decide +kernel
theorem yc33_51 : block (columnOK true (flip 33) yv33 ws angular33) 51 1 = true := by decide +kernel
theorem yc33_52 : block (columnOK true (flip 33) yv33 ws angular33) 52 1 = true := by decide +kernel
theorem yc33_53 : block (columnOK true (flip 33) yv33 ws angular33) 53 1 = true := by decide +kernel
theorem yc33_54 : block (columnOK true (flip 33) yv33 ws angular33) 54 1 = true := by decide +kernel
theorem yc33_55 : block (columnOK true (flip 33) yv33 ws angular33) 55 1 = true := by decide +kernel
theorem yc33_56 : block (columnOK true (flip 33) yv33 ws angular33) 56 1 = true := by decide +kernel
theorem yc33_57 : block (columnOK true (flip 33) yv33 ws angular33) 57 1 = true := by decide +kernel
theorem yc33_58 : block (columnOK true (flip 33) yv33 ws angular33) 58 1 = true := by decide +kernel
theorem yc33_59 : block (columnOK true (flip 33) yv33 ws angular33) 59 1 = true := by decide +kernel
theorem yc33_60 : block (columnOK true (flip 33) yv33 ws angular33) 60 1 = true := by decide +kernel
theorem yc33 : every (columnOK true (flip 33) yv33 ws angular33) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc33_0 yc33_1 rfl rfl) yc33_2 rfl rfl) yc33_3 rfl rfl) yc33_4 rfl rfl) yc33_5 rfl rfl) yc33_6 rfl rfl) yc33_7 rfl rfl) yc33_8 rfl rfl) yc33_9 rfl rfl) yc33_10 rfl rfl) yc33_11 rfl rfl) yc33_12 rfl rfl) yc33_13 rfl rfl) yc33_14 rfl rfl) yc33_15 rfl rfl) yc33_16 rfl rfl) yc33_17 rfl rfl) yc33_18 rfl rfl) yc33_19 rfl rfl) yc33_20 rfl rfl) yc33_21 rfl rfl) yc33_22 rfl rfl) yc33_23 rfl rfl) yc33_24 rfl rfl) yc33_25 rfl rfl) yc33_26 rfl rfl) yc33_27 rfl rfl) yc33_28 rfl rfl) yc33_29 rfl rfl) yc33_30 rfl rfl) yc33_31 rfl rfl) yc33_32 rfl rfl) yc33_33 rfl rfl) yc33_34 rfl rfl) yc33_35 rfl rfl) yc33_36 rfl rfl) yc33_37 rfl rfl) yc33_38 rfl rfl) yc33_39 rfl rfl) yc33_40 rfl rfl) yc33_41 rfl rfl) yc33_42 rfl rfl) yc33_43 rfl rfl) yc33_44 rfl rfl) yc33_45 rfl rfl) yc33_46 rfl rfl) yc33_47 rfl rfl) yc33_48 rfl rfl) yc33_49 rfl rfl) yc33_50 rfl rfl) yc33_51 rfl rfl) yc33_52 rfl rfl) yc33_53 rfl rfl) yc33_54 rfl rfl) yc33_55 rfl rfl) yc33_56 rfl rfl) yc33_57 rfl rfl) yc33_58 rfl rfl) yc33_59 rfl rfl) yc33_60 rfl rfl)
theorem yl33 : link 1026 true (flip 33) (read b33) yv33 ws angular33 = true :=
  linkFull yt33 yc33 (by decide +kernel)
theorem mid33 : intermediateOK angular33 = true := by decide +kernel
theorem yc130_0 : block (columnOK true (flip 130) yv33 ws angular130) 0 1 = true := by decide +kernel
theorem yc130_1 : block (columnOK true (flip 130) yv33 ws angular130) 1 1 = true := by decide +kernel
theorem yc130_2 : block (columnOK true (flip 130) yv33 ws angular130) 2 1 = true := by decide +kernel
theorem yc130_3 : block (columnOK true (flip 130) yv33 ws angular130) 3 1 = true := by decide +kernel
theorem yc130_4 : block (columnOK true (flip 130) yv33 ws angular130) 4 1 = true := by decide +kernel
theorem yc130_5 : block (columnOK true (flip 130) yv33 ws angular130) 5 1 = true := by decide +kernel
theorem yc130_6 : block (columnOK true (flip 130) yv33 ws angular130) 6 1 = true := by decide +kernel
theorem yc130_7 : block (columnOK true (flip 130) yv33 ws angular130) 7 1 = true := by decide +kernel
theorem yc130_8 : block (columnOK true (flip 130) yv33 ws angular130) 8 1 = true := by decide +kernel
theorem yc130_9 : block (columnOK true (flip 130) yv33 ws angular130) 9 1 = true := by decide +kernel
theorem yc130_10 : block (columnOK true (flip 130) yv33 ws angular130) 10 1 = true := by decide +kernel
theorem yc130_11 : block (columnOK true (flip 130) yv33 ws angular130) 11 1 = true := by decide +kernel
theorem yc130_12 : block (columnOK true (flip 130) yv33 ws angular130) 12 1 = true := by decide +kernel
theorem yc130_13 : block (columnOK true (flip 130) yv33 ws angular130) 13 1 = true := by decide +kernel
theorem yc130_14 : block (columnOK true (flip 130) yv33 ws angular130) 14 1 = true := by decide +kernel
theorem yc130_15 : block (columnOK true (flip 130) yv33 ws angular130) 15 1 = true := by decide +kernel
theorem yc130_16 : block (columnOK true (flip 130) yv33 ws angular130) 16 1 = true := by decide +kernel
theorem yc130_17 : block (columnOK true (flip 130) yv33 ws angular130) 17 1 = true := by decide +kernel
theorem yc130_18 : block (columnOK true (flip 130) yv33 ws angular130) 18 1 = true := by decide +kernel
theorem yc130_19 : block (columnOK true (flip 130) yv33 ws angular130) 19 1 = true := by decide +kernel
theorem yc130_20 : block (columnOK true (flip 130) yv33 ws angular130) 20 1 = true := by decide +kernel
theorem yc130_21 : block (columnOK true (flip 130) yv33 ws angular130) 21 1 = true := by decide +kernel
theorem yc130_22 : block (columnOK true (flip 130) yv33 ws angular130) 22 1 = true := by decide +kernel
theorem yc130_23 : block (columnOK true (flip 130) yv33 ws angular130) 23 1 = true := by decide +kernel
theorem yc130_24 : block (columnOK true (flip 130) yv33 ws angular130) 24 1 = true := by decide +kernel
theorem yc130_25 : block (columnOK true (flip 130) yv33 ws angular130) 25 1 = true := by decide +kernel
theorem yc130_26 : block (columnOK true (flip 130) yv33 ws angular130) 26 1 = true := by decide +kernel
theorem yc130_27 : block (columnOK true (flip 130) yv33 ws angular130) 27 1 = true := by decide +kernel
theorem yc130_28 : block (columnOK true (flip 130) yv33 ws angular130) 28 1 = true := by decide +kernel
theorem yc130_29 : block (columnOK true (flip 130) yv33 ws angular130) 29 1 = true := by decide +kernel
theorem yc130_30 : block (columnOK true (flip 130) yv33 ws angular130) 30 1 = true := by decide +kernel
theorem yc130_31 : block (columnOK true (flip 130) yv33 ws angular130) 31 1 = true := by decide +kernel
theorem yc130_32 : block (columnOK true (flip 130) yv33 ws angular130) 32 1 = true := by decide +kernel
theorem yc130_33 : block (columnOK true (flip 130) yv33 ws angular130) 33 1 = true := by decide +kernel
theorem yc130_34 : block (columnOK true (flip 130) yv33 ws angular130) 34 1 = true := by decide +kernel
theorem yc130_35 : block (columnOK true (flip 130) yv33 ws angular130) 35 1 = true := by decide +kernel
theorem yc130_36 : block (columnOK true (flip 130) yv33 ws angular130) 36 1 = true := by decide +kernel
theorem yc130_37 : block (columnOK true (flip 130) yv33 ws angular130) 37 1 = true := by decide +kernel
theorem yc130_38 : block (columnOK true (flip 130) yv33 ws angular130) 38 1 = true := by decide +kernel
theorem yc130_39 : block (columnOK true (flip 130) yv33 ws angular130) 39 1 = true := by decide +kernel
theorem yc130_40 : block (columnOK true (flip 130) yv33 ws angular130) 40 1 = true := by decide +kernel
theorem yc130_41 : block (columnOK true (flip 130) yv33 ws angular130) 41 1 = true := by decide +kernel
theorem yc130_42 : block (columnOK true (flip 130) yv33 ws angular130) 42 1 = true := by decide +kernel
theorem yc130_43 : block (columnOK true (flip 130) yv33 ws angular130) 43 1 = true := by decide +kernel
theorem yc130_44 : block (columnOK true (flip 130) yv33 ws angular130) 44 1 = true := by decide +kernel
theorem yc130_45 : block (columnOK true (flip 130) yv33 ws angular130) 45 1 = true := by decide +kernel
theorem yc130_46 : block (columnOK true (flip 130) yv33 ws angular130) 46 1 = true := by decide +kernel
theorem yc130_47 : block (columnOK true (flip 130) yv33 ws angular130) 47 1 = true := by decide +kernel
theorem yc130_48 : block (columnOK true (flip 130) yv33 ws angular130) 48 1 = true := by decide +kernel
theorem yc130_49 : block (columnOK true (flip 130) yv33 ws angular130) 49 1 = true := by decide +kernel
theorem yc130_50 : block (columnOK true (flip 130) yv33 ws angular130) 50 1 = true := by decide +kernel
theorem yc130_51 : block (columnOK true (flip 130) yv33 ws angular130) 51 1 = true := by decide +kernel
theorem yc130_52 : block (columnOK true (flip 130) yv33 ws angular130) 52 1 = true := by decide +kernel
theorem yc130_53 : block (columnOK true (flip 130) yv33 ws angular130) 53 1 = true := by decide +kernel
theorem yc130_54 : block (columnOK true (flip 130) yv33 ws angular130) 54 1 = true := by decide +kernel
theorem yc130_55 : block (columnOK true (flip 130) yv33 ws angular130) 55 1 = true := by decide +kernel
theorem yc130_56 : block (columnOK true (flip 130) yv33 ws angular130) 56 1 = true := by decide +kernel
theorem yc130_57 : block (columnOK true (flip 130) yv33 ws angular130) 57 1 = true := by decide +kernel
theorem yc130_58 : block (columnOK true (flip 130) yv33 ws angular130) 58 1 = true := by decide +kernel
theorem yc130_59 : block (columnOK true (flip 130) yv33 ws angular130) 59 1 = true := by decide +kernel
theorem yc130_60 : block (columnOK true (flip 130) yv33 ws angular130) 60 1 = true := by decide +kernel
theorem yc130 : every (columnOK true (flip 130) yv33 ws angular130) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc130_0 yc130_1 rfl rfl) yc130_2 rfl rfl) yc130_3 rfl rfl) yc130_4 rfl rfl) yc130_5 rfl rfl) yc130_6 rfl rfl) yc130_7 rfl rfl) yc130_8 rfl rfl) yc130_9 rfl rfl) yc130_10 rfl rfl) yc130_11 rfl rfl) yc130_12 rfl rfl) yc130_13 rfl rfl) yc130_14 rfl rfl) yc130_15 rfl rfl) yc130_16 rfl rfl) yc130_17 rfl rfl) yc130_18 rfl rfl) yc130_19 rfl rfl) yc130_20 rfl rfl) yc130_21 rfl rfl) yc130_22 rfl rfl) yc130_23 rfl rfl) yc130_24 rfl rfl) yc130_25 rfl rfl) yc130_26 rfl rfl) yc130_27 rfl rfl) yc130_28 rfl rfl) yc130_29 rfl rfl) yc130_30 rfl rfl) yc130_31 rfl rfl) yc130_32 rfl rfl) yc130_33 rfl rfl) yc130_34 rfl rfl) yc130_35 rfl rfl) yc130_36 rfl rfl) yc130_37 rfl rfl) yc130_38 rfl rfl) yc130_39 rfl rfl) yc130_40 rfl rfl) yc130_41 rfl rfl) yc130_42 rfl rfl) yc130_43 rfl rfl) yc130_44 rfl rfl) yc130_45 rfl rfl) yc130_46 rfl rfl) yc130_47 rfl rfl) yc130_48 rfl rfl) yc130_49 rfl rfl) yc130_50 rfl rfl) yc130_51 rfl rfl) yc130_52 rfl rfl) yc130_53 rfl rfl) yc130_54 rfl rfl) yc130_55 rfl rfl) yc130_56 rfl rfl) yc130_57 rfl rfl) yc130_58 rfl rfl) yc130_59 rfl rfl) yc130_60 rfl rfl)
theorem yl130 : link 1026 true (flip 130) (read b33) yv33 ws angular130 = true :=
  linkFull yt33 yc130 (by decide +kernel)
theorem mid130 : intermediateOK angular130 = true := by decide +kernel
