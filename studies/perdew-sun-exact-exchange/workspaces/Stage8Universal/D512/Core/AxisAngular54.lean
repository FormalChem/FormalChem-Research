import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a54 : Data := yReal 54
def b54 : Data := yImag 54
theorem yr54_0 : block (angChecks 54 a54 b54) 0 34 = true := angBlock_to_block 54 a54 b54 0 34 (by decide +kernel)
theorem yr54_1 : block (angChecks 54 a54 b54) 34 34 = true := angBlock_to_block 54 a54 b54 34 34 (by decide +kernel)
theorem yr54_2 : block (angChecks 54 a54 b54) 68 34 = true := angBlock_to_block 54 a54 b54 68 34 (by decide +kernel)
theorem yr54_3 : block (angChecks 54 a54 b54) 102 34 = true := angBlock_to_block 54 a54 b54 102 34 (by decide +kernel)
theorem yr54_4 : block (angChecks 54 a54 b54) 136 34 = true := angBlock_to_block 54 a54 b54 136 34 (by decide +kernel)
theorem yr54_5 : block (angChecks 54 a54 b54) 170 34 = true := angBlock_to_block 54 a54 b54 170 34 (by decide +kernel)
theorem yr54_6 : block (angChecks 54 a54 b54) 204 34 = true := angBlock_to_block 54 a54 b54 204 34 (by decide +kernel)
theorem yr54_7 : block (angChecks 54 a54 b54) 238 34 = true := angBlock_to_block 54 a54 b54 238 34 (by decide +kernel)
theorem yr54_8 : block (angChecks 54 a54 b54) 272 34 = true := angBlock_to_block 54 a54 b54 272 34 (by decide +kernel)
theorem yr54_9 : block (angChecks 54 a54 b54) 306 34 = true := angBlock_to_block 54 a54 b54 306 34 (by decide +kernel)
theorem yr54_10 : block (angChecks 54 a54 b54) 340 34 = true := angBlock_to_block 54 a54 b54 340 34 (by decide +kernel)
theorem yr54_11 : block (angChecks 54 a54 b54) 374 34 = true := angBlock_to_block 54 a54 b54 374 34 (by decide +kernel)
theorem yr54_12 : block (angChecks 54 a54 b54) 408 34 = true := angBlock_to_block 54 a54 b54 408 34 (by decide +kernel)
theorem yr54_13 : block (angChecks 54 a54 b54) 442 34 = true := angBlock_to_block 54 a54 b54 442 34 (by decide +kernel)
theorem yr54_14 : block (angChecks 54 a54 b54) 476 34 = true := angBlock_to_block 54 a54 b54 476 34 (by decide +kernel)
theorem yr54_15 : block (angChecks 54 a54 b54) 510 34 = true := angBlock_to_block 54 a54 b54 510 34 (by decide +kernel)
theorem yr54_16 : block (angChecks 54 a54 b54) 544 34 = true := angBlock_to_block 54 a54 b54 544 34 (by decide +kernel)
theorem yr54_17 : block (angChecks 54 a54 b54) 578 34 = true := angBlock_to_block 54 a54 b54 578 34 (by decide +kernel)
theorem yr54_18 : block (angChecks 54 a54 b54) 612 34 = true := angBlock_to_block 54 a54 b54 612 34 (by decide +kernel)
theorem yr54_19 : block (angChecks 54 a54 b54) 646 34 = true := angBlock_to_block 54 a54 b54 646 34 (by decide +kernel)
theorem yr54_20 : block (angChecks 54 a54 b54) 680 34 = true := angBlock_to_block 54 a54 b54 680 34 (by decide +kernel)
theorem yr54_21 : block (angChecks 54 a54 b54) 714 34 = true := angBlock_to_block 54 a54 b54 714 34 (by decide +kernel)
theorem yr54_22 : block (angChecks 54 a54 b54) 748 34 = true := angBlock_to_block 54 a54 b54 748 34 (by decide +kernel)
theorem yr54_23 : block (angChecks 54 a54 b54) 782 34 = true := angBlock_to_block 54 a54 b54 782 34 (by decide +kernel)
theorem yr54_24 : block (angChecks 54 a54 b54) 816 34 = true := angBlock_to_block 54 a54 b54 816 34 (by decide +kernel)
theorem yr54_25 : block (angChecks 54 a54 b54) 850 34 = true := angBlock_to_block 54 a54 b54 850 34 (by decide +kernel)
theorem yr54_26 : block (angChecks 54 a54 b54) 884 34 = true := angBlock_to_block 54 a54 b54 884 34 (by decide +kernel)
theorem yr54_27 : block (angChecks 54 a54 b54) 918 34 = true := angBlock_to_block 54 a54 b54 918 34 (by decide +kernel)
theorem yr54_28 : block (angChecks 54 a54 b54) 952 34 = true := angBlock_to_block 54 a54 b54 952 34 (by decide +kernel)
theorem yr54_29 : block (angChecks 54 a54 b54) 986 34 = true := angBlock_to_block 54 a54 b54 986 34 (by decide +kernel)
theorem yr54_30 : block (angChecks 54 a54 b54) 1020 6 = true := angBlock_to_block 54 a54 b54 1020 6 (by decide +kernel)
theorem yr54 : angularOK (ycell 54) (read a54) (read b54) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr54_0 yr54_1 rfl rfl) yr54_2 rfl rfl) yr54_3 rfl rfl) yr54_4 rfl rfl) yr54_5 rfl rfl) yr54_6 rfl rfl) yr54_7 rfl rfl) yr54_8 rfl rfl) yr54_9 rfl rfl) yr54_10 rfl rfl) yr54_11 rfl rfl) yr54_12 rfl rfl) yr54_13 rfl rfl) yr54_14 rfl rfl) yr54_15 rfl rfl) yr54_16 rfl rfl) yr54_17 rfl rfl) yr54_18 rfl rfl) yr54_19 rfl rfl) yr54_20 rfl rfl) yr54_21 rfl rfl) yr54_22 rfl rfl) yr54_23 rfl rfl) yr54_24 rfl rfl) yr54_25 rfl rfl) yr54_26 rfl rfl) yr54_27 rfl rfl) yr54_28 rfl rfl) yr54_29 rfl rfl) yr54_30 rfl rfl) (by decide +kernel)

def yv54 : PackedRows := yPacked 54
theorem yt54_0 : block (taylorOK (read b54) yv54) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 0 65 (by decide +kernel)
theorem yt54_1 : block (taylorOK (read b54) yv54) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 65 65 (by decide +kernel)
theorem yt54_2 : block (taylorOK (read b54) yv54) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 130 65 (by decide +kernel)
theorem yt54_3 : block (taylorOK (read b54) yv54) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 195 65 (by decide +kernel)
theorem yt54_4 : block (taylorOK (read b54) yv54) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 260 65 (by decide +kernel)
theorem yt54_5 : block (taylorOK (read b54) yv54) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 325 65 (by decide +kernel)
theorem yt54_6 : block (taylorOK (read b54) yv54) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 390 65 (by decide +kernel)
theorem yt54_7 : block (taylorOK (read b54) yv54) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 455 65 (by decide +kernel)
theorem yt54_8 : block (taylorOK (read b54) yv54) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 520 65 (by decide +kernel)
theorem yt54_9 : block (taylorOK (read b54) yv54) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 585 65 (by decide +kernel)
theorem yt54_10 : block (taylorOK (read b54) yv54) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 650 65 (by decide +kernel)
theorem yt54_11 : block (taylorOK (read b54) yv54) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 715 65 (by decide +kernel)
theorem yt54_12 : block (taylorOK (read b54) yv54) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 780 65 (by decide +kernel)
theorem yt54_13 : block (taylorOK (read b54) yv54) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 845 65 (by decide +kernel)
theorem yt54_14 : block (taylorOK (read b54) yv54) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 910 65 (by decide +kernel)
theorem yt54_15 : block (taylorOK (read b54) yv54) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b54 yv54 975 51 (by decide +kernel)
theorem yt54 : every (taylorOK (read b54) yv54) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt54_0 yt54_1 rfl rfl) yt54_2 rfl rfl) yt54_3 rfl rfl) yt54_4 rfl rfl) yt54_5 rfl rfl) yt54_6 rfl rfl) yt54_7 rfl rfl) yt54_8 rfl rfl) yt54_9 rfl rfl) yt54_10 rfl rfl) yt54_11 rfl rfl) yt54_12 rfl rfl) yt54_13 rfl rfl) yt54_14 rfl rfl) yt54_15 rfl rfl)
theorem yc54_0 : block (columnOK true (flip 54) yv54 ws angular54) 0 1 = true := by decide +kernel
theorem yc54_1 : block (columnOK true (flip 54) yv54 ws angular54) 1 1 = true := by decide +kernel
theorem yc54_2 : block (columnOK true (flip 54) yv54 ws angular54) 2 1 = true := by decide +kernel
theorem yc54_3 : block (columnOK true (flip 54) yv54 ws angular54) 3 1 = true := by decide +kernel
theorem yc54_4 : block (columnOK true (flip 54) yv54 ws angular54) 4 1 = true := by decide +kernel
theorem yc54_5 : block (columnOK true (flip 54) yv54 ws angular54) 5 1 = true := by decide +kernel
theorem yc54_6 : block (columnOK true (flip 54) yv54 ws angular54) 6 1 = true := by decide +kernel
theorem yc54_7 : block (columnOK true (flip 54) yv54 ws angular54) 7 1 = true := by decide +kernel
theorem yc54_8 : block (columnOK true (flip 54) yv54 ws angular54) 8 1 = true := by decide +kernel
theorem yc54_9 : block (columnOK true (flip 54) yv54 ws angular54) 9 1 = true := by decide +kernel
theorem yc54_10 : block (columnOK true (flip 54) yv54 ws angular54) 10 1 = true := by decide +kernel
theorem yc54_11 : block (columnOK true (flip 54) yv54 ws angular54) 11 1 = true := by decide +kernel
theorem yc54_12 : block (columnOK true (flip 54) yv54 ws angular54) 12 1 = true := by decide +kernel
theorem yc54_13 : block (columnOK true (flip 54) yv54 ws angular54) 13 1 = true := by decide +kernel
theorem yc54_14 : block (columnOK true (flip 54) yv54 ws angular54) 14 1 = true := by decide +kernel
theorem yc54_15 : block (columnOK true (flip 54) yv54 ws angular54) 15 1 = true := by decide +kernel
theorem yc54_16 : block (columnOK true (flip 54) yv54 ws angular54) 16 1 = true := by decide +kernel
theorem yc54_17 : block (columnOK true (flip 54) yv54 ws angular54) 17 1 = true := by decide +kernel
theorem yc54_18 : block (columnOK true (flip 54) yv54 ws angular54) 18 1 = true := by decide +kernel
theorem yc54_19 : block (columnOK true (flip 54) yv54 ws angular54) 19 1 = true := by decide +kernel
theorem yc54_20 : block (columnOK true (flip 54) yv54 ws angular54) 20 1 = true := by decide +kernel
theorem yc54_21 : block (columnOK true (flip 54) yv54 ws angular54) 21 1 = true := by decide +kernel
theorem yc54_22 : block (columnOK true (flip 54) yv54 ws angular54) 22 1 = true := by decide +kernel
theorem yc54_23 : block (columnOK true (flip 54) yv54 ws angular54) 23 1 = true := by decide +kernel
theorem yc54_24 : block (columnOK true (flip 54) yv54 ws angular54) 24 1 = true := by decide +kernel
theorem yc54_25 : block (columnOK true (flip 54) yv54 ws angular54) 25 1 = true := by decide +kernel
theorem yc54_26 : block (columnOK true (flip 54) yv54 ws angular54) 26 1 = true := by decide +kernel
theorem yc54_27 : block (columnOK true (flip 54) yv54 ws angular54) 27 1 = true := by decide +kernel
theorem yc54_28 : block (columnOK true (flip 54) yv54 ws angular54) 28 1 = true := by decide +kernel
theorem yc54_29 : block (columnOK true (flip 54) yv54 ws angular54) 29 1 = true := by decide +kernel
theorem yc54_30 : block (columnOK true (flip 54) yv54 ws angular54) 30 1 = true := by decide +kernel
theorem yc54_31 : block (columnOK true (flip 54) yv54 ws angular54) 31 1 = true := by decide +kernel
theorem yc54_32 : block (columnOK true (flip 54) yv54 ws angular54) 32 1 = true := by decide +kernel
theorem yc54_33 : block (columnOK true (flip 54) yv54 ws angular54) 33 1 = true := by decide +kernel
theorem yc54_34 : block (columnOK true (flip 54) yv54 ws angular54) 34 1 = true := by decide +kernel
theorem yc54_35 : block (columnOK true (flip 54) yv54 ws angular54) 35 1 = true := by decide +kernel
theorem yc54_36 : block (columnOK true (flip 54) yv54 ws angular54) 36 1 = true := by decide +kernel
theorem yc54_37 : block (columnOK true (flip 54) yv54 ws angular54) 37 1 = true := by decide +kernel
theorem yc54_38 : block (columnOK true (flip 54) yv54 ws angular54) 38 1 = true := by decide +kernel
theorem yc54_39 : block (columnOK true (flip 54) yv54 ws angular54) 39 1 = true := by decide +kernel
theorem yc54_40 : block (columnOK true (flip 54) yv54 ws angular54) 40 1 = true := by decide +kernel
theorem yc54_41 : block (columnOK true (flip 54) yv54 ws angular54) 41 1 = true := by decide +kernel
theorem yc54_42 : block (columnOK true (flip 54) yv54 ws angular54) 42 1 = true := by decide +kernel
theorem yc54_43 : block (columnOK true (flip 54) yv54 ws angular54) 43 1 = true := by decide +kernel
theorem yc54_44 : block (columnOK true (flip 54) yv54 ws angular54) 44 1 = true := by decide +kernel
theorem yc54_45 : block (columnOK true (flip 54) yv54 ws angular54) 45 1 = true := by decide +kernel
theorem yc54_46 : block (columnOK true (flip 54) yv54 ws angular54) 46 1 = true := by decide +kernel
theorem yc54_47 : block (columnOK true (flip 54) yv54 ws angular54) 47 1 = true := by decide +kernel
theorem yc54_48 : block (columnOK true (flip 54) yv54 ws angular54) 48 1 = true := by decide +kernel
theorem yc54_49 : block (columnOK true (flip 54) yv54 ws angular54) 49 1 = true := by decide +kernel
theorem yc54_50 : block (columnOK true (flip 54) yv54 ws angular54) 50 1 = true := by decide +kernel
theorem yc54_51 : block (columnOK true (flip 54) yv54 ws angular54) 51 1 = true := by decide +kernel
theorem yc54_52 : block (columnOK true (flip 54) yv54 ws angular54) 52 1 = true := by decide +kernel
theorem yc54_53 : block (columnOK true (flip 54) yv54 ws angular54) 53 1 = true := by decide +kernel
theorem yc54_54 : block (columnOK true (flip 54) yv54 ws angular54) 54 1 = true := by decide +kernel
theorem yc54_55 : block (columnOK true (flip 54) yv54 ws angular54) 55 1 = true := by decide +kernel
theorem yc54_56 : block (columnOK true (flip 54) yv54 ws angular54) 56 1 = true := by decide +kernel
theorem yc54_57 : block (columnOK true (flip 54) yv54 ws angular54) 57 1 = true := by decide +kernel
theorem yc54_58 : block (columnOK true (flip 54) yv54 ws angular54) 58 1 = true := by decide +kernel
theorem yc54_59 : block (columnOK true (flip 54) yv54 ws angular54) 59 1 = true := by decide +kernel
theorem yc54_60 : block (columnOK true (flip 54) yv54 ws angular54) 60 1 = true := by decide +kernel
theorem yc54 : every (columnOK true (flip 54) yv54 ws angular54) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc54_0 yc54_1 rfl rfl) yc54_2 rfl rfl) yc54_3 rfl rfl) yc54_4 rfl rfl) yc54_5 rfl rfl) yc54_6 rfl rfl) yc54_7 rfl rfl) yc54_8 rfl rfl) yc54_9 rfl rfl) yc54_10 rfl rfl) yc54_11 rfl rfl) yc54_12 rfl rfl) yc54_13 rfl rfl) yc54_14 rfl rfl) yc54_15 rfl rfl) yc54_16 rfl rfl) yc54_17 rfl rfl) yc54_18 rfl rfl) yc54_19 rfl rfl) yc54_20 rfl rfl) yc54_21 rfl rfl) yc54_22 rfl rfl) yc54_23 rfl rfl) yc54_24 rfl rfl) yc54_25 rfl rfl) yc54_26 rfl rfl) yc54_27 rfl rfl) yc54_28 rfl rfl) yc54_29 rfl rfl) yc54_30 rfl rfl) yc54_31 rfl rfl) yc54_32 rfl rfl) yc54_33 rfl rfl) yc54_34 rfl rfl) yc54_35 rfl rfl) yc54_36 rfl rfl) yc54_37 rfl rfl) yc54_38 rfl rfl) yc54_39 rfl rfl) yc54_40 rfl rfl) yc54_41 rfl rfl) yc54_42 rfl rfl) yc54_43 rfl rfl) yc54_44 rfl rfl) yc54_45 rfl rfl) yc54_46 rfl rfl) yc54_47 rfl rfl) yc54_48 rfl rfl) yc54_49 rfl rfl) yc54_50 rfl rfl) yc54_51 rfl rfl) yc54_52 rfl rfl) yc54_53 rfl rfl) yc54_54 rfl rfl) yc54_55 rfl rfl) yc54_56 rfl rfl) yc54_57 rfl rfl) yc54_58 rfl rfl) yc54_59 rfl rfl) yc54_60 rfl rfl)
theorem yl54 : link 1026 true (flip 54) (read b54) yv54 ws angular54 = true :=
  linkFull yt54 yc54 (by decide +kernel)
theorem mid54 : intermediateOK angular54 = true := by decide +kernel
theorem yc151_0 : block (columnOK true (flip 151) yv54 ws angular151) 0 1 = true := by decide +kernel
theorem yc151_1 : block (columnOK true (flip 151) yv54 ws angular151) 1 1 = true := by decide +kernel
theorem yc151_2 : block (columnOK true (flip 151) yv54 ws angular151) 2 1 = true := by decide +kernel
theorem yc151_3 : block (columnOK true (flip 151) yv54 ws angular151) 3 1 = true := by decide +kernel
theorem yc151_4 : block (columnOK true (flip 151) yv54 ws angular151) 4 1 = true := by decide +kernel
theorem yc151_5 : block (columnOK true (flip 151) yv54 ws angular151) 5 1 = true := by decide +kernel
theorem yc151_6 : block (columnOK true (flip 151) yv54 ws angular151) 6 1 = true := by decide +kernel
theorem yc151_7 : block (columnOK true (flip 151) yv54 ws angular151) 7 1 = true := by decide +kernel
theorem yc151_8 : block (columnOK true (flip 151) yv54 ws angular151) 8 1 = true := by decide +kernel
theorem yc151_9 : block (columnOK true (flip 151) yv54 ws angular151) 9 1 = true := by decide +kernel
theorem yc151_10 : block (columnOK true (flip 151) yv54 ws angular151) 10 1 = true := by decide +kernel
theorem yc151_11 : block (columnOK true (flip 151) yv54 ws angular151) 11 1 = true := by decide +kernel
theorem yc151_12 : block (columnOK true (flip 151) yv54 ws angular151) 12 1 = true := by decide +kernel
theorem yc151_13 : block (columnOK true (flip 151) yv54 ws angular151) 13 1 = true := by decide +kernel
theorem yc151_14 : block (columnOK true (flip 151) yv54 ws angular151) 14 1 = true := by decide +kernel
theorem yc151_15 : block (columnOK true (flip 151) yv54 ws angular151) 15 1 = true := by decide +kernel
theorem yc151_16 : block (columnOK true (flip 151) yv54 ws angular151) 16 1 = true := by decide +kernel
theorem yc151_17 : block (columnOK true (flip 151) yv54 ws angular151) 17 1 = true := by decide +kernel
theorem yc151_18 : block (columnOK true (flip 151) yv54 ws angular151) 18 1 = true := by decide +kernel
theorem yc151_19 : block (columnOK true (flip 151) yv54 ws angular151) 19 1 = true := by decide +kernel
theorem yc151_20 : block (columnOK true (flip 151) yv54 ws angular151) 20 1 = true := by decide +kernel
theorem yc151_21 : block (columnOK true (flip 151) yv54 ws angular151) 21 1 = true := by decide +kernel
theorem yc151_22 : block (columnOK true (flip 151) yv54 ws angular151) 22 1 = true := by decide +kernel
theorem yc151_23 : block (columnOK true (flip 151) yv54 ws angular151) 23 1 = true := by decide +kernel
theorem yc151_24 : block (columnOK true (flip 151) yv54 ws angular151) 24 1 = true := by decide +kernel
theorem yc151_25 : block (columnOK true (flip 151) yv54 ws angular151) 25 1 = true := by decide +kernel
theorem yc151_26 : block (columnOK true (flip 151) yv54 ws angular151) 26 1 = true := by decide +kernel
theorem yc151_27 : block (columnOK true (flip 151) yv54 ws angular151) 27 1 = true := by decide +kernel
theorem yc151_28 : block (columnOK true (flip 151) yv54 ws angular151) 28 1 = true := by decide +kernel
theorem yc151_29 : block (columnOK true (flip 151) yv54 ws angular151) 29 1 = true := by decide +kernel
theorem yc151_30 : block (columnOK true (flip 151) yv54 ws angular151) 30 1 = true := by decide +kernel
theorem yc151_31 : block (columnOK true (flip 151) yv54 ws angular151) 31 1 = true := by decide +kernel
theorem yc151_32 : block (columnOK true (flip 151) yv54 ws angular151) 32 1 = true := by decide +kernel
theorem yc151_33 : block (columnOK true (flip 151) yv54 ws angular151) 33 1 = true := by decide +kernel
theorem yc151_34 : block (columnOK true (flip 151) yv54 ws angular151) 34 1 = true := by decide +kernel
theorem yc151_35 : block (columnOK true (flip 151) yv54 ws angular151) 35 1 = true := by decide +kernel
theorem yc151_36 : block (columnOK true (flip 151) yv54 ws angular151) 36 1 = true := by decide +kernel
theorem yc151_37 : block (columnOK true (flip 151) yv54 ws angular151) 37 1 = true := by decide +kernel
theorem yc151_38 : block (columnOK true (flip 151) yv54 ws angular151) 38 1 = true := by decide +kernel
theorem yc151_39 : block (columnOK true (flip 151) yv54 ws angular151) 39 1 = true := by decide +kernel
theorem yc151_40 : block (columnOK true (flip 151) yv54 ws angular151) 40 1 = true := by decide +kernel
theorem yc151_41 : block (columnOK true (flip 151) yv54 ws angular151) 41 1 = true := by decide +kernel
theorem yc151_42 : block (columnOK true (flip 151) yv54 ws angular151) 42 1 = true := by decide +kernel
theorem yc151_43 : block (columnOK true (flip 151) yv54 ws angular151) 43 1 = true := by decide +kernel
theorem yc151_44 : block (columnOK true (flip 151) yv54 ws angular151) 44 1 = true := by decide +kernel
theorem yc151_45 : block (columnOK true (flip 151) yv54 ws angular151) 45 1 = true := by decide +kernel
theorem yc151_46 : block (columnOK true (flip 151) yv54 ws angular151) 46 1 = true := by decide +kernel
theorem yc151_47 : block (columnOK true (flip 151) yv54 ws angular151) 47 1 = true := by decide +kernel
theorem yc151_48 : block (columnOK true (flip 151) yv54 ws angular151) 48 1 = true := by decide +kernel
theorem yc151_49 : block (columnOK true (flip 151) yv54 ws angular151) 49 1 = true := by decide +kernel
theorem yc151_50 : block (columnOK true (flip 151) yv54 ws angular151) 50 1 = true := by decide +kernel
theorem yc151_51 : block (columnOK true (flip 151) yv54 ws angular151) 51 1 = true := by decide +kernel
theorem yc151_52 : block (columnOK true (flip 151) yv54 ws angular151) 52 1 = true := by decide +kernel
theorem yc151_53 : block (columnOK true (flip 151) yv54 ws angular151) 53 1 = true := by decide +kernel
theorem yc151_54 : block (columnOK true (flip 151) yv54 ws angular151) 54 1 = true := by decide +kernel
theorem yc151_55 : block (columnOK true (flip 151) yv54 ws angular151) 55 1 = true := by decide +kernel
theorem yc151_56 : block (columnOK true (flip 151) yv54 ws angular151) 56 1 = true := by decide +kernel
theorem yc151_57 : block (columnOK true (flip 151) yv54 ws angular151) 57 1 = true := by decide +kernel
theorem yc151_58 : block (columnOK true (flip 151) yv54 ws angular151) 58 1 = true := by decide +kernel
theorem yc151_59 : block (columnOK true (flip 151) yv54 ws angular151) 59 1 = true := by decide +kernel
theorem yc151_60 : block (columnOK true (flip 151) yv54 ws angular151) 60 1 = true := by decide +kernel
theorem yc151 : every (columnOK true (flip 151) yv54 ws angular151) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc151_0 yc151_1 rfl rfl) yc151_2 rfl rfl) yc151_3 rfl rfl) yc151_4 rfl rfl) yc151_5 rfl rfl) yc151_6 rfl rfl) yc151_7 rfl rfl) yc151_8 rfl rfl) yc151_9 rfl rfl) yc151_10 rfl rfl) yc151_11 rfl rfl) yc151_12 rfl rfl) yc151_13 rfl rfl) yc151_14 rfl rfl) yc151_15 rfl rfl) yc151_16 rfl rfl) yc151_17 rfl rfl) yc151_18 rfl rfl) yc151_19 rfl rfl) yc151_20 rfl rfl) yc151_21 rfl rfl) yc151_22 rfl rfl) yc151_23 rfl rfl) yc151_24 rfl rfl) yc151_25 rfl rfl) yc151_26 rfl rfl) yc151_27 rfl rfl) yc151_28 rfl rfl) yc151_29 rfl rfl) yc151_30 rfl rfl) yc151_31 rfl rfl) yc151_32 rfl rfl) yc151_33 rfl rfl) yc151_34 rfl rfl) yc151_35 rfl rfl) yc151_36 rfl rfl) yc151_37 rfl rfl) yc151_38 rfl rfl) yc151_39 rfl rfl) yc151_40 rfl rfl) yc151_41 rfl rfl) yc151_42 rfl rfl) yc151_43 rfl rfl) yc151_44 rfl rfl) yc151_45 rfl rfl) yc151_46 rfl rfl) yc151_47 rfl rfl) yc151_48 rfl rfl) yc151_49 rfl rfl) yc151_50 rfl rfl) yc151_51 rfl rfl) yc151_52 rfl rfl) yc151_53 rfl rfl) yc151_54 rfl rfl) yc151_55 rfl rfl) yc151_56 rfl rfl) yc151_57 rfl rfl) yc151_58 rfl rfl) yc151_59 rfl rfl) yc151_60 rfl rfl)
theorem yl151 : link 1026 true (flip 151) (read b54) yv54 ws angular151 = true :=
  linkFull yt54 yc151 (by decide +kernel)
theorem mid151 : intermediateOK angular151 = true := by decide +kernel
