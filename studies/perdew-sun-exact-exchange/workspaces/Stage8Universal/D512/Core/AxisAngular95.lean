import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a95 : Data := yReal 95
def b95 : Data := yImag 95
theorem yr95_0 : block (angChecks 95 a95 b95) 0 34 = true := angBlock_to_block 95 a95 b95 0 34 (by decide +kernel)
theorem yr95_1 : block (angChecks 95 a95 b95) 34 34 = true := angBlock_to_block 95 a95 b95 34 34 (by decide +kernel)
theorem yr95_2 : block (angChecks 95 a95 b95) 68 34 = true := angBlock_to_block 95 a95 b95 68 34 (by decide +kernel)
theorem yr95_3 : block (angChecks 95 a95 b95) 102 34 = true := angBlock_to_block 95 a95 b95 102 34 (by decide +kernel)
theorem yr95_4 : block (angChecks 95 a95 b95) 136 34 = true := angBlock_to_block 95 a95 b95 136 34 (by decide +kernel)
theorem yr95_5 : block (angChecks 95 a95 b95) 170 34 = true := angBlock_to_block 95 a95 b95 170 34 (by decide +kernel)
theorem yr95_6 : block (angChecks 95 a95 b95) 204 34 = true := angBlock_to_block 95 a95 b95 204 34 (by decide +kernel)
theorem yr95_7 : block (angChecks 95 a95 b95) 238 34 = true := angBlock_to_block 95 a95 b95 238 34 (by decide +kernel)
theorem yr95_8 : block (angChecks 95 a95 b95) 272 34 = true := angBlock_to_block 95 a95 b95 272 34 (by decide +kernel)
theorem yr95_9 : block (angChecks 95 a95 b95) 306 34 = true := angBlock_to_block 95 a95 b95 306 34 (by decide +kernel)
theorem yr95_10 : block (angChecks 95 a95 b95) 340 34 = true := angBlock_to_block 95 a95 b95 340 34 (by decide +kernel)
theorem yr95_11 : block (angChecks 95 a95 b95) 374 34 = true := angBlock_to_block 95 a95 b95 374 34 (by decide +kernel)
theorem yr95_12 : block (angChecks 95 a95 b95) 408 34 = true := angBlock_to_block 95 a95 b95 408 34 (by decide +kernel)
theorem yr95_13 : block (angChecks 95 a95 b95) 442 34 = true := angBlock_to_block 95 a95 b95 442 34 (by decide +kernel)
theorem yr95_14 : block (angChecks 95 a95 b95) 476 34 = true := angBlock_to_block 95 a95 b95 476 34 (by decide +kernel)
theorem yr95_15 : block (angChecks 95 a95 b95) 510 34 = true := angBlock_to_block 95 a95 b95 510 34 (by decide +kernel)
theorem yr95_16 : block (angChecks 95 a95 b95) 544 34 = true := angBlock_to_block 95 a95 b95 544 34 (by decide +kernel)
theorem yr95_17 : block (angChecks 95 a95 b95) 578 34 = true := angBlock_to_block 95 a95 b95 578 34 (by decide +kernel)
theorem yr95_18 : block (angChecks 95 a95 b95) 612 34 = true := angBlock_to_block 95 a95 b95 612 34 (by decide +kernel)
theorem yr95_19 : block (angChecks 95 a95 b95) 646 34 = true := angBlock_to_block 95 a95 b95 646 34 (by decide +kernel)
theorem yr95_20 : block (angChecks 95 a95 b95) 680 34 = true := angBlock_to_block 95 a95 b95 680 34 (by decide +kernel)
theorem yr95_21 : block (angChecks 95 a95 b95) 714 34 = true := angBlock_to_block 95 a95 b95 714 34 (by decide +kernel)
theorem yr95_22 : block (angChecks 95 a95 b95) 748 34 = true := angBlock_to_block 95 a95 b95 748 34 (by decide +kernel)
theorem yr95_23 : block (angChecks 95 a95 b95) 782 34 = true := angBlock_to_block 95 a95 b95 782 34 (by decide +kernel)
theorem yr95_24 : block (angChecks 95 a95 b95) 816 34 = true := angBlock_to_block 95 a95 b95 816 34 (by decide +kernel)
theorem yr95_25 : block (angChecks 95 a95 b95) 850 34 = true := angBlock_to_block 95 a95 b95 850 34 (by decide +kernel)
theorem yr95_26 : block (angChecks 95 a95 b95) 884 34 = true := angBlock_to_block 95 a95 b95 884 34 (by decide +kernel)
theorem yr95_27 : block (angChecks 95 a95 b95) 918 34 = true := angBlock_to_block 95 a95 b95 918 34 (by decide +kernel)
theorem yr95_28 : block (angChecks 95 a95 b95) 952 34 = true := angBlock_to_block 95 a95 b95 952 34 (by decide +kernel)
theorem yr95_29 : block (angChecks 95 a95 b95) 986 34 = true := angBlock_to_block 95 a95 b95 986 34 (by decide +kernel)
theorem yr95_30 : block (angChecks 95 a95 b95) 1020 6 = true := angBlock_to_block 95 a95 b95 1020 6 (by decide +kernel)
theorem yr95 : angularOK (ycell 95) (read a95) (read b95) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr95_0 yr95_1 rfl rfl) yr95_2 rfl rfl) yr95_3 rfl rfl) yr95_4 rfl rfl) yr95_5 rfl rfl) yr95_6 rfl rfl) yr95_7 rfl rfl) yr95_8 rfl rfl) yr95_9 rfl rfl) yr95_10 rfl rfl) yr95_11 rfl rfl) yr95_12 rfl rfl) yr95_13 rfl rfl) yr95_14 rfl rfl) yr95_15 rfl rfl) yr95_16 rfl rfl) yr95_17 rfl rfl) yr95_18 rfl rfl) yr95_19 rfl rfl) yr95_20 rfl rfl) yr95_21 rfl rfl) yr95_22 rfl rfl) yr95_23 rfl rfl) yr95_24 rfl rfl) yr95_25 rfl rfl) yr95_26 rfl rfl) yr95_27 rfl rfl) yr95_28 rfl rfl) yr95_29 rfl rfl) yr95_30 rfl rfl) (by decide +kernel)

def yv95 : PackedRows := yPacked 95
theorem yt95_0 : block (taylorOK (read b95) yv95) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 0 65 (by decide +kernel)
theorem yt95_1 : block (taylorOK (read b95) yv95) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 65 65 (by decide +kernel)
theorem yt95_2 : block (taylorOK (read b95) yv95) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 130 65 (by decide +kernel)
theorem yt95_3 : block (taylorOK (read b95) yv95) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 195 65 (by decide +kernel)
theorem yt95_4 : block (taylorOK (read b95) yv95) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 260 65 (by decide +kernel)
theorem yt95_5 : block (taylorOK (read b95) yv95) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 325 65 (by decide +kernel)
theorem yt95_6 : block (taylorOK (read b95) yv95) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 390 65 (by decide +kernel)
theorem yt95_7 : block (taylorOK (read b95) yv95) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 455 65 (by decide +kernel)
theorem yt95_8 : block (taylorOK (read b95) yv95) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 520 65 (by decide +kernel)
theorem yt95_9 : block (taylorOK (read b95) yv95) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 585 65 (by decide +kernel)
theorem yt95_10 : block (taylorOK (read b95) yv95) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 650 65 (by decide +kernel)
theorem yt95_11 : block (taylorOK (read b95) yv95) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 715 65 (by decide +kernel)
theorem yt95_12 : block (taylorOK (read b95) yv95) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 780 65 (by decide +kernel)
theorem yt95_13 : block (taylorOK (read b95) yv95) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 845 65 (by decide +kernel)
theorem yt95_14 : block (taylorOK (read b95) yv95) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 910 65 (by decide +kernel)
theorem yt95_15 : block (taylorOK (read b95) yv95) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b95 yv95 975 51 (by decide +kernel)
theorem yt95 : every (taylorOK (read b95) yv95) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt95_0 yt95_1 rfl rfl) yt95_2 rfl rfl) yt95_3 rfl rfl) yt95_4 rfl rfl) yt95_5 rfl rfl) yt95_6 rfl rfl) yt95_7 rfl rfl) yt95_8 rfl rfl) yt95_9 rfl rfl) yt95_10 rfl rfl) yt95_11 rfl rfl) yt95_12 rfl rfl) yt95_13 rfl rfl) yt95_14 rfl rfl) yt95_15 rfl rfl)
theorem yc95_0 : block (columnOK true (flip 95) yv95 ws angular95) 0 1 = true := by decide +kernel
theorem yc95_1 : block (columnOK true (flip 95) yv95 ws angular95) 1 1 = true := by decide +kernel
theorem yc95_2 : block (columnOK true (flip 95) yv95 ws angular95) 2 1 = true := by decide +kernel
theorem yc95_3 : block (columnOK true (flip 95) yv95 ws angular95) 3 1 = true := by decide +kernel
theorem yc95_4 : block (columnOK true (flip 95) yv95 ws angular95) 4 1 = true := by decide +kernel
theorem yc95_5 : block (columnOK true (flip 95) yv95 ws angular95) 5 1 = true := by decide +kernel
theorem yc95_6 : block (columnOK true (flip 95) yv95 ws angular95) 6 1 = true := by decide +kernel
theorem yc95_7 : block (columnOK true (flip 95) yv95 ws angular95) 7 1 = true := by decide +kernel
theorem yc95_8 : block (columnOK true (flip 95) yv95 ws angular95) 8 1 = true := by decide +kernel
theorem yc95_9 : block (columnOK true (flip 95) yv95 ws angular95) 9 1 = true := by decide +kernel
theorem yc95_10 : block (columnOK true (flip 95) yv95 ws angular95) 10 1 = true := by decide +kernel
theorem yc95_11 : block (columnOK true (flip 95) yv95 ws angular95) 11 1 = true := by decide +kernel
theorem yc95_12 : block (columnOK true (flip 95) yv95 ws angular95) 12 1 = true := by decide +kernel
theorem yc95_13 : block (columnOK true (flip 95) yv95 ws angular95) 13 1 = true := by decide +kernel
theorem yc95_14 : block (columnOK true (flip 95) yv95 ws angular95) 14 1 = true := by decide +kernel
theorem yc95_15 : block (columnOK true (flip 95) yv95 ws angular95) 15 1 = true := by decide +kernel
theorem yc95_16 : block (columnOK true (flip 95) yv95 ws angular95) 16 1 = true := by decide +kernel
theorem yc95_17 : block (columnOK true (flip 95) yv95 ws angular95) 17 1 = true := by decide +kernel
theorem yc95_18 : block (columnOK true (flip 95) yv95 ws angular95) 18 1 = true := by decide +kernel
theorem yc95_19 : block (columnOK true (flip 95) yv95 ws angular95) 19 1 = true := by decide +kernel
theorem yc95_20 : block (columnOK true (flip 95) yv95 ws angular95) 20 1 = true := by decide +kernel
theorem yc95_21 : block (columnOK true (flip 95) yv95 ws angular95) 21 1 = true := by decide +kernel
theorem yc95_22 : block (columnOK true (flip 95) yv95 ws angular95) 22 1 = true := by decide +kernel
theorem yc95_23 : block (columnOK true (flip 95) yv95 ws angular95) 23 1 = true := by decide +kernel
theorem yc95_24 : block (columnOK true (flip 95) yv95 ws angular95) 24 1 = true := by decide +kernel
theorem yc95_25 : block (columnOK true (flip 95) yv95 ws angular95) 25 1 = true := by decide +kernel
theorem yc95_26 : block (columnOK true (flip 95) yv95 ws angular95) 26 1 = true := by decide +kernel
theorem yc95_27 : block (columnOK true (flip 95) yv95 ws angular95) 27 1 = true := by decide +kernel
theorem yc95_28 : block (columnOK true (flip 95) yv95 ws angular95) 28 1 = true := by decide +kernel
theorem yc95_29 : block (columnOK true (flip 95) yv95 ws angular95) 29 1 = true := by decide +kernel
theorem yc95_30 : block (columnOK true (flip 95) yv95 ws angular95) 30 1 = true := by decide +kernel
theorem yc95_31 : block (columnOK true (flip 95) yv95 ws angular95) 31 1 = true := by decide +kernel
theorem yc95_32 : block (columnOK true (flip 95) yv95 ws angular95) 32 1 = true := by decide +kernel
theorem yc95_33 : block (columnOK true (flip 95) yv95 ws angular95) 33 1 = true := by decide +kernel
theorem yc95_34 : block (columnOK true (flip 95) yv95 ws angular95) 34 1 = true := by decide +kernel
theorem yc95_35 : block (columnOK true (flip 95) yv95 ws angular95) 35 1 = true := by decide +kernel
theorem yc95_36 : block (columnOK true (flip 95) yv95 ws angular95) 36 1 = true := by decide +kernel
theorem yc95_37 : block (columnOK true (flip 95) yv95 ws angular95) 37 1 = true := by decide +kernel
theorem yc95_38 : block (columnOK true (flip 95) yv95 ws angular95) 38 1 = true := by decide +kernel
theorem yc95_39 : block (columnOK true (flip 95) yv95 ws angular95) 39 1 = true := by decide +kernel
theorem yc95_40 : block (columnOK true (flip 95) yv95 ws angular95) 40 1 = true := by decide +kernel
theorem yc95_41 : block (columnOK true (flip 95) yv95 ws angular95) 41 1 = true := by decide +kernel
theorem yc95_42 : block (columnOK true (flip 95) yv95 ws angular95) 42 1 = true := by decide +kernel
theorem yc95_43 : block (columnOK true (flip 95) yv95 ws angular95) 43 1 = true := by decide +kernel
theorem yc95_44 : block (columnOK true (flip 95) yv95 ws angular95) 44 1 = true := by decide +kernel
theorem yc95_45 : block (columnOK true (flip 95) yv95 ws angular95) 45 1 = true := by decide +kernel
theorem yc95_46 : block (columnOK true (flip 95) yv95 ws angular95) 46 1 = true := by decide +kernel
theorem yc95_47 : block (columnOK true (flip 95) yv95 ws angular95) 47 1 = true := by decide +kernel
theorem yc95_48 : block (columnOK true (flip 95) yv95 ws angular95) 48 1 = true := by decide +kernel
theorem yc95_49 : block (columnOK true (flip 95) yv95 ws angular95) 49 1 = true := by decide +kernel
theorem yc95_50 : block (columnOK true (flip 95) yv95 ws angular95) 50 1 = true := by decide +kernel
theorem yc95_51 : block (columnOK true (flip 95) yv95 ws angular95) 51 1 = true := by decide +kernel
theorem yc95_52 : block (columnOK true (flip 95) yv95 ws angular95) 52 1 = true := by decide +kernel
theorem yc95_53 : block (columnOK true (flip 95) yv95 ws angular95) 53 1 = true := by decide +kernel
theorem yc95_54 : block (columnOK true (flip 95) yv95 ws angular95) 54 1 = true := by decide +kernel
theorem yc95_55 : block (columnOK true (flip 95) yv95 ws angular95) 55 1 = true := by decide +kernel
theorem yc95_56 : block (columnOK true (flip 95) yv95 ws angular95) 56 1 = true := by decide +kernel
theorem yc95_57 : block (columnOK true (flip 95) yv95 ws angular95) 57 1 = true := by decide +kernel
theorem yc95_58 : block (columnOK true (flip 95) yv95 ws angular95) 58 1 = true := by decide +kernel
theorem yc95_59 : block (columnOK true (flip 95) yv95 ws angular95) 59 1 = true := by decide +kernel
theorem yc95_60 : block (columnOK true (flip 95) yv95 ws angular95) 60 1 = true := by decide +kernel
theorem yc95 : every (columnOK true (flip 95) yv95 ws angular95) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc95_0 yc95_1 rfl rfl) yc95_2 rfl rfl) yc95_3 rfl rfl) yc95_4 rfl rfl) yc95_5 rfl rfl) yc95_6 rfl rfl) yc95_7 rfl rfl) yc95_8 rfl rfl) yc95_9 rfl rfl) yc95_10 rfl rfl) yc95_11 rfl rfl) yc95_12 rfl rfl) yc95_13 rfl rfl) yc95_14 rfl rfl) yc95_15 rfl rfl) yc95_16 rfl rfl) yc95_17 rfl rfl) yc95_18 rfl rfl) yc95_19 rfl rfl) yc95_20 rfl rfl) yc95_21 rfl rfl) yc95_22 rfl rfl) yc95_23 rfl rfl) yc95_24 rfl rfl) yc95_25 rfl rfl) yc95_26 rfl rfl) yc95_27 rfl rfl) yc95_28 rfl rfl) yc95_29 rfl rfl) yc95_30 rfl rfl) yc95_31 rfl rfl) yc95_32 rfl rfl) yc95_33 rfl rfl) yc95_34 rfl rfl) yc95_35 rfl rfl) yc95_36 rfl rfl) yc95_37 rfl rfl) yc95_38 rfl rfl) yc95_39 rfl rfl) yc95_40 rfl rfl) yc95_41 rfl rfl) yc95_42 rfl rfl) yc95_43 rfl rfl) yc95_44 rfl rfl) yc95_45 rfl rfl) yc95_46 rfl rfl) yc95_47 rfl rfl) yc95_48 rfl rfl) yc95_49 rfl rfl) yc95_50 rfl rfl) yc95_51 rfl rfl) yc95_52 rfl rfl) yc95_53 rfl rfl) yc95_54 rfl rfl) yc95_55 rfl rfl) yc95_56 rfl rfl) yc95_57 rfl rfl) yc95_58 rfl rfl) yc95_59 rfl rfl) yc95_60 rfl rfl)
theorem yl95 : link 1026 true (flip 95) (read b95) yv95 ws angular95 = true :=
  linkFull yt95 yc95 (by decide +kernel)
theorem mid95 : intermediateOK angular95 = true := by decide +kernel
theorem yc192_0 : block (columnOK true (flip 192) yv95 ws angular192) 0 1 = true := by decide +kernel
theorem yc192_1 : block (columnOK true (flip 192) yv95 ws angular192) 1 1 = true := by decide +kernel
theorem yc192_2 : block (columnOK true (flip 192) yv95 ws angular192) 2 1 = true := by decide +kernel
theorem yc192_3 : block (columnOK true (flip 192) yv95 ws angular192) 3 1 = true := by decide +kernel
theorem yc192_4 : block (columnOK true (flip 192) yv95 ws angular192) 4 1 = true := by decide +kernel
theorem yc192_5 : block (columnOK true (flip 192) yv95 ws angular192) 5 1 = true := by decide +kernel
theorem yc192_6 : block (columnOK true (flip 192) yv95 ws angular192) 6 1 = true := by decide +kernel
theorem yc192_7 : block (columnOK true (flip 192) yv95 ws angular192) 7 1 = true := by decide +kernel
theorem yc192_8 : block (columnOK true (flip 192) yv95 ws angular192) 8 1 = true := by decide +kernel
theorem yc192_9 : block (columnOK true (flip 192) yv95 ws angular192) 9 1 = true := by decide +kernel
theorem yc192_10 : block (columnOK true (flip 192) yv95 ws angular192) 10 1 = true := by decide +kernel
theorem yc192_11 : block (columnOK true (flip 192) yv95 ws angular192) 11 1 = true := by decide +kernel
theorem yc192_12 : block (columnOK true (flip 192) yv95 ws angular192) 12 1 = true := by decide +kernel
theorem yc192_13 : block (columnOK true (flip 192) yv95 ws angular192) 13 1 = true := by decide +kernel
theorem yc192_14 : block (columnOK true (flip 192) yv95 ws angular192) 14 1 = true := by decide +kernel
theorem yc192_15 : block (columnOK true (flip 192) yv95 ws angular192) 15 1 = true := by decide +kernel
theorem yc192_16 : block (columnOK true (flip 192) yv95 ws angular192) 16 1 = true := by decide +kernel
theorem yc192_17 : block (columnOK true (flip 192) yv95 ws angular192) 17 1 = true := by decide +kernel
theorem yc192_18 : block (columnOK true (flip 192) yv95 ws angular192) 18 1 = true := by decide +kernel
theorem yc192_19 : block (columnOK true (flip 192) yv95 ws angular192) 19 1 = true := by decide +kernel
theorem yc192_20 : block (columnOK true (flip 192) yv95 ws angular192) 20 1 = true := by decide +kernel
theorem yc192_21 : block (columnOK true (flip 192) yv95 ws angular192) 21 1 = true := by decide +kernel
theorem yc192_22 : block (columnOK true (flip 192) yv95 ws angular192) 22 1 = true := by decide +kernel
theorem yc192_23 : block (columnOK true (flip 192) yv95 ws angular192) 23 1 = true := by decide +kernel
theorem yc192_24 : block (columnOK true (flip 192) yv95 ws angular192) 24 1 = true := by decide +kernel
theorem yc192_25 : block (columnOK true (flip 192) yv95 ws angular192) 25 1 = true := by decide +kernel
theorem yc192_26 : block (columnOK true (flip 192) yv95 ws angular192) 26 1 = true := by decide +kernel
theorem yc192_27 : block (columnOK true (flip 192) yv95 ws angular192) 27 1 = true := by decide +kernel
theorem yc192_28 : block (columnOK true (flip 192) yv95 ws angular192) 28 1 = true := by decide +kernel
theorem yc192_29 : block (columnOK true (flip 192) yv95 ws angular192) 29 1 = true := by decide +kernel
theorem yc192_30 : block (columnOK true (flip 192) yv95 ws angular192) 30 1 = true := by decide +kernel
theorem yc192_31 : block (columnOK true (flip 192) yv95 ws angular192) 31 1 = true := by decide +kernel
theorem yc192_32 : block (columnOK true (flip 192) yv95 ws angular192) 32 1 = true := by decide +kernel
theorem yc192_33 : block (columnOK true (flip 192) yv95 ws angular192) 33 1 = true := by decide +kernel
theorem yc192_34 : block (columnOK true (flip 192) yv95 ws angular192) 34 1 = true := by decide +kernel
theorem yc192_35 : block (columnOK true (flip 192) yv95 ws angular192) 35 1 = true := by decide +kernel
theorem yc192_36 : block (columnOK true (flip 192) yv95 ws angular192) 36 1 = true := by decide +kernel
theorem yc192_37 : block (columnOK true (flip 192) yv95 ws angular192) 37 1 = true := by decide +kernel
theorem yc192_38 : block (columnOK true (flip 192) yv95 ws angular192) 38 1 = true := by decide +kernel
theorem yc192_39 : block (columnOK true (flip 192) yv95 ws angular192) 39 1 = true := by decide +kernel
theorem yc192_40 : block (columnOK true (flip 192) yv95 ws angular192) 40 1 = true := by decide +kernel
theorem yc192_41 : block (columnOK true (flip 192) yv95 ws angular192) 41 1 = true := by decide +kernel
theorem yc192_42 : block (columnOK true (flip 192) yv95 ws angular192) 42 1 = true := by decide +kernel
theorem yc192_43 : block (columnOK true (flip 192) yv95 ws angular192) 43 1 = true := by decide +kernel
theorem yc192_44 : block (columnOK true (flip 192) yv95 ws angular192) 44 1 = true := by decide +kernel
theorem yc192_45 : block (columnOK true (flip 192) yv95 ws angular192) 45 1 = true := by decide +kernel
theorem yc192_46 : block (columnOK true (flip 192) yv95 ws angular192) 46 1 = true := by decide +kernel
theorem yc192_47 : block (columnOK true (flip 192) yv95 ws angular192) 47 1 = true := by decide +kernel
theorem yc192_48 : block (columnOK true (flip 192) yv95 ws angular192) 48 1 = true := by decide +kernel
theorem yc192_49 : block (columnOK true (flip 192) yv95 ws angular192) 49 1 = true := by decide +kernel
theorem yc192_50 : block (columnOK true (flip 192) yv95 ws angular192) 50 1 = true := by decide +kernel
theorem yc192_51 : block (columnOK true (flip 192) yv95 ws angular192) 51 1 = true := by decide +kernel
theorem yc192_52 : block (columnOK true (flip 192) yv95 ws angular192) 52 1 = true := by decide +kernel
theorem yc192_53 : block (columnOK true (flip 192) yv95 ws angular192) 53 1 = true := by decide +kernel
theorem yc192_54 : block (columnOK true (flip 192) yv95 ws angular192) 54 1 = true := by decide +kernel
theorem yc192_55 : block (columnOK true (flip 192) yv95 ws angular192) 55 1 = true := by decide +kernel
theorem yc192_56 : block (columnOK true (flip 192) yv95 ws angular192) 56 1 = true := by decide +kernel
theorem yc192_57 : block (columnOK true (flip 192) yv95 ws angular192) 57 1 = true := by decide +kernel
theorem yc192_58 : block (columnOK true (flip 192) yv95 ws angular192) 58 1 = true := by decide +kernel
theorem yc192_59 : block (columnOK true (flip 192) yv95 ws angular192) 59 1 = true := by decide +kernel
theorem yc192_60 : block (columnOK true (flip 192) yv95 ws angular192) 60 1 = true := by decide +kernel
theorem yc192 : every (columnOK true (flip 192) yv95 ws angular192) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc192_0 yc192_1 rfl rfl) yc192_2 rfl rfl) yc192_3 rfl rfl) yc192_4 rfl rfl) yc192_5 rfl rfl) yc192_6 rfl rfl) yc192_7 rfl rfl) yc192_8 rfl rfl) yc192_9 rfl rfl) yc192_10 rfl rfl) yc192_11 rfl rfl) yc192_12 rfl rfl) yc192_13 rfl rfl) yc192_14 rfl rfl) yc192_15 rfl rfl) yc192_16 rfl rfl) yc192_17 rfl rfl) yc192_18 rfl rfl) yc192_19 rfl rfl) yc192_20 rfl rfl) yc192_21 rfl rfl) yc192_22 rfl rfl) yc192_23 rfl rfl) yc192_24 rfl rfl) yc192_25 rfl rfl) yc192_26 rfl rfl) yc192_27 rfl rfl) yc192_28 rfl rfl) yc192_29 rfl rfl) yc192_30 rfl rfl) yc192_31 rfl rfl) yc192_32 rfl rfl) yc192_33 rfl rfl) yc192_34 rfl rfl) yc192_35 rfl rfl) yc192_36 rfl rfl) yc192_37 rfl rfl) yc192_38 rfl rfl) yc192_39 rfl rfl) yc192_40 rfl rfl) yc192_41 rfl rfl) yc192_42 rfl rfl) yc192_43 rfl rfl) yc192_44 rfl rfl) yc192_45 rfl rfl) yc192_46 rfl rfl) yc192_47 rfl rfl) yc192_48 rfl rfl) yc192_49 rfl rfl) yc192_50 rfl rfl) yc192_51 rfl rfl) yc192_52 rfl rfl) yc192_53 rfl rfl) yc192_54 rfl rfl) yc192_55 rfl rfl) yc192_56 rfl rfl) yc192_57 rfl rfl) yc192_58 rfl rfl) yc192_59 rfl rfl) yc192_60 rfl rfl)
theorem yl192 : link 1026 true (flip 192) (read b95) yv95 ws angular192 = true :=
  linkFull yt95 yc192 (by decide +kernel)
theorem mid192 : intermediateOK angular192 = true := by decide +kernel
