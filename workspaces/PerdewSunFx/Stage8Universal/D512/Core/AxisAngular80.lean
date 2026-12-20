import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a80 : Data := yReal 80
def b80 : Data := yImag 80
theorem yr80_0 : block (angChecks 80 a80 b80) 0 34 = true := angBlock_to_block 80 a80 b80 0 34 (by decide +kernel)
theorem yr80_1 : block (angChecks 80 a80 b80) 34 34 = true := angBlock_to_block 80 a80 b80 34 34 (by decide +kernel)
theorem yr80_2 : block (angChecks 80 a80 b80) 68 34 = true := angBlock_to_block 80 a80 b80 68 34 (by decide +kernel)
theorem yr80_3 : block (angChecks 80 a80 b80) 102 34 = true := angBlock_to_block 80 a80 b80 102 34 (by decide +kernel)
theorem yr80_4 : block (angChecks 80 a80 b80) 136 34 = true := angBlock_to_block 80 a80 b80 136 34 (by decide +kernel)
theorem yr80_5 : block (angChecks 80 a80 b80) 170 34 = true := angBlock_to_block 80 a80 b80 170 34 (by decide +kernel)
theorem yr80_6 : block (angChecks 80 a80 b80) 204 34 = true := angBlock_to_block 80 a80 b80 204 34 (by decide +kernel)
theorem yr80_7 : block (angChecks 80 a80 b80) 238 34 = true := angBlock_to_block 80 a80 b80 238 34 (by decide +kernel)
theorem yr80_8 : block (angChecks 80 a80 b80) 272 34 = true := angBlock_to_block 80 a80 b80 272 34 (by decide +kernel)
theorem yr80_9 : block (angChecks 80 a80 b80) 306 34 = true := angBlock_to_block 80 a80 b80 306 34 (by decide +kernel)
theorem yr80_10 : block (angChecks 80 a80 b80) 340 34 = true := angBlock_to_block 80 a80 b80 340 34 (by decide +kernel)
theorem yr80_11 : block (angChecks 80 a80 b80) 374 34 = true := angBlock_to_block 80 a80 b80 374 34 (by decide +kernel)
theorem yr80_12 : block (angChecks 80 a80 b80) 408 34 = true := angBlock_to_block 80 a80 b80 408 34 (by decide +kernel)
theorem yr80_13 : block (angChecks 80 a80 b80) 442 34 = true := angBlock_to_block 80 a80 b80 442 34 (by decide +kernel)
theorem yr80_14 : block (angChecks 80 a80 b80) 476 34 = true := angBlock_to_block 80 a80 b80 476 34 (by decide +kernel)
theorem yr80_15 : block (angChecks 80 a80 b80) 510 34 = true := angBlock_to_block 80 a80 b80 510 34 (by decide +kernel)
theorem yr80_16 : block (angChecks 80 a80 b80) 544 34 = true := angBlock_to_block 80 a80 b80 544 34 (by decide +kernel)
theorem yr80_17 : block (angChecks 80 a80 b80) 578 34 = true := angBlock_to_block 80 a80 b80 578 34 (by decide +kernel)
theorem yr80_18 : block (angChecks 80 a80 b80) 612 34 = true := angBlock_to_block 80 a80 b80 612 34 (by decide +kernel)
theorem yr80_19 : block (angChecks 80 a80 b80) 646 34 = true := angBlock_to_block 80 a80 b80 646 34 (by decide +kernel)
theorem yr80_20 : block (angChecks 80 a80 b80) 680 34 = true := angBlock_to_block 80 a80 b80 680 34 (by decide +kernel)
theorem yr80_21 : block (angChecks 80 a80 b80) 714 34 = true := angBlock_to_block 80 a80 b80 714 34 (by decide +kernel)
theorem yr80_22 : block (angChecks 80 a80 b80) 748 34 = true := angBlock_to_block 80 a80 b80 748 34 (by decide +kernel)
theorem yr80_23 : block (angChecks 80 a80 b80) 782 34 = true := angBlock_to_block 80 a80 b80 782 34 (by decide +kernel)
theorem yr80_24 : block (angChecks 80 a80 b80) 816 34 = true := angBlock_to_block 80 a80 b80 816 34 (by decide +kernel)
theorem yr80_25 : block (angChecks 80 a80 b80) 850 34 = true := angBlock_to_block 80 a80 b80 850 34 (by decide +kernel)
theorem yr80_26 : block (angChecks 80 a80 b80) 884 34 = true := angBlock_to_block 80 a80 b80 884 34 (by decide +kernel)
theorem yr80_27 : block (angChecks 80 a80 b80) 918 34 = true := angBlock_to_block 80 a80 b80 918 34 (by decide +kernel)
theorem yr80_28 : block (angChecks 80 a80 b80) 952 34 = true := angBlock_to_block 80 a80 b80 952 34 (by decide +kernel)
theorem yr80_29 : block (angChecks 80 a80 b80) 986 34 = true := angBlock_to_block 80 a80 b80 986 34 (by decide +kernel)
theorem yr80_30 : block (angChecks 80 a80 b80) 1020 6 = true := angBlock_to_block 80 a80 b80 1020 6 (by decide +kernel)
theorem yr80 : angularOK (ycell 80) (read a80) (read b80) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr80_0 yr80_1 rfl rfl) yr80_2 rfl rfl) yr80_3 rfl rfl) yr80_4 rfl rfl) yr80_5 rfl rfl) yr80_6 rfl rfl) yr80_7 rfl rfl) yr80_8 rfl rfl) yr80_9 rfl rfl) yr80_10 rfl rfl) yr80_11 rfl rfl) yr80_12 rfl rfl) yr80_13 rfl rfl) yr80_14 rfl rfl) yr80_15 rfl rfl) yr80_16 rfl rfl) yr80_17 rfl rfl) yr80_18 rfl rfl) yr80_19 rfl rfl) yr80_20 rfl rfl) yr80_21 rfl rfl) yr80_22 rfl rfl) yr80_23 rfl rfl) yr80_24 rfl rfl) yr80_25 rfl rfl) yr80_26 rfl rfl) yr80_27 rfl rfl) yr80_28 rfl rfl) yr80_29 rfl rfl) yr80_30 rfl rfl) (by decide +kernel)

def yv80 : PackedRows := yPacked 80
theorem yt80_0 : block (taylorOK (read b80) yv80) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 0 65 (by decide +kernel)
theorem yt80_1 : block (taylorOK (read b80) yv80) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 65 65 (by decide +kernel)
theorem yt80_2 : block (taylorOK (read b80) yv80) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 130 65 (by decide +kernel)
theorem yt80_3 : block (taylorOK (read b80) yv80) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 195 65 (by decide +kernel)
theorem yt80_4 : block (taylorOK (read b80) yv80) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 260 65 (by decide +kernel)
theorem yt80_5 : block (taylorOK (read b80) yv80) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 325 65 (by decide +kernel)
theorem yt80_6 : block (taylorOK (read b80) yv80) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 390 65 (by decide +kernel)
theorem yt80_7 : block (taylorOK (read b80) yv80) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 455 65 (by decide +kernel)
theorem yt80_8 : block (taylorOK (read b80) yv80) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 520 65 (by decide +kernel)
theorem yt80_9 : block (taylorOK (read b80) yv80) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 585 65 (by decide +kernel)
theorem yt80_10 : block (taylorOK (read b80) yv80) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 650 65 (by decide +kernel)
theorem yt80_11 : block (taylorOK (read b80) yv80) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 715 65 (by decide +kernel)
theorem yt80_12 : block (taylorOK (read b80) yv80) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 780 65 (by decide +kernel)
theorem yt80_13 : block (taylorOK (read b80) yv80) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 845 65 (by decide +kernel)
theorem yt80_14 : block (taylorOK (read b80) yv80) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 910 65 (by decide +kernel)
theorem yt80_15 : block (taylorOK (read b80) yv80) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b80 yv80 975 51 (by decide +kernel)
theorem yt80 : every (taylorOK (read b80) yv80) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt80_0 yt80_1 rfl rfl) yt80_2 rfl rfl) yt80_3 rfl rfl) yt80_4 rfl rfl) yt80_5 rfl rfl) yt80_6 rfl rfl) yt80_7 rfl rfl) yt80_8 rfl rfl) yt80_9 rfl rfl) yt80_10 rfl rfl) yt80_11 rfl rfl) yt80_12 rfl rfl) yt80_13 rfl rfl) yt80_14 rfl rfl) yt80_15 rfl rfl)
theorem yc80_0 : block (columnOK true (flip 80) yv80 ws angular80) 0 1 = true := by decide +kernel
theorem yc80_1 : block (columnOK true (flip 80) yv80 ws angular80) 1 1 = true := by decide +kernel
theorem yc80_2 : block (columnOK true (flip 80) yv80 ws angular80) 2 1 = true := by decide +kernel
theorem yc80_3 : block (columnOK true (flip 80) yv80 ws angular80) 3 1 = true := by decide +kernel
theorem yc80_4 : block (columnOK true (flip 80) yv80 ws angular80) 4 1 = true := by decide +kernel
theorem yc80_5 : block (columnOK true (flip 80) yv80 ws angular80) 5 1 = true := by decide +kernel
theorem yc80_6 : block (columnOK true (flip 80) yv80 ws angular80) 6 1 = true := by decide +kernel
theorem yc80_7 : block (columnOK true (flip 80) yv80 ws angular80) 7 1 = true := by decide +kernel
theorem yc80_8 : block (columnOK true (flip 80) yv80 ws angular80) 8 1 = true := by decide +kernel
theorem yc80_9 : block (columnOK true (flip 80) yv80 ws angular80) 9 1 = true := by decide +kernel
theorem yc80_10 : block (columnOK true (flip 80) yv80 ws angular80) 10 1 = true := by decide +kernel
theorem yc80_11 : block (columnOK true (flip 80) yv80 ws angular80) 11 1 = true := by decide +kernel
theorem yc80_12 : block (columnOK true (flip 80) yv80 ws angular80) 12 1 = true := by decide +kernel
theorem yc80_13 : block (columnOK true (flip 80) yv80 ws angular80) 13 1 = true := by decide +kernel
theorem yc80_14 : block (columnOK true (flip 80) yv80 ws angular80) 14 1 = true := by decide +kernel
theorem yc80_15 : block (columnOK true (flip 80) yv80 ws angular80) 15 1 = true := by decide +kernel
theorem yc80_16 : block (columnOK true (flip 80) yv80 ws angular80) 16 1 = true := by decide +kernel
theorem yc80_17 : block (columnOK true (flip 80) yv80 ws angular80) 17 1 = true := by decide +kernel
theorem yc80_18 : block (columnOK true (flip 80) yv80 ws angular80) 18 1 = true := by decide +kernel
theorem yc80_19 : block (columnOK true (flip 80) yv80 ws angular80) 19 1 = true := by decide +kernel
theorem yc80_20 : block (columnOK true (flip 80) yv80 ws angular80) 20 1 = true := by decide +kernel
theorem yc80_21 : block (columnOK true (flip 80) yv80 ws angular80) 21 1 = true := by decide +kernel
theorem yc80_22 : block (columnOK true (flip 80) yv80 ws angular80) 22 1 = true := by decide +kernel
theorem yc80_23 : block (columnOK true (flip 80) yv80 ws angular80) 23 1 = true := by decide +kernel
theorem yc80_24 : block (columnOK true (flip 80) yv80 ws angular80) 24 1 = true := by decide +kernel
theorem yc80_25 : block (columnOK true (flip 80) yv80 ws angular80) 25 1 = true := by decide +kernel
theorem yc80_26 : block (columnOK true (flip 80) yv80 ws angular80) 26 1 = true := by decide +kernel
theorem yc80_27 : block (columnOK true (flip 80) yv80 ws angular80) 27 1 = true := by decide +kernel
theorem yc80_28 : block (columnOK true (flip 80) yv80 ws angular80) 28 1 = true := by decide +kernel
theorem yc80_29 : block (columnOK true (flip 80) yv80 ws angular80) 29 1 = true := by decide +kernel
theorem yc80_30 : block (columnOK true (flip 80) yv80 ws angular80) 30 1 = true := by decide +kernel
theorem yc80_31 : block (columnOK true (flip 80) yv80 ws angular80) 31 1 = true := by decide +kernel
theorem yc80_32 : block (columnOK true (flip 80) yv80 ws angular80) 32 1 = true := by decide +kernel
theorem yc80_33 : block (columnOK true (flip 80) yv80 ws angular80) 33 1 = true := by decide +kernel
theorem yc80_34 : block (columnOK true (flip 80) yv80 ws angular80) 34 1 = true := by decide +kernel
theorem yc80_35 : block (columnOK true (flip 80) yv80 ws angular80) 35 1 = true := by decide +kernel
theorem yc80_36 : block (columnOK true (flip 80) yv80 ws angular80) 36 1 = true := by decide +kernel
theorem yc80_37 : block (columnOK true (flip 80) yv80 ws angular80) 37 1 = true := by decide +kernel
theorem yc80_38 : block (columnOK true (flip 80) yv80 ws angular80) 38 1 = true := by decide +kernel
theorem yc80_39 : block (columnOK true (flip 80) yv80 ws angular80) 39 1 = true := by decide +kernel
theorem yc80_40 : block (columnOK true (flip 80) yv80 ws angular80) 40 1 = true := by decide +kernel
theorem yc80_41 : block (columnOK true (flip 80) yv80 ws angular80) 41 1 = true := by decide +kernel
theorem yc80_42 : block (columnOK true (flip 80) yv80 ws angular80) 42 1 = true := by decide +kernel
theorem yc80_43 : block (columnOK true (flip 80) yv80 ws angular80) 43 1 = true := by decide +kernel
theorem yc80_44 : block (columnOK true (flip 80) yv80 ws angular80) 44 1 = true := by decide +kernel
theorem yc80_45 : block (columnOK true (flip 80) yv80 ws angular80) 45 1 = true := by decide +kernel
theorem yc80_46 : block (columnOK true (flip 80) yv80 ws angular80) 46 1 = true := by decide +kernel
theorem yc80_47 : block (columnOK true (flip 80) yv80 ws angular80) 47 1 = true := by decide +kernel
theorem yc80_48 : block (columnOK true (flip 80) yv80 ws angular80) 48 1 = true := by decide +kernel
theorem yc80_49 : block (columnOK true (flip 80) yv80 ws angular80) 49 1 = true := by decide +kernel
theorem yc80_50 : block (columnOK true (flip 80) yv80 ws angular80) 50 1 = true := by decide +kernel
theorem yc80_51 : block (columnOK true (flip 80) yv80 ws angular80) 51 1 = true := by decide +kernel
theorem yc80_52 : block (columnOK true (flip 80) yv80 ws angular80) 52 1 = true := by decide +kernel
theorem yc80_53 : block (columnOK true (flip 80) yv80 ws angular80) 53 1 = true := by decide +kernel
theorem yc80_54 : block (columnOK true (flip 80) yv80 ws angular80) 54 1 = true := by decide +kernel
theorem yc80_55 : block (columnOK true (flip 80) yv80 ws angular80) 55 1 = true := by decide +kernel
theorem yc80_56 : block (columnOK true (flip 80) yv80 ws angular80) 56 1 = true := by decide +kernel
theorem yc80_57 : block (columnOK true (flip 80) yv80 ws angular80) 57 1 = true := by decide +kernel
theorem yc80_58 : block (columnOK true (flip 80) yv80 ws angular80) 58 1 = true := by decide +kernel
theorem yc80_59 : block (columnOK true (flip 80) yv80 ws angular80) 59 1 = true := by decide +kernel
theorem yc80_60 : block (columnOK true (flip 80) yv80 ws angular80) 60 1 = true := by decide +kernel
theorem yc80 : every (columnOK true (flip 80) yv80 ws angular80) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc80_0 yc80_1 rfl rfl) yc80_2 rfl rfl) yc80_3 rfl rfl) yc80_4 rfl rfl) yc80_5 rfl rfl) yc80_6 rfl rfl) yc80_7 rfl rfl) yc80_8 rfl rfl) yc80_9 rfl rfl) yc80_10 rfl rfl) yc80_11 rfl rfl) yc80_12 rfl rfl) yc80_13 rfl rfl) yc80_14 rfl rfl) yc80_15 rfl rfl) yc80_16 rfl rfl) yc80_17 rfl rfl) yc80_18 rfl rfl) yc80_19 rfl rfl) yc80_20 rfl rfl) yc80_21 rfl rfl) yc80_22 rfl rfl) yc80_23 rfl rfl) yc80_24 rfl rfl) yc80_25 rfl rfl) yc80_26 rfl rfl) yc80_27 rfl rfl) yc80_28 rfl rfl) yc80_29 rfl rfl) yc80_30 rfl rfl) yc80_31 rfl rfl) yc80_32 rfl rfl) yc80_33 rfl rfl) yc80_34 rfl rfl) yc80_35 rfl rfl) yc80_36 rfl rfl) yc80_37 rfl rfl) yc80_38 rfl rfl) yc80_39 rfl rfl) yc80_40 rfl rfl) yc80_41 rfl rfl) yc80_42 rfl rfl) yc80_43 rfl rfl) yc80_44 rfl rfl) yc80_45 rfl rfl) yc80_46 rfl rfl) yc80_47 rfl rfl) yc80_48 rfl rfl) yc80_49 rfl rfl) yc80_50 rfl rfl) yc80_51 rfl rfl) yc80_52 rfl rfl) yc80_53 rfl rfl) yc80_54 rfl rfl) yc80_55 rfl rfl) yc80_56 rfl rfl) yc80_57 rfl rfl) yc80_58 rfl rfl) yc80_59 rfl rfl) yc80_60 rfl rfl)
theorem yl80 : link 1026 true (flip 80) (read b80) yv80 ws angular80 = true :=
  linkFull yt80 yc80 (by decide +kernel)
theorem mid80 : intermediateOK angular80 = true := by decide +kernel
theorem yc177_0 : block (columnOK true (flip 177) yv80 ws angular177) 0 1 = true := by decide +kernel
theorem yc177_1 : block (columnOK true (flip 177) yv80 ws angular177) 1 1 = true := by decide +kernel
theorem yc177_2 : block (columnOK true (flip 177) yv80 ws angular177) 2 1 = true := by decide +kernel
theorem yc177_3 : block (columnOK true (flip 177) yv80 ws angular177) 3 1 = true := by decide +kernel
theorem yc177_4 : block (columnOK true (flip 177) yv80 ws angular177) 4 1 = true := by decide +kernel
theorem yc177_5 : block (columnOK true (flip 177) yv80 ws angular177) 5 1 = true := by decide +kernel
theorem yc177_6 : block (columnOK true (flip 177) yv80 ws angular177) 6 1 = true := by decide +kernel
theorem yc177_7 : block (columnOK true (flip 177) yv80 ws angular177) 7 1 = true := by decide +kernel
theorem yc177_8 : block (columnOK true (flip 177) yv80 ws angular177) 8 1 = true := by decide +kernel
theorem yc177_9 : block (columnOK true (flip 177) yv80 ws angular177) 9 1 = true := by decide +kernel
theorem yc177_10 : block (columnOK true (flip 177) yv80 ws angular177) 10 1 = true := by decide +kernel
theorem yc177_11 : block (columnOK true (flip 177) yv80 ws angular177) 11 1 = true := by decide +kernel
theorem yc177_12 : block (columnOK true (flip 177) yv80 ws angular177) 12 1 = true := by decide +kernel
theorem yc177_13 : block (columnOK true (flip 177) yv80 ws angular177) 13 1 = true := by decide +kernel
theorem yc177_14 : block (columnOK true (flip 177) yv80 ws angular177) 14 1 = true := by decide +kernel
theorem yc177_15 : block (columnOK true (flip 177) yv80 ws angular177) 15 1 = true := by decide +kernel
theorem yc177_16 : block (columnOK true (flip 177) yv80 ws angular177) 16 1 = true := by decide +kernel
theorem yc177_17 : block (columnOK true (flip 177) yv80 ws angular177) 17 1 = true := by decide +kernel
theorem yc177_18 : block (columnOK true (flip 177) yv80 ws angular177) 18 1 = true := by decide +kernel
theorem yc177_19 : block (columnOK true (flip 177) yv80 ws angular177) 19 1 = true := by decide +kernel
theorem yc177_20 : block (columnOK true (flip 177) yv80 ws angular177) 20 1 = true := by decide +kernel
theorem yc177_21 : block (columnOK true (flip 177) yv80 ws angular177) 21 1 = true := by decide +kernel
theorem yc177_22 : block (columnOK true (flip 177) yv80 ws angular177) 22 1 = true := by decide +kernel
theorem yc177_23 : block (columnOK true (flip 177) yv80 ws angular177) 23 1 = true := by decide +kernel
theorem yc177_24 : block (columnOK true (flip 177) yv80 ws angular177) 24 1 = true := by decide +kernel
theorem yc177_25 : block (columnOK true (flip 177) yv80 ws angular177) 25 1 = true := by decide +kernel
theorem yc177_26 : block (columnOK true (flip 177) yv80 ws angular177) 26 1 = true := by decide +kernel
theorem yc177_27 : block (columnOK true (flip 177) yv80 ws angular177) 27 1 = true := by decide +kernel
theorem yc177_28 : block (columnOK true (flip 177) yv80 ws angular177) 28 1 = true := by decide +kernel
theorem yc177_29 : block (columnOK true (flip 177) yv80 ws angular177) 29 1 = true := by decide +kernel
theorem yc177_30 : block (columnOK true (flip 177) yv80 ws angular177) 30 1 = true := by decide +kernel
theorem yc177_31 : block (columnOK true (flip 177) yv80 ws angular177) 31 1 = true := by decide +kernel
theorem yc177_32 : block (columnOK true (flip 177) yv80 ws angular177) 32 1 = true := by decide +kernel
theorem yc177_33 : block (columnOK true (flip 177) yv80 ws angular177) 33 1 = true := by decide +kernel
theorem yc177_34 : block (columnOK true (flip 177) yv80 ws angular177) 34 1 = true := by decide +kernel
theorem yc177_35 : block (columnOK true (flip 177) yv80 ws angular177) 35 1 = true := by decide +kernel
theorem yc177_36 : block (columnOK true (flip 177) yv80 ws angular177) 36 1 = true := by decide +kernel
theorem yc177_37 : block (columnOK true (flip 177) yv80 ws angular177) 37 1 = true := by decide +kernel
theorem yc177_38 : block (columnOK true (flip 177) yv80 ws angular177) 38 1 = true := by decide +kernel
theorem yc177_39 : block (columnOK true (flip 177) yv80 ws angular177) 39 1 = true := by decide +kernel
theorem yc177_40 : block (columnOK true (flip 177) yv80 ws angular177) 40 1 = true := by decide +kernel
theorem yc177_41 : block (columnOK true (flip 177) yv80 ws angular177) 41 1 = true := by decide +kernel
theorem yc177_42 : block (columnOK true (flip 177) yv80 ws angular177) 42 1 = true := by decide +kernel
theorem yc177_43 : block (columnOK true (flip 177) yv80 ws angular177) 43 1 = true := by decide +kernel
theorem yc177_44 : block (columnOK true (flip 177) yv80 ws angular177) 44 1 = true := by decide +kernel
theorem yc177_45 : block (columnOK true (flip 177) yv80 ws angular177) 45 1 = true := by decide +kernel
theorem yc177_46 : block (columnOK true (flip 177) yv80 ws angular177) 46 1 = true := by decide +kernel
theorem yc177_47 : block (columnOK true (flip 177) yv80 ws angular177) 47 1 = true := by decide +kernel
theorem yc177_48 : block (columnOK true (flip 177) yv80 ws angular177) 48 1 = true := by decide +kernel
theorem yc177_49 : block (columnOK true (flip 177) yv80 ws angular177) 49 1 = true := by decide +kernel
theorem yc177_50 : block (columnOK true (flip 177) yv80 ws angular177) 50 1 = true := by decide +kernel
theorem yc177_51 : block (columnOK true (flip 177) yv80 ws angular177) 51 1 = true := by decide +kernel
theorem yc177_52 : block (columnOK true (flip 177) yv80 ws angular177) 52 1 = true := by decide +kernel
theorem yc177_53 : block (columnOK true (flip 177) yv80 ws angular177) 53 1 = true := by decide +kernel
theorem yc177_54 : block (columnOK true (flip 177) yv80 ws angular177) 54 1 = true := by decide +kernel
theorem yc177_55 : block (columnOK true (flip 177) yv80 ws angular177) 55 1 = true := by decide +kernel
theorem yc177_56 : block (columnOK true (flip 177) yv80 ws angular177) 56 1 = true := by decide +kernel
theorem yc177_57 : block (columnOK true (flip 177) yv80 ws angular177) 57 1 = true := by decide +kernel
theorem yc177_58 : block (columnOK true (flip 177) yv80 ws angular177) 58 1 = true := by decide +kernel
theorem yc177_59 : block (columnOK true (flip 177) yv80 ws angular177) 59 1 = true := by decide +kernel
theorem yc177_60 : block (columnOK true (flip 177) yv80 ws angular177) 60 1 = true := by decide +kernel
theorem yc177 : every (columnOK true (flip 177) yv80 ws angular177) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc177_0 yc177_1 rfl rfl) yc177_2 rfl rfl) yc177_3 rfl rfl) yc177_4 rfl rfl) yc177_5 rfl rfl) yc177_6 rfl rfl) yc177_7 rfl rfl) yc177_8 rfl rfl) yc177_9 rfl rfl) yc177_10 rfl rfl) yc177_11 rfl rfl) yc177_12 rfl rfl) yc177_13 rfl rfl) yc177_14 rfl rfl) yc177_15 rfl rfl) yc177_16 rfl rfl) yc177_17 rfl rfl) yc177_18 rfl rfl) yc177_19 rfl rfl) yc177_20 rfl rfl) yc177_21 rfl rfl) yc177_22 rfl rfl) yc177_23 rfl rfl) yc177_24 rfl rfl) yc177_25 rfl rfl) yc177_26 rfl rfl) yc177_27 rfl rfl) yc177_28 rfl rfl) yc177_29 rfl rfl) yc177_30 rfl rfl) yc177_31 rfl rfl) yc177_32 rfl rfl) yc177_33 rfl rfl) yc177_34 rfl rfl) yc177_35 rfl rfl) yc177_36 rfl rfl) yc177_37 rfl rfl) yc177_38 rfl rfl) yc177_39 rfl rfl) yc177_40 rfl rfl) yc177_41 rfl rfl) yc177_42 rfl rfl) yc177_43 rfl rfl) yc177_44 rfl rfl) yc177_45 rfl rfl) yc177_46 rfl rfl) yc177_47 rfl rfl) yc177_48 rfl rfl) yc177_49 rfl rfl) yc177_50 rfl rfl) yc177_51 rfl rfl) yc177_52 rfl rfl) yc177_53 rfl rfl) yc177_54 rfl rfl) yc177_55 rfl rfl) yc177_56 rfl rfl) yc177_57 rfl rfl) yc177_58 rfl rfl) yc177_59 rfl rfl) yc177_60 rfl rfl)
theorem yl177 : link 1026 true (flip 177) (read b80) yv80 ws angular177 = true :=
  linkFull yt80 yc177 (by decide +kernel)
theorem mid177 : intermediateOK angular177 = true := by decide +kernel
