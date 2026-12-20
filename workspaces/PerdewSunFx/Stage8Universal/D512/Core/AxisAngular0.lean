import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a0 : Data := yReal 0
def b0 : Data := yImag 0
theorem yr0_0 : block (angChecks 0 a0 b0) 0 34 = true := angBlock_to_block 0 a0 b0 0 34 (by decide +kernel)
theorem yr0_1 : block (angChecks 0 a0 b0) 34 34 = true := angBlock_to_block 0 a0 b0 34 34 (by decide +kernel)
theorem yr0_2 : block (angChecks 0 a0 b0) 68 34 = true := angBlock_to_block 0 a0 b0 68 34 (by decide +kernel)
theorem yr0_3 : block (angChecks 0 a0 b0) 102 34 = true := angBlock_to_block 0 a0 b0 102 34 (by decide +kernel)
theorem yr0_4 : block (angChecks 0 a0 b0) 136 34 = true := angBlock_to_block 0 a0 b0 136 34 (by decide +kernel)
theorem yr0_5 : block (angChecks 0 a0 b0) 170 34 = true := angBlock_to_block 0 a0 b0 170 34 (by decide +kernel)
theorem yr0_6 : block (angChecks 0 a0 b0) 204 34 = true := angBlock_to_block 0 a0 b0 204 34 (by decide +kernel)
theorem yr0_7 : block (angChecks 0 a0 b0) 238 34 = true := angBlock_to_block 0 a0 b0 238 34 (by decide +kernel)
theorem yr0_8 : block (angChecks 0 a0 b0) 272 34 = true := angBlock_to_block 0 a0 b0 272 34 (by decide +kernel)
theorem yr0_9 : block (angChecks 0 a0 b0) 306 34 = true := angBlock_to_block 0 a0 b0 306 34 (by decide +kernel)
theorem yr0_10 : block (angChecks 0 a0 b0) 340 34 = true := angBlock_to_block 0 a0 b0 340 34 (by decide +kernel)
theorem yr0_11 : block (angChecks 0 a0 b0) 374 34 = true := angBlock_to_block 0 a0 b0 374 34 (by decide +kernel)
theorem yr0_12 : block (angChecks 0 a0 b0) 408 34 = true := angBlock_to_block 0 a0 b0 408 34 (by decide +kernel)
theorem yr0_13 : block (angChecks 0 a0 b0) 442 34 = true := angBlock_to_block 0 a0 b0 442 34 (by decide +kernel)
theorem yr0_14 : block (angChecks 0 a0 b0) 476 34 = true := angBlock_to_block 0 a0 b0 476 34 (by decide +kernel)
theorem yr0_15 : block (angChecks 0 a0 b0) 510 34 = true := angBlock_to_block 0 a0 b0 510 34 (by decide +kernel)
theorem yr0_16 : block (angChecks 0 a0 b0) 544 34 = true := angBlock_to_block 0 a0 b0 544 34 (by decide +kernel)
theorem yr0_17 : block (angChecks 0 a0 b0) 578 34 = true := angBlock_to_block 0 a0 b0 578 34 (by decide +kernel)
theorem yr0_18 : block (angChecks 0 a0 b0) 612 34 = true := angBlock_to_block 0 a0 b0 612 34 (by decide +kernel)
theorem yr0_19 : block (angChecks 0 a0 b0) 646 34 = true := angBlock_to_block 0 a0 b0 646 34 (by decide +kernel)
theorem yr0_20 : block (angChecks 0 a0 b0) 680 34 = true := angBlock_to_block 0 a0 b0 680 34 (by decide +kernel)
theorem yr0_21 : block (angChecks 0 a0 b0) 714 34 = true := angBlock_to_block 0 a0 b0 714 34 (by decide +kernel)
theorem yr0_22 : block (angChecks 0 a0 b0) 748 34 = true := angBlock_to_block 0 a0 b0 748 34 (by decide +kernel)
theorem yr0_23 : block (angChecks 0 a0 b0) 782 34 = true := angBlock_to_block 0 a0 b0 782 34 (by decide +kernel)
theorem yr0_24 : block (angChecks 0 a0 b0) 816 34 = true := angBlock_to_block 0 a0 b0 816 34 (by decide +kernel)
theorem yr0_25 : block (angChecks 0 a0 b0) 850 34 = true := angBlock_to_block 0 a0 b0 850 34 (by decide +kernel)
theorem yr0_26 : block (angChecks 0 a0 b0) 884 34 = true := angBlock_to_block 0 a0 b0 884 34 (by decide +kernel)
theorem yr0_27 : block (angChecks 0 a0 b0) 918 34 = true := angBlock_to_block 0 a0 b0 918 34 (by decide +kernel)
theorem yr0_28 : block (angChecks 0 a0 b0) 952 34 = true := angBlock_to_block 0 a0 b0 952 34 (by decide +kernel)
theorem yr0_29 : block (angChecks 0 a0 b0) 986 34 = true := angBlock_to_block 0 a0 b0 986 34 (by decide +kernel)
theorem yr0_30 : block (angChecks 0 a0 b0) 1020 6 = true := angBlock_to_block 0 a0 b0 1020 6 (by decide +kernel)
theorem yr0 : angularOK (ycell 0) (read a0) (read b0) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr0_0 yr0_1 rfl rfl) yr0_2 rfl rfl) yr0_3 rfl rfl) yr0_4 rfl rfl) yr0_5 rfl rfl) yr0_6 rfl rfl) yr0_7 rfl rfl) yr0_8 rfl rfl) yr0_9 rfl rfl) yr0_10 rfl rfl) yr0_11 rfl rfl) yr0_12 rfl rfl) yr0_13 rfl rfl) yr0_14 rfl rfl) yr0_15 rfl rfl) yr0_16 rfl rfl) yr0_17 rfl rfl) yr0_18 rfl rfl) yr0_19 rfl rfl) yr0_20 rfl rfl) yr0_21 rfl rfl) yr0_22 rfl rfl) yr0_23 rfl rfl) yr0_24 rfl rfl) yr0_25 rfl rfl) yr0_26 rfl rfl) yr0_27 rfl rfl) yr0_28 rfl rfl) yr0_29 rfl rfl) yr0_30 rfl rfl) (by decide +kernel)

def yv0 : PackedRows := yPacked 0
theorem yt0_0 : block (taylorOK (read b0) yv0) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 0 65 (by decide +kernel)
theorem yt0_1 : block (taylorOK (read b0) yv0) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 65 65 (by decide +kernel)
theorem yt0_2 : block (taylorOK (read b0) yv0) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 130 65 (by decide +kernel)
theorem yt0_3 : block (taylorOK (read b0) yv0) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 195 65 (by decide +kernel)
theorem yt0_4 : block (taylorOK (read b0) yv0) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 260 65 (by decide +kernel)
theorem yt0_5 : block (taylorOK (read b0) yv0) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 325 65 (by decide +kernel)
theorem yt0_6 : block (taylorOK (read b0) yv0) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 390 65 (by decide +kernel)
theorem yt0_7 : block (taylorOK (read b0) yv0) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 455 65 (by decide +kernel)
theorem yt0_8 : block (taylorOK (read b0) yv0) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 520 65 (by decide +kernel)
theorem yt0_9 : block (taylorOK (read b0) yv0) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 585 65 (by decide +kernel)
theorem yt0_10 : block (taylorOK (read b0) yv0) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 650 65 (by decide +kernel)
theorem yt0_11 : block (taylorOK (read b0) yv0) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 715 65 (by decide +kernel)
theorem yt0_12 : block (taylorOK (read b0) yv0) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 780 65 (by decide +kernel)
theorem yt0_13 : block (taylorOK (read b0) yv0) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 845 65 (by decide +kernel)
theorem yt0_14 : block (taylorOK (read b0) yv0) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 910 65 (by decide +kernel)
theorem yt0_15 : block (taylorOK (read b0) yv0) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b0 yv0 975 51 (by decide +kernel)
theorem yt0 : every (taylorOK (read b0) yv0) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt0_0 yt0_1 rfl rfl) yt0_2 rfl rfl) yt0_3 rfl rfl) yt0_4 rfl rfl) yt0_5 rfl rfl) yt0_6 rfl rfl) yt0_7 rfl rfl) yt0_8 rfl rfl) yt0_9 rfl rfl) yt0_10 rfl rfl) yt0_11 rfl rfl) yt0_12 rfl rfl) yt0_13 rfl rfl) yt0_14 rfl rfl) yt0_15 rfl rfl)
theorem yc0_0 : block (columnOK true (flip 0) yv0 ws angular0) 0 1 = true := by decide +kernel
theorem yc0_1 : block (columnOK true (flip 0) yv0 ws angular0) 1 1 = true := by decide +kernel
theorem yc0_2 : block (columnOK true (flip 0) yv0 ws angular0) 2 1 = true := by decide +kernel
theorem yc0_3 : block (columnOK true (flip 0) yv0 ws angular0) 3 1 = true := by decide +kernel
theorem yc0_4 : block (columnOK true (flip 0) yv0 ws angular0) 4 1 = true := by decide +kernel
theorem yc0_5 : block (columnOK true (flip 0) yv0 ws angular0) 5 1 = true := by decide +kernel
theorem yc0_6 : block (columnOK true (flip 0) yv0 ws angular0) 6 1 = true := by decide +kernel
theorem yc0_7 : block (columnOK true (flip 0) yv0 ws angular0) 7 1 = true := by decide +kernel
theorem yc0_8 : block (columnOK true (flip 0) yv0 ws angular0) 8 1 = true := by decide +kernel
theorem yc0_9 : block (columnOK true (flip 0) yv0 ws angular0) 9 1 = true := by decide +kernel
theorem yc0_10 : block (columnOK true (flip 0) yv0 ws angular0) 10 1 = true := by decide +kernel
theorem yc0_11 : block (columnOK true (flip 0) yv0 ws angular0) 11 1 = true := by decide +kernel
theorem yc0_12 : block (columnOK true (flip 0) yv0 ws angular0) 12 1 = true := by decide +kernel
theorem yc0_13 : block (columnOK true (flip 0) yv0 ws angular0) 13 1 = true := by decide +kernel
theorem yc0_14 : block (columnOK true (flip 0) yv0 ws angular0) 14 1 = true := by decide +kernel
theorem yc0_15 : block (columnOK true (flip 0) yv0 ws angular0) 15 1 = true := by decide +kernel
theorem yc0_16 : block (columnOK true (flip 0) yv0 ws angular0) 16 1 = true := by decide +kernel
theorem yc0_17 : block (columnOK true (flip 0) yv0 ws angular0) 17 1 = true := by decide +kernel
theorem yc0_18 : block (columnOK true (flip 0) yv0 ws angular0) 18 1 = true := by decide +kernel
theorem yc0_19 : block (columnOK true (flip 0) yv0 ws angular0) 19 1 = true := by decide +kernel
theorem yc0_20 : block (columnOK true (flip 0) yv0 ws angular0) 20 1 = true := by decide +kernel
theorem yc0_21 : block (columnOK true (flip 0) yv0 ws angular0) 21 1 = true := by decide +kernel
theorem yc0_22 : block (columnOK true (flip 0) yv0 ws angular0) 22 1 = true := by decide +kernel
theorem yc0_23 : block (columnOK true (flip 0) yv0 ws angular0) 23 1 = true := by decide +kernel
theorem yc0_24 : block (columnOK true (flip 0) yv0 ws angular0) 24 1 = true := by decide +kernel
theorem yc0_25 : block (columnOK true (flip 0) yv0 ws angular0) 25 1 = true := by decide +kernel
theorem yc0_26 : block (columnOK true (flip 0) yv0 ws angular0) 26 1 = true := by decide +kernel
theorem yc0_27 : block (columnOK true (flip 0) yv0 ws angular0) 27 1 = true := by decide +kernel
theorem yc0_28 : block (columnOK true (flip 0) yv0 ws angular0) 28 1 = true := by decide +kernel
theorem yc0_29 : block (columnOK true (flip 0) yv0 ws angular0) 29 1 = true := by decide +kernel
theorem yc0_30 : block (columnOK true (flip 0) yv0 ws angular0) 30 1 = true := by decide +kernel
theorem yc0_31 : block (columnOK true (flip 0) yv0 ws angular0) 31 1 = true := by decide +kernel
theorem yc0_32 : block (columnOK true (flip 0) yv0 ws angular0) 32 1 = true := by decide +kernel
theorem yc0_33 : block (columnOK true (flip 0) yv0 ws angular0) 33 1 = true := by decide +kernel
theorem yc0_34 : block (columnOK true (flip 0) yv0 ws angular0) 34 1 = true := by decide +kernel
theorem yc0_35 : block (columnOK true (flip 0) yv0 ws angular0) 35 1 = true := by decide +kernel
theorem yc0_36 : block (columnOK true (flip 0) yv0 ws angular0) 36 1 = true := by decide +kernel
theorem yc0_37 : block (columnOK true (flip 0) yv0 ws angular0) 37 1 = true := by decide +kernel
theorem yc0_38 : block (columnOK true (flip 0) yv0 ws angular0) 38 1 = true := by decide +kernel
theorem yc0_39 : block (columnOK true (flip 0) yv0 ws angular0) 39 1 = true := by decide +kernel
theorem yc0_40 : block (columnOK true (flip 0) yv0 ws angular0) 40 1 = true := by decide +kernel
theorem yc0_41 : block (columnOK true (flip 0) yv0 ws angular0) 41 1 = true := by decide +kernel
theorem yc0_42 : block (columnOK true (flip 0) yv0 ws angular0) 42 1 = true := by decide +kernel
theorem yc0_43 : block (columnOK true (flip 0) yv0 ws angular0) 43 1 = true := by decide +kernel
theorem yc0_44 : block (columnOK true (flip 0) yv0 ws angular0) 44 1 = true := by decide +kernel
theorem yc0_45 : block (columnOK true (flip 0) yv0 ws angular0) 45 1 = true := by decide +kernel
theorem yc0_46 : block (columnOK true (flip 0) yv0 ws angular0) 46 1 = true := by decide +kernel
theorem yc0_47 : block (columnOK true (flip 0) yv0 ws angular0) 47 1 = true := by decide +kernel
theorem yc0_48 : block (columnOK true (flip 0) yv0 ws angular0) 48 1 = true := by decide +kernel
theorem yc0_49 : block (columnOK true (flip 0) yv0 ws angular0) 49 1 = true := by decide +kernel
theorem yc0_50 : block (columnOK true (flip 0) yv0 ws angular0) 50 1 = true := by decide +kernel
theorem yc0_51 : block (columnOK true (flip 0) yv0 ws angular0) 51 1 = true := by decide +kernel
theorem yc0_52 : block (columnOK true (flip 0) yv0 ws angular0) 52 1 = true := by decide +kernel
theorem yc0_53 : block (columnOK true (flip 0) yv0 ws angular0) 53 1 = true := by decide +kernel
theorem yc0_54 : block (columnOK true (flip 0) yv0 ws angular0) 54 1 = true := by decide +kernel
theorem yc0_55 : block (columnOK true (flip 0) yv0 ws angular0) 55 1 = true := by decide +kernel
theorem yc0_56 : block (columnOK true (flip 0) yv0 ws angular0) 56 1 = true := by decide +kernel
theorem yc0_57 : block (columnOK true (flip 0) yv0 ws angular0) 57 1 = true := by decide +kernel
theorem yc0_58 : block (columnOK true (flip 0) yv0 ws angular0) 58 1 = true := by decide +kernel
theorem yc0_59 : block (columnOK true (flip 0) yv0 ws angular0) 59 1 = true := by decide +kernel
theorem yc0_60 : block (columnOK true (flip 0) yv0 ws angular0) 60 1 = true := by decide +kernel
theorem yc0 : every (columnOK true (flip 0) yv0 ws angular0) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc0_0 yc0_1 rfl rfl) yc0_2 rfl rfl) yc0_3 rfl rfl) yc0_4 rfl rfl) yc0_5 rfl rfl) yc0_6 rfl rfl) yc0_7 rfl rfl) yc0_8 rfl rfl) yc0_9 rfl rfl) yc0_10 rfl rfl) yc0_11 rfl rfl) yc0_12 rfl rfl) yc0_13 rfl rfl) yc0_14 rfl rfl) yc0_15 rfl rfl) yc0_16 rfl rfl) yc0_17 rfl rfl) yc0_18 rfl rfl) yc0_19 rfl rfl) yc0_20 rfl rfl) yc0_21 rfl rfl) yc0_22 rfl rfl) yc0_23 rfl rfl) yc0_24 rfl rfl) yc0_25 rfl rfl) yc0_26 rfl rfl) yc0_27 rfl rfl) yc0_28 rfl rfl) yc0_29 rfl rfl) yc0_30 rfl rfl) yc0_31 rfl rfl) yc0_32 rfl rfl) yc0_33 rfl rfl) yc0_34 rfl rfl) yc0_35 rfl rfl) yc0_36 rfl rfl) yc0_37 rfl rfl) yc0_38 rfl rfl) yc0_39 rfl rfl) yc0_40 rfl rfl) yc0_41 rfl rfl) yc0_42 rfl rfl) yc0_43 rfl rfl) yc0_44 rfl rfl) yc0_45 rfl rfl) yc0_46 rfl rfl) yc0_47 rfl rfl) yc0_48 rfl rfl) yc0_49 rfl rfl) yc0_50 rfl rfl) yc0_51 rfl rfl) yc0_52 rfl rfl) yc0_53 rfl rfl) yc0_54 rfl rfl) yc0_55 rfl rfl) yc0_56 rfl rfl) yc0_57 rfl rfl) yc0_58 rfl rfl) yc0_59 rfl rfl) yc0_60 rfl rfl)
theorem yl0 : link 1026 true (flip 0) (read b0) yv0 ws angular0 = true :=
  linkFull yt0 yc0 (by decide +kernel)
theorem mid0 : intermediateOK angular0 = true := by decide +kernel
theorem yc97_0 : block (columnOK true (flip 97) yv0 ws angular97) 0 1 = true := by decide +kernel
theorem yc97_1 : block (columnOK true (flip 97) yv0 ws angular97) 1 1 = true := by decide +kernel
theorem yc97_2 : block (columnOK true (flip 97) yv0 ws angular97) 2 1 = true := by decide +kernel
theorem yc97_3 : block (columnOK true (flip 97) yv0 ws angular97) 3 1 = true := by decide +kernel
theorem yc97_4 : block (columnOK true (flip 97) yv0 ws angular97) 4 1 = true := by decide +kernel
theorem yc97_5 : block (columnOK true (flip 97) yv0 ws angular97) 5 1 = true := by decide +kernel
theorem yc97_6 : block (columnOK true (flip 97) yv0 ws angular97) 6 1 = true := by decide +kernel
theorem yc97_7 : block (columnOK true (flip 97) yv0 ws angular97) 7 1 = true := by decide +kernel
theorem yc97_8 : block (columnOK true (flip 97) yv0 ws angular97) 8 1 = true := by decide +kernel
theorem yc97_9 : block (columnOK true (flip 97) yv0 ws angular97) 9 1 = true := by decide +kernel
theorem yc97_10 : block (columnOK true (flip 97) yv0 ws angular97) 10 1 = true := by decide +kernel
theorem yc97_11 : block (columnOK true (flip 97) yv0 ws angular97) 11 1 = true := by decide +kernel
theorem yc97_12 : block (columnOK true (flip 97) yv0 ws angular97) 12 1 = true := by decide +kernel
theorem yc97_13 : block (columnOK true (flip 97) yv0 ws angular97) 13 1 = true := by decide +kernel
theorem yc97_14 : block (columnOK true (flip 97) yv0 ws angular97) 14 1 = true := by decide +kernel
theorem yc97_15 : block (columnOK true (flip 97) yv0 ws angular97) 15 1 = true := by decide +kernel
theorem yc97_16 : block (columnOK true (flip 97) yv0 ws angular97) 16 1 = true := by decide +kernel
theorem yc97_17 : block (columnOK true (flip 97) yv0 ws angular97) 17 1 = true := by decide +kernel
theorem yc97_18 : block (columnOK true (flip 97) yv0 ws angular97) 18 1 = true := by decide +kernel
theorem yc97_19 : block (columnOK true (flip 97) yv0 ws angular97) 19 1 = true := by decide +kernel
theorem yc97_20 : block (columnOK true (flip 97) yv0 ws angular97) 20 1 = true := by decide +kernel
theorem yc97_21 : block (columnOK true (flip 97) yv0 ws angular97) 21 1 = true := by decide +kernel
theorem yc97_22 : block (columnOK true (flip 97) yv0 ws angular97) 22 1 = true := by decide +kernel
theorem yc97_23 : block (columnOK true (flip 97) yv0 ws angular97) 23 1 = true := by decide +kernel
theorem yc97_24 : block (columnOK true (flip 97) yv0 ws angular97) 24 1 = true := by decide +kernel
theorem yc97_25 : block (columnOK true (flip 97) yv0 ws angular97) 25 1 = true := by decide +kernel
theorem yc97_26 : block (columnOK true (flip 97) yv0 ws angular97) 26 1 = true := by decide +kernel
theorem yc97_27 : block (columnOK true (flip 97) yv0 ws angular97) 27 1 = true := by decide +kernel
theorem yc97_28 : block (columnOK true (flip 97) yv0 ws angular97) 28 1 = true := by decide +kernel
theorem yc97_29 : block (columnOK true (flip 97) yv0 ws angular97) 29 1 = true := by decide +kernel
theorem yc97_30 : block (columnOK true (flip 97) yv0 ws angular97) 30 1 = true := by decide +kernel
theorem yc97_31 : block (columnOK true (flip 97) yv0 ws angular97) 31 1 = true := by decide +kernel
theorem yc97_32 : block (columnOK true (flip 97) yv0 ws angular97) 32 1 = true := by decide +kernel
theorem yc97_33 : block (columnOK true (flip 97) yv0 ws angular97) 33 1 = true := by decide +kernel
theorem yc97_34 : block (columnOK true (flip 97) yv0 ws angular97) 34 1 = true := by decide +kernel
theorem yc97_35 : block (columnOK true (flip 97) yv0 ws angular97) 35 1 = true := by decide +kernel
theorem yc97_36 : block (columnOK true (flip 97) yv0 ws angular97) 36 1 = true := by decide +kernel
theorem yc97_37 : block (columnOK true (flip 97) yv0 ws angular97) 37 1 = true := by decide +kernel
theorem yc97_38 : block (columnOK true (flip 97) yv0 ws angular97) 38 1 = true := by decide +kernel
theorem yc97_39 : block (columnOK true (flip 97) yv0 ws angular97) 39 1 = true := by decide +kernel
theorem yc97_40 : block (columnOK true (flip 97) yv0 ws angular97) 40 1 = true := by decide +kernel
theorem yc97_41 : block (columnOK true (flip 97) yv0 ws angular97) 41 1 = true := by decide +kernel
theorem yc97_42 : block (columnOK true (flip 97) yv0 ws angular97) 42 1 = true := by decide +kernel
theorem yc97_43 : block (columnOK true (flip 97) yv0 ws angular97) 43 1 = true := by decide +kernel
theorem yc97_44 : block (columnOK true (flip 97) yv0 ws angular97) 44 1 = true := by decide +kernel
theorem yc97_45 : block (columnOK true (flip 97) yv0 ws angular97) 45 1 = true := by decide +kernel
theorem yc97_46 : block (columnOK true (flip 97) yv0 ws angular97) 46 1 = true := by decide +kernel
theorem yc97_47 : block (columnOK true (flip 97) yv0 ws angular97) 47 1 = true := by decide +kernel
theorem yc97_48 : block (columnOK true (flip 97) yv0 ws angular97) 48 1 = true := by decide +kernel
theorem yc97_49 : block (columnOK true (flip 97) yv0 ws angular97) 49 1 = true := by decide +kernel
theorem yc97_50 : block (columnOK true (flip 97) yv0 ws angular97) 50 1 = true := by decide +kernel
theorem yc97_51 : block (columnOK true (flip 97) yv0 ws angular97) 51 1 = true := by decide +kernel
theorem yc97_52 : block (columnOK true (flip 97) yv0 ws angular97) 52 1 = true := by decide +kernel
theorem yc97_53 : block (columnOK true (flip 97) yv0 ws angular97) 53 1 = true := by decide +kernel
theorem yc97_54 : block (columnOK true (flip 97) yv0 ws angular97) 54 1 = true := by decide +kernel
theorem yc97_55 : block (columnOK true (flip 97) yv0 ws angular97) 55 1 = true := by decide +kernel
theorem yc97_56 : block (columnOK true (flip 97) yv0 ws angular97) 56 1 = true := by decide +kernel
theorem yc97_57 : block (columnOK true (flip 97) yv0 ws angular97) 57 1 = true := by decide +kernel
theorem yc97_58 : block (columnOK true (flip 97) yv0 ws angular97) 58 1 = true := by decide +kernel
theorem yc97_59 : block (columnOK true (flip 97) yv0 ws angular97) 59 1 = true := by decide +kernel
theorem yc97_60 : block (columnOK true (flip 97) yv0 ws angular97) 60 1 = true := by decide +kernel
theorem yc97 : every (columnOK true (flip 97) yv0 ws angular97) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc97_0 yc97_1 rfl rfl) yc97_2 rfl rfl) yc97_3 rfl rfl) yc97_4 rfl rfl) yc97_5 rfl rfl) yc97_6 rfl rfl) yc97_7 rfl rfl) yc97_8 rfl rfl) yc97_9 rfl rfl) yc97_10 rfl rfl) yc97_11 rfl rfl) yc97_12 rfl rfl) yc97_13 rfl rfl) yc97_14 rfl rfl) yc97_15 rfl rfl) yc97_16 rfl rfl) yc97_17 rfl rfl) yc97_18 rfl rfl) yc97_19 rfl rfl) yc97_20 rfl rfl) yc97_21 rfl rfl) yc97_22 rfl rfl) yc97_23 rfl rfl) yc97_24 rfl rfl) yc97_25 rfl rfl) yc97_26 rfl rfl) yc97_27 rfl rfl) yc97_28 rfl rfl) yc97_29 rfl rfl) yc97_30 rfl rfl) yc97_31 rfl rfl) yc97_32 rfl rfl) yc97_33 rfl rfl) yc97_34 rfl rfl) yc97_35 rfl rfl) yc97_36 rfl rfl) yc97_37 rfl rfl) yc97_38 rfl rfl) yc97_39 rfl rfl) yc97_40 rfl rfl) yc97_41 rfl rfl) yc97_42 rfl rfl) yc97_43 rfl rfl) yc97_44 rfl rfl) yc97_45 rfl rfl) yc97_46 rfl rfl) yc97_47 rfl rfl) yc97_48 rfl rfl) yc97_49 rfl rfl) yc97_50 rfl rfl) yc97_51 rfl rfl) yc97_52 rfl rfl) yc97_53 rfl rfl) yc97_54 rfl rfl) yc97_55 rfl rfl) yc97_56 rfl rfl) yc97_57 rfl rfl) yc97_58 rfl rfl) yc97_59 rfl rfl) yc97_60 rfl rfl)
theorem yl97 : link 1026 true (flip 97) (read b0) yv0 ws angular97 = true :=
  linkFull yt0 yc97 (by decide +kernel)
theorem mid97 : intermediateOK angular97 = true := by decide +kernel
