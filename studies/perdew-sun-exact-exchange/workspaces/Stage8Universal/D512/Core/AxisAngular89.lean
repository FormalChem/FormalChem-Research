import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a89 : Data := yReal 89
def b89 : Data := yImag 89
theorem yr89_0 : block (angChecks 89 a89 b89) 0 34 = true := angBlock_to_block 89 a89 b89 0 34 (by decide +kernel)
theorem yr89_1 : block (angChecks 89 a89 b89) 34 34 = true := angBlock_to_block 89 a89 b89 34 34 (by decide +kernel)
theorem yr89_2 : block (angChecks 89 a89 b89) 68 34 = true := angBlock_to_block 89 a89 b89 68 34 (by decide +kernel)
theorem yr89_3 : block (angChecks 89 a89 b89) 102 34 = true := angBlock_to_block 89 a89 b89 102 34 (by decide +kernel)
theorem yr89_4 : block (angChecks 89 a89 b89) 136 34 = true := angBlock_to_block 89 a89 b89 136 34 (by decide +kernel)
theorem yr89_5 : block (angChecks 89 a89 b89) 170 34 = true := angBlock_to_block 89 a89 b89 170 34 (by decide +kernel)
theorem yr89_6 : block (angChecks 89 a89 b89) 204 34 = true := angBlock_to_block 89 a89 b89 204 34 (by decide +kernel)
theorem yr89_7 : block (angChecks 89 a89 b89) 238 34 = true := angBlock_to_block 89 a89 b89 238 34 (by decide +kernel)
theorem yr89_8 : block (angChecks 89 a89 b89) 272 34 = true := angBlock_to_block 89 a89 b89 272 34 (by decide +kernel)
theorem yr89_9 : block (angChecks 89 a89 b89) 306 34 = true := angBlock_to_block 89 a89 b89 306 34 (by decide +kernel)
theorem yr89_10 : block (angChecks 89 a89 b89) 340 34 = true := angBlock_to_block 89 a89 b89 340 34 (by decide +kernel)
theorem yr89_11 : block (angChecks 89 a89 b89) 374 34 = true := angBlock_to_block 89 a89 b89 374 34 (by decide +kernel)
theorem yr89_12 : block (angChecks 89 a89 b89) 408 34 = true := angBlock_to_block 89 a89 b89 408 34 (by decide +kernel)
theorem yr89_13 : block (angChecks 89 a89 b89) 442 34 = true := angBlock_to_block 89 a89 b89 442 34 (by decide +kernel)
theorem yr89_14 : block (angChecks 89 a89 b89) 476 34 = true := angBlock_to_block 89 a89 b89 476 34 (by decide +kernel)
theorem yr89_15 : block (angChecks 89 a89 b89) 510 34 = true := angBlock_to_block 89 a89 b89 510 34 (by decide +kernel)
theorem yr89_16 : block (angChecks 89 a89 b89) 544 34 = true := angBlock_to_block 89 a89 b89 544 34 (by decide +kernel)
theorem yr89_17 : block (angChecks 89 a89 b89) 578 34 = true := angBlock_to_block 89 a89 b89 578 34 (by decide +kernel)
theorem yr89_18 : block (angChecks 89 a89 b89) 612 34 = true := angBlock_to_block 89 a89 b89 612 34 (by decide +kernel)
theorem yr89_19 : block (angChecks 89 a89 b89) 646 34 = true := angBlock_to_block 89 a89 b89 646 34 (by decide +kernel)
theorem yr89_20 : block (angChecks 89 a89 b89) 680 34 = true := angBlock_to_block 89 a89 b89 680 34 (by decide +kernel)
theorem yr89_21 : block (angChecks 89 a89 b89) 714 34 = true := angBlock_to_block 89 a89 b89 714 34 (by decide +kernel)
theorem yr89_22 : block (angChecks 89 a89 b89) 748 34 = true := angBlock_to_block 89 a89 b89 748 34 (by decide +kernel)
theorem yr89_23 : block (angChecks 89 a89 b89) 782 34 = true := angBlock_to_block 89 a89 b89 782 34 (by decide +kernel)
theorem yr89_24 : block (angChecks 89 a89 b89) 816 34 = true := angBlock_to_block 89 a89 b89 816 34 (by decide +kernel)
theorem yr89_25 : block (angChecks 89 a89 b89) 850 34 = true := angBlock_to_block 89 a89 b89 850 34 (by decide +kernel)
theorem yr89_26 : block (angChecks 89 a89 b89) 884 34 = true := angBlock_to_block 89 a89 b89 884 34 (by decide +kernel)
theorem yr89_27 : block (angChecks 89 a89 b89) 918 34 = true := angBlock_to_block 89 a89 b89 918 34 (by decide +kernel)
theorem yr89_28 : block (angChecks 89 a89 b89) 952 34 = true := angBlock_to_block 89 a89 b89 952 34 (by decide +kernel)
theorem yr89_29 : block (angChecks 89 a89 b89) 986 34 = true := angBlock_to_block 89 a89 b89 986 34 (by decide +kernel)
theorem yr89_30 : block (angChecks 89 a89 b89) 1020 6 = true := angBlock_to_block 89 a89 b89 1020 6 (by decide +kernel)
theorem yr89 : angularOK (ycell 89) (read a89) (read b89) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr89_0 yr89_1 rfl rfl) yr89_2 rfl rfl) yr89_3 rfl rfl) yr89_4 rfl rfl) yr89_5 rfl rfl) yr89_6 rfl rfl) yr89_7 rfl rfl) yr89_8 rfl rfl) yr89_9 rfl rfl) yr89_10 rfl rfl) yr89_11 rfl rfl) yr89_12 rfl rfl) yr89_13 rfl rfl) yr89_14 rfl rfl) yr89_15 rfl rfl) yr89_16 rfl rfl) yr89_17 rfl rfl) yr89_18 rfl rfl) yr89_19 rfl rfl) yr89_20 rfl rfl) yr89_21 rfl rfl) yr89_22 rfl rfl) yr89_23 rfl rfl) yr89_24 rfl rfl) yr89_25 rfl rfl) yr89_26 rfl rfl) yr89_27 rfl rfl) yr89_28 rfl rfl) yr89_29 rfl rfl) yr89_30 rfl rfl) (by decide +kernel)

def yv89 : PackedRows := yPacked 89
theorem yt89_0 : block (taylorOK (read b89) yv89) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 0 65 (by decide +kernel)
theorem yt89_1 : block (taylorOK (read b89) yv89) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 65 65 (by decide +kernel)
theorem yt89_2 : block (taylorOK (read b89) yv89) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 130 65 (by decide +kernel)
theorem yt89_3 : block (taylorOK (read b89) yv89) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 195 65 (by decide +kernel)
theorem yt89_4 : block (taylorOK (read b89) yv89) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 260 65 (by decide +kernel)
theorem yt89_5 : block (taylorOK (read b89) yv89) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 325 65 (by decide +kernel)
theorem yt89_6 : block (taylorOK (read b89) yv89) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 390 65 (by decide +kernel)
theorem yt89_7 : block (taylorOK (read b89) yv89) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 455 65 (by decide +kernel)
theorem yt89_8 : block (taylorOK (read b89) yv89) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 520 65 (by decide +kernel)
theorem yt89_9 : block (taylorOK (read b89) yv89) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 585 65 (by decide +kernel)
theorem yt89_10 : block (taylorOK (read b89) yv89) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 650 65 (by decide +kernel)
theorem yt89_11 : block (taylorOK (read b89) yv89) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 715 65 (by decide +kernel)
theorem yt89_12 : block (taylorOK (read b89) yv89) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 780 65 (by decide +kernel)
theorem yt89_13 : block (taylorOK (read b89) yv89) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 845 65 (by decide +kernel)
theorem yt89_14 : block (taylorOK (read b89) yv89) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 910 65 (by decide +kernel)
theorem yt89_15 : block (taylorOK (read b89) yv89) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b89 yv89 975 51 (by decide +kernel)
theorem yt89 : every (taylorOK (read b89) yv89) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt89_0 yt89_1 rfl rfl) yt89_2 rfl rfl) yt89_3 rfl rfl) yt89_4 rfl rfl) yt89_5 rfl rfl) yt89_6 rfl rfl) yt89_7 rfl rfl) yt89_8 rfl rfl) yt89_9 rfl rfl) yt89_10 rfl rfl) yt89_11 rfl rfl) yt89_12 rfl rfl) yt89_13 rfl rfl) yt89_14 rfl rfl) yt89_15 rfl rfl)
theorem yc89_0 : block (columnOK true (flip 89) yv89 ws angular89) 0 1 = true := by decide +kernel
theorem yc89_1 : block (columnOK true (flip 89) yv89 ws angular89) 1 1 = true := by decide +kernel
theorem yc89_2 : block (columnOK true (flip 89) yv89 ws angular89) 2 1 = true := by decide +kernel
theorem yc89_3 : block (columnOK true (flip 89) yv89 ws angular89) 3 1 = true := by decide +kernel
theorem yc89_4 : block (columnOK true (flip 89) yv89 ws angular89) 4 1 = true := by decide +kernel
theorem yc89_5 : block (columnOK true (flip 89) yv89 ws angular89) 5 1 = true := by decide +kernel
theorem yc89_6 : block (columnOK true (flip 89) yv89 ws angular89) 6 1 = true := by decide +kernel
theorem yc89_7 : block (columnOK true (flip 89) yv89 ws angular89) 7 1 = true := by decide +kernel
theorem yc89_8 : block (columnOK true (flip 89) yv89 ws angular89) 8 1 = true := by decide +kernel
theorem yc89_9 : block (columnOK true (flip 89) yv89 ws angular89) 9 1 = true := by decide +kernel
theorem yc89_10 : block (columnOK true (flip 89) yv89 ws angular89) 10 1 = true := by decide +kernel
theorem yc89_11 : block (columnOK true (flip 89) yv89 ws angular89) 11 1 = true := by decide +kernel
theorem yc89_12 : block (columnOK true (flip 89) yv89 ws angular89) 12 1 = true := by decide +kernel
theorem yc89_13 : block (columnOK true (flip 89) yv89 ws angular89) 13 1 = true := by decide +kernel
theorem yc89_14 : block (columnOK true (flip 89) yv89 ws angular89) 14 1 = true := by decide +kernel
theorem yc89_15 : block (columnOK true (flip 89) yv89 ws angular89) 15 1 = true := by decide +kernel
theorem yc89_16 : block (columnOK true (flip 89) yv89 ws angular89) 16 1 = true := by decide +kernel
theorem yc89_17 : block (columnOK true (flip 89) yv89 ws angular89) 17 1 = true := by decide +kernel
theorem yc89_18 : block (columnOK true (flip 89) yv89 ws angular89) 18 1 = true := by decide +kernel
theorem yc89_19 : block (columnOK true (flip 89) yv89 ws angular89) 19 1 = true := by decide +kernel
theorem yc89_20 : block (columnOK true (flip 89) yv89 ws angular89) 20 1 = true := by decide +kernel
theorem yc89_21 : block (columnOK true (flip 89) yv89 ws angular89) 21 1 = true := by decide +kernel
theorem yc89_22 : block (columnOK true (flip 89) yv89 ws angular89) 22 1 = true := by decide +kernel
theorem yc89_23 : block (columnOK true (flip 89) yv89 ws angular89) 23 1 = true := by decide +kernel
theorem yc89_24 : block (columnOK true (flip 89) yv89 ws angular89) 24 1 = true := by decide +kernel
theorem yc89_25 : block (columnOK true (flip 89) yv89 ws angular89) 25 1 = true := by decide +kernel
theorem yc89_26 : block (columnOK true (flip 89) yv89 ws angular89) 26 1 = true := by decide +kernel
theorem yc89_27 : block (columnOK true (flip 89) yv89 ws angular89) 27 1 = true := by decide +kernel
theorem yc89_28 : block (columnOK true (flip 89) yv89 ws angular89) 28 1 = true := by decide +kernel
theorem yc89_29 : block (columnOK true (flip 89) yv89 ws angular89) 29 1 = true := by decide +kernel
theorem yc89_30 : block (columnOK true (flip 89) yv89 ws angular89) 30 1 = true := by decide +kernel
theorem yc89_31 : block (columnOK true (flip 89) yv89 ws angular89) 31 1 = true := by decide +kernel
theorem yc89_32 : block (columnOK true (flip 89) yv89 ws angular89) 32 1 = true := by decide +kernel
theorem yc89_33 : block (columnOK true (flip 89) yv89 ws angular89) 33 1 = true := by decide +kernel
theorem yc89_34 : block (columnOK true (flip 89) yv89 ws angular89) 34 1 = true := by decide +kernel
theorem yc89_35 : block (columnOK true (flip 89) yv89 ws angular89) 35 1 = true := by decide +kernel
theorem yc89_36 : block (columnOK true (flip 89) yv89 ws angular89) 36 1 = true := by decide +kernel
theorem yc89_37 : block (columnOK true (flip 89) yv89 ws angular89) 37 1 = true := by decide +kernel
theorem yc89_38 : block (columnOK true (flip 89) yv89 ws angular89) 38 1 = true := by decide +kernel
theorem yc89_39 : block (columnOK true (flip 89) yv89 ws angular89) 39 1 = true := by decide +kernel
theorem yc89_40 : block (columnOK true (flip 89) yv89 ws angular89) 40 1 = true := by decide +kernel
theorem yc89_41 : block (columnOK true (flip 89) yv89 ws angular89) 41 1 = true := by decide +kernel
theorem yc89_42 : block (columnOK true (flip 89) yv89 ws angular89) 42 1 = true := by decide +kernel
theorem yc89_43 : block (columnOK true (flip 89) yv89 ws angular89) 43 1 = true := by decide +kernel
theorem yc89_44 : block (columnOK true (flip 89) yv89 ws angular89) 44 1 = true := by decide +kernel
theorem yc89_45 : block (columnOK true (flip 89) yv89 ws angular89) 45 1 = true := by decide +kernel
theorem yc89_46 : block (columnOK true (flip 89) yv89 ws angular89) 46 1 = true := by decide +kernel
theorem yc89_47 : block (columnOK true (flip 89) yv89 ws angular89) 47 1 = true := by decide +kernel
theorem yc89_48 : block (columnOK true (flip 89) yv89 ws angular89) 48 1 = true := by decide +kernel
theorem yc89_49 : block (columnOK true (flip 89) yv89 ws angular89) 49 1 = true := by decide +kernel
theorem yc89_50 : block (columnOK true (flip 89) yv89 ws angular89) 50 1 = true := by decide +kernel
theorem yc89_51 : block (columnOK true (flip 89) yv89 ws angular89) 51 1 = true := by decide +kernel
theorem yc89_52 : block (columnOK true (flip 89) yv89 ws angular89) 52 1 = true := by decide +kernel
theorem yc89_53 : block (columnOK true (flip 89) yv89 ws angular89) 53 1 = true := by decide +kernel
theorem yc89_54 : block (columnOK true (flip 89) yv89 ws angular89) 54 1 = true := by decide +kernel
theorem yc89_55 : block (columnOK true (flip 89) yv89 ws angular89) 55 1 = true := by decide +kernel
theorem yc89_56 : block (columnOK true (flip 89) yv89 ws angular89) 56 1 = true := by decide +kernel
theorem yc89_57 : block (columnOK true (flip 89) yv89 ws angular89) 57 1 = true := by decide +kernel
theorem yc89_58 : block (columnOK true (flip 89) yv89 ws angular89) 58 1 = true := by decide +kernel
theorem yc89_59 : block (columnOK true (flip 89) yv89 ws angular89) 59 1 = true := by decide +kernel
theorem yc89_60 : block (columnOK true (flip 89) yv89 ws angular89) 60 1 = true := by decide +kernel
theorem yc89 : every (columnOK true (flip 89) yv89 ws angular89) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc89_0 yc89_1 rfl rfl) yc89_2 rfl rfl) yc89_3 rfl rfl) yc89_4 rfl rfl) yc89_5 rfl rfl) yc89_6 rfl rfl) yc89_7 rfl rfl) yc89_8 rfl rfl) yc89_9 rfl rfl) yc89_10 rfl rfl) yc89_11 rfl rfl) yc89_12 rfl rfl) yc89_13 rfl rfl) yc89_14 rfl rfl) yc89_15 rfl rfl) yc89_16 rfl rfl) yc89_17 rfl rfl) yc89_18 rfl rfl) yc89_19 rfl rfl) yc89_20 rfl rfl) yc89_21 rfl rfl) yc89_22 rfl rfl) yc89_23 rfl rfl) yc89_24 rfl rfl) yc89_25 rfl rfl) yc89_26 rfl rfl) yc89_27 rfl rfl) yc89_28 rfl rfl) yc89_29 rfl rfl) yc89_30 rfl rfl) yc89_31 rfl rfl) yc89_32 rfl rfl) yc89_33 rfl rfl) yc89_34 rfl rfl) yc89_35 rfl rfl) yc89_36 rfl rfl) yc89_37 rfl rfl) yc89_38 rfl rfl) yc89_39 rfl rfl) yc89_40 rfl rfl) yc89_41 rfl rfl) yc89_42 rfl rfl) yc89_43 rfl rfl) yc89_44 rfl rfl) yc89_45 rfl rfl) yc89_46 rfl rfl) yc89_47 rfl rfl) yc89_48 rfl rfl) yc89_49 rfl rfl) yc89_50 rfl rfl) yc89_51 rfl rfl) yc89_52 rfl rfl) yc89_53 rfl rfl) yc89_54 rfl rfl) yc89_55 rfl rfl) yc89_56 rfl rfl) yc89_57 rfl rfl) yc89_58 rfl rfl) yc89_59 rfl rfl) yc89_60 rfl rfl)
theorem yl89 : link 1026 true (flip 89) (read b89) yv89 ws angular89 = true :=
  linkFull yt89 yc89 (by decide +kernel)
theorem mid89 : intermediateOK angular89 = true := by decide +kernel
theorem yc186_0 : block (columnOK true (flip 186) yv89 ws angular186) 0 1 = true := by decide +kernel
theorem yc186_1 : block (columnOK true (flip 186) yv89 ws angular186) 1 1 = true := by decide +kernel
theorem yc186_2 : block (columnOK true (flip 186) yv89 ws angular186) 2 1 = true := by decide +kernel
theorem yc186_3 : block (columnOK true (flip 186) yv89 ws angular186) 3 1 = true := by decide +kernel
theorem yc186_4 : block (columnOK true (flip 186) yv89 ws angular186) 4 1 = true := by decide +kernel
theorem yc186_5 : block (columnOK true (flip 186) yv89 ws angular186) 5 1 = true := by decide +kernel
theorem yc186_6 : block (columnOK true (flip 186) yv89 ws angular186) 6 1 = true := by decide +kernel
theorem yc186_7 : block (columnOK true (flip 186) yv89 ws angular186) 7 1 = true := by decide +kernel
theorem yc186_8 : block (columnOK true (flip 186) yv89 ws angular186) 8 1 = true := by decide +kernel
theorem yc186_9 : block (columnOK true (flip 186) yv89 ws angular186) 9 1 = true := by decide +kernel
theorem yc186_10 : block (columnOK true (flip 186) yv89 ws angular186) 10 1 = true := by decide +kernel
theorem yc186_11 : block (columnOK true (flip 186) yv89 ws angular186) 11 1 = true := by decide +kernel
theorem yc186_12 : block (columnOK true (flip 186) yv89 ws angular186) 12 1 = true := by decide +kernel
theorem yc186_13 : block (columnOK true (flip 186) yv89 ws angular186) 13 1 = true := by decide +kernel
theorem yc186_14 : block (columnOK true (flip 186) yv89 ws angular186) 14 1 = true := by decide +kernel
theorem yc186_15 : block (columnOK true (flip 186) yv89 ws angular186) 15 1 = true := by decide +kernel
theorem yc186_16 : block (columnOK true (flip 186) yv89 ws angular186) 16 1 = true := by decide +kernel
theorem yc186_17 : block (columnOK true (flip 186) yv89 ws angular186) 17 1 = true := by decide +kernel
theorem yc186_18 : block (columnOK true (flip 186) yv89 ws angular186) 18 1 = true := by decide +kernel
theorem yc186_19 : block (columnOK true (flip 186) yv89 ws angular186) 19 1 = true := by decide +kernel
theorem yc186_20 : block (columnOK true (flip 186) yv89 ws angular186) 20 1 = true := by decide +kernel
theorem yc186_21 : block (columnOK true (flip 186) yv89 ws angular186) 21 1 = true := by decide +kernel
theorem yc186_22 : block (columnOK true (flip 186) yv89 ws angular186) 22 1 = true := by decide +kernel
theorem yc186_23 : block (columnOK true (flip 186) yv89 ws angular186) 23 1 = true := by decide +kernel
theorem yc186_24 : block (columnOK true (flip 186) yv89 ws angular186) 24 1 = true := by decide +kernel
theorem yc186_25 : block (columnOK true (flip 186) yv89 ws angular186) 25 1 = true := by decide +kernel
theorem yc186_26 : block (columnOK true (flip 186) yv89 ws angular186) 26 1 = true := by decide +kernel
theorem yc186_27 : block (columnOK true (flip 186) yv89 ws angular186) 27 1 = true := by decide +kernel
theorem yc186_28 : block (columnOK true (flip 186) yv89 ws angular186) 28 1 = true := by decide +kernel
theorem yc186_29 : block (columnOK true (flip 186) yv89 ws angular186) 29 1 = true := by decide +kernel
theorem yc186_30 : block (columnOK true (flip 186) yv89 ws angular186) 30 1 = true := by decide +kernel
theorem yc186_31 : block (columnOK true (flip 186) yv89 ws angular186) 31 1 = true := by decide +kernel
theorem yc186_32 : block (columnOK true (flip 186) yv89 ws angular186) 32 1 = true := by decide +kernel
theorem yc186_33 : block (columnOK true (flip 186) yv89 ws angular186) 33 1 = true := by decide +kernel
theorem yc186_34 : block (columnOK true (flip 186) yv89 ws angular186) 34 1 = true := by decide +kernel
theorem yc186_35 : block (columnOK true (flip 186) yv89 ws angular186) 35 1 = true := by decide +kernel
theorem yc186_36 : block (columnOK true (flip 186) yv89 ws angular186) 36 1 = true := by decide +kernel
theorem yc186_37 : block (columnOK true (flip 186) yv89 ws angular186) 37 1 = true := by decide +kernel
theorem yc186_38 : block (columnOK true (flip 186) yv89 ws angular186) 38 1 = true := by decide +kernel
theorem yc186_39 : block (columnOK true (flip 186) yv89 ws angular186) 39 1 = true := by decide +kernel
theorem yc186_40 : block (columnOK true (flip 186) yv89 ws angular186) 40 1 = true := by decide +kernel
theorem yc186_41 : block (columnOK true (flip 186) yv89 ws angular186) 41 1 = true := by decide +kernel
theorem yc186_42 : block (columnOK true (flip 186) yv89 ws angular186) 42 1 = true := by decide +kernel
theorem yc186_43 : block (columnOK true (flip 186) yv89 ws angular186) 43 1 = true := by decide +kernel
theorem yc186_44 : block (columnOK true (flip 186) yv89 ws angular186) 44 1 = true := by decide +kernel
theorem yc186_45 : block (columnOK true (flip 186) yv89 ws angular186) 45 1 = true := by decide +kernel
theorem yc186_46 : block (columnOK true (flip 186) yv89 ws angular186) 46 1 = true := by decide +kernel
theorem yc186_47 : block (columnOK true (flip 186) yv89 ws angular186) 47 1 = true := by decide +kernel
theorem yc186_48 : block (columnOK true (flip 186) yv89 ws angular186) 48 1 = true := by decide +kernel
theorem yc186_49 : block (columnOK true (flip 186) yv89 ws angular186) 49 1 = true := by decide +kernel
theorem yc186_50 : block (columnOK true (flip 186) yv89 ws angular186) 50 1 = true := by decide +kernel
theorem yc186_51 : block (columnOK true (flip 186) yv89 ws angular186) 51 1 = true := by decide +kernel
theorem yc186_52 : block (columnOK true (flip 186) yv89 ws angular186) 52 1 = true := by decide +kernel
theorem yc186_53 : block (columnOK true (flip 186) yv89 ws angular186) 53 1 = true := by decide +kernel
theorem yc186_54 : block (columnOK true (flip 186) yv89 ws angular186) 54 1 = true := by decide +kernel
theorem yc186_55 : block (columnOK true (flip 186) yv89 ws angular186) 55 1 = true := by decide +kernel
theorem yc186_56 : block (columnOK true (flip 186) yv89 ws angular186) 56 1 = true := by decide +kernel
theorem yc186_57 : block (columnOK true (flip 186) yv89 ws angular186) 57 1 = true := by decide +kernel
theorem yc186_58 : block (columnOK true (flip 186) yv89 ws angular186) 58 1 = true := by decide +kernel
theorem yc186_59 : block (columnOK true (flip 186) yv89 ws angular186) 59 1 = true := by decide +kernel
theorem yc186_60 : block (columnOK true (flip 186) yv89 ws angular186) 60 1 = true := by decide +kernel
theorem yc186 : every (columnOK true (flip 186) yv89 ws angular186) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc186_0 yc186_1 rfl rfl) yc186_2 rfl rfl) yc186_3 rfl rfl) yc186_4 rfl rfl) yc186_5 rfl rfl) yc186_6 rfl rfl) yc186_7 rfl rfl) yc186_8 rfl rfl) yc186_9 rfl rfl) yc186_10 rfl rfl) yc186_11 rfl rfl) yc186_12 rfl rfl) yc186_13 rfl rfl) yc186_14 rfl rfl) yc186_15 rfl rfl) yc186_16 rfl rfl) yc186_17 rfl rfl) yc186_18 rfl rfl) yc186_19 rfl rfl) yc186_20 rfl rfl) yc186_21 rfl rfl) yc186_22 rfl rfl) yc186_23 rfl rfl) yc186_24 rfl rfl) yc186_25 rfl rfl) yc186_26 rfl rfl) yc186_27 rfl rfl) yc186_28 rfl rfl) yc186_29 rfl rfl) yc186_30 rfl rfl) yc186_31 rfl rfl) yc186_32 rfl rfl) yc186_33 rfl rfl) yc186_34 rfl rfl) yc186_35 rfl rfl) yc186_36 rfl rfl) yc186_37 rfl rfl) yc186_38 rfl rfl) yc186_39 rfl rfl) yc186_40 rfl rfl) yc186_41 rfl rfl) yc186_42 rfl rfl) yc186_43 rfl rfl) yc186_44 rfl rfl) yc186_45 rfl rfl) yc186_46 rfl rfl) yc186_47 rfl rfl) yc186_48 rfl rfl) yc186_49 rfl rfl) yc186_50 rfl rfl) yc186_51 rfl rfl) yc186_52 rfl rfl) yc186_53 rfl rfl) yc186_54 rfl rfl) yc186_55 rfl rfl) yc186_56 rfl rfl) yc186_57 rfl rfl) yc186_58 rfl rfl) yc186_59 rfl rfl) yc186_60 rfl rfl)
theorem yl186 : link 1026 true (flip 186) (read b89) yv89 ws angular186 = true :=
  linkFull yt89 yc186 (by decide +kernel)
theorem mid186 : intermediateOK angular186 = true := by decide +kernel
