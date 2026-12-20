import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a9 : Data := yReal 9
def b9 : Data := yImag 9
theorem yr9_0 : block (angChecks 9 a9 b9) 0 34 = true := angBlock_to_block 9 a9 b9 0 34 (by decide +kernel)
theorem yr9_1 : block (angChecks 9 a9 b9) 34 34 = true := angBlock_to_block 9 a9 b9 34 34 (by decide +kernel)
theorem yr9_2 : block (angChecks 9 a9 b9) 68 34 = true := angBlock_to_block 9 a9 b9 68 34 (by decide +kernel)
theorem yr9_3 : block (angChecks 9 a9 b9) 102 34 = true := angBlock_to_block 9 a9 b9 102 34 (by decide +kernel)
theorem yr9_4 : block (angChecks 9 a9 b9) 136 34 = true := angBlock_to_block 9 a9 b9 136 34 (by decide +kernel)
theorem yr9_5 : block (angChecks 9 a9 b9) 170 34 = true := angBlock_to_block 9 a9 b9 170 34 (by decide +kernel)
theorem yr9_6 : block (angChecks 9 a9 b9) 204 34 = true := angBlock_to_block 9 a9 b9 204 34 (by decide +kernel)
theorem yr9_7 : block (angChecks 9 a9 b9) 238 34 = true := angBlock_to_block 9 a9 b9 238 34 (by decide +kernel)
theorem yr9_8 : block (angChecks 9 a9 b9) 272 34 = true := angBlock_to_block 9 a9 b9 272 34 (by decide +kernel)
theorem yr9_9 : block (angChecks 9 a9 b9) 306 34 = true := angBlock_to_block 9 a9 b9 306 34 (by decide +kernel)
theorem yr9_10 : block (angChecks 9 a9 b9) 340 34 = true := angBlock_to_block 9 a9 b9 340 34 (by decide +kernel)
theorem yr9_11 : block (angChecks 9 a9 b9) 374 34 = true := angBlock_to_block 9 a9 b9 374 34 (by decide +kernel)
theorem yr9_12 : block (angChecks 9 a9 b9) 408 34 = true := angBlock_to_block 9 a9 b9 408 34 (by decide +kernel)
theorem yr9_13 : block (angChecks 9 a9 b9) 442 34 = true := angBlock_to_block 9 a9 b9 442 34 (by decide +kernel)
theorem yr9_14 : block (angChecks 9 a9 b9) 476 34 = true := angBlock_to_block 9 a9 b9 476 34 (by decide +kernel)
theorem yr9_15 : block (angChecks 9 a9 b9) 510 34 = true := angBlock_to_block 9 a9 b9 510 34 (by decide +kernel)
theorem yr9_16 : block (angChecks 9 a9 b9) 544 34 = true := angBlock_to_block 9 a9 b9 544 34 (by decide +kernel)
theorem yr9_17 : block (angChecks 9 a9 b9) 578 34 = true := angBlock_to_block 9 a9 b9 578 34 (by decide +kernel)
theorem yr9_18 : block (angChecks 9 a9 b9) 612 34 = true := angBlock_to_block 9 a9 b9 612 34 (by decide +kernel)
theorem yr9_19 : block (angChecks 9 a9 b9) 646 34 = true := angBlock_to_block 9 a9 b9 646 34 (by decide +kernel)
theorem yr9_20 : block (angChecks 9 a9 b9) 680 34 = true := angBlock_to_block 9 a9 b9 680 34 (by decide +kernel)
theorem yr9_21 : block (angChecks 9 a9 b9) 714 34 = true := angBlock_to_block 9 a9 b9 714 34 (by decide +kernel)
theorem yr9_22 : block (angChecks 9 a9 b9) 748 34 = true := angBlock_to_block 9 a9 b9 748 34 (by decide +kernel)
theorem yr9_23 : block (angChecks 9 a9 b9) 782 34 = true := angBlock_to_block 9 a9 b9 782 34 (by decide +kernel)
theorem yr9_24 : block (angChecks 9 a9 b9) 816 34 = true := angBlock_to_block 9 a9 b9 816 34 (by decide +kernel)
theorem yr9_25 : block (angChecks 9 a9 b9) 850 34 = true := angBlock_to_block 9 a9 b9 850 34 (by decide +kernel)
theorem yr9_26 : block (angChecks 9 a9 b9) 884 34 = true := angBlock_to_block 9 a9 b9 884 34 (by decide +kernel)
theorem yr9_27 : block (angChecks 9 a9 b9) 918 34 = true := angBlock_to_block 9 a9 b9 918 34 (by decide +kernel)
theorem yr9_28 : block (angChecks 9 a9 b9) 952 34 = true := angBlock_to_block 9 a9 b9 952 34 (by decide +kernel)
theorem yr9_29 : block (angChecks 9 a9 b9) 986 34 = true := angBlock_to_block 9 a9 b9 986 34 (by decide +kernel)
theorem yr9_30 : block (angChecks 9 a9 b9) 1020 6 = true := angBlock_to_block 9 a9 b9 1020 6 (by decide +kernel)
theorem yr9 : angularOK (ycell 9) (read a9) (read b9) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr9_0 yr9_1 rfl rfl) yr9_2 rfl rfl) yr9_3 rfl rfl) yr9_4 rfl rfl) yr9_5 rfl rfl) yr9_6 rfl rfl) yr9_7 rfl rfl) yr9_8 rfl rfl) yr9_9 rfl rfl) yr9_10 rfl rfl) yr9_11 rfl rfl) yr9_12 rfl rfl) yr9_13 rfl rfl) yr9_14 rfl rfl) yr9_15 rfl rfl) yr9_16 rfl rfl) yr9_17 rfl rfl) yr9_18 rfl rfl) yr9_19 rfl rfl) yr9_20 rfl rfl) yr9_21 rfl rfl) yr9_22 rfl rfl) yr9_23 rfl rfl) yr9_24 rfl rfl) yr9_25 rfl rfl) yr9_26 rfl rfl) yr9_27 rfl rfl) yr9_28 rfl rfl) yr9_29 rfl rfl) yr9_30 rfl rfl) (by decide +kernel)

def yv9 : PackedRows := yPacked 9
theorem yt9_0 : block (taylorOK (read b9) yv9) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 0 65 (by decide +kernel)
theorem yt9_1 : block (taylorOK (read b9) yv9) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 65 65 (by decide +kernel)
theorem yt9_2 : block (taylorOK (read b9) yv9) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 130 65 (by decide +kernel)
theorem yt9_3 : block (taylorOK (read b9) yv9) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 195 65 (by decide +kernel)
theorem yt9_4 : block (taylorOK (read b9) yv9) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 260 65 (by decide +kernel)
theorem yt9_5 : block (taylorOK (read b9) yv9) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 325 65 (by decide +kernel)
theorem yt9_6 : block (taylorOK (read b9) yv9) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 390 65 (by decide +kernel)
theorem yt9_7 : block (taylorOK (read b9) yv9) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 455 65 (by decide +kernel)
theorem yt9_8 : block (taylorOK (read b9) yv9) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 520 65 (by decide +kernel)
theorem yt9_9 : block (taylorOK (read b9) yv9) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 585 65 (by decide +kernel)
theorem yt9_10 : block (taylorOK (read b9) yv9) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 650 65 (by decide +kernel)
theorem yt9_11 : block (taylorOK (read b9) yv9) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 715 65 (by decide +kernel)
theorem yt9_12 : block (taylorOK (read b9) yv9) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 780 65 (by decide +kernel)
theorem yt9_13 : block (taylorOK (read b9) yv9) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 845 65 (by decide +kernel)
theorem yt9_14 : block (taylorOK (read b9) yv9) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 910 65 (by decide +kernel)
theorem yt9_15 : block (taylorOK (read b9) yv9) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b9 yv9 975 51 (by decide +kernel)
theorem yt9 : every (taylorOK (read b9) yv9) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt9_0 yt9_1 rfl rfl) yt9_2 rfl rfl) yt9_3 rfl rfl) yt9_4 rfl rfl) yt9_5 rfl rfl) yt9_6 rfl rfl) yt9_7 rfl rfl) yt9_8 rfl rfl) yt9_9 rfl rfl) yt9_10 rfl rfl) yt9_11 rfl rfl) yt9_12 rfl rfl) yt9_13 rfl rfl) yt9_14 rfl rfl) yt9_15 rfl rfl)
theorem yc9_0 : block (columnOK true (flip 9) yv9 ws angular9) 0 1 = true := by decide +kernel
theorem yc9_1 : block (columnOK true (flip 9) yv9 ws angular9) 1 1 = true := by decide +kernel
theorem yc9_2 : block (columnOK true (flip 9) yv9 ws angular9) 2 1 = true := by decide +kernel
theorem yc9_3 : block (columnOK true (flip 9) yv9 ws angular9) 3 1 = true := by decide +kernel
theorem yc9_4 : block (columnOK true (flip 9) yv9 ws angular9) 4 1 = true := by decide +kernel
theorem yc9_5 : block (columnOK true (flip 9) yv9 ws angular9) 5 1 = true := by decide +kernel
theorem yc9_6 : block (columnOK true (flip 9) yv9 ws angular9) 6 1 = true := by decide +kernel
theorem yc9_7 : block (columnOK true (flip 9) yv9 ws angular9) 7 1 = true := by decide +kernel
theorem yc9_8 : block (columnOK true (flip 9) yv9 ws angular9) 8 1 = true := by decide +kernel
theorem yc9_9 : block (columnOK true (flip 9) yv9 ws angular9) 9 1 = true := by decide +kernel
theorem yc9_10 : block (columnOK true (flip 9) yv9 ws angular9) 10 1 = true := by decide +kernel
theorem yc9_11 : block (columnOK true (flip 9) yv9 ws angular9) 11 1 = true := by decide +kernel
theorem yc9_12 : block (columnOK true (flip 9) yv9 ws angular9) 12 1 = true := by decide +kernel
theorem yc9_13 : block (columnOK true (flip 9) yv9 ws angular9) 13 1 = true := by decide +kernel
theorem yc9_14 : block (columnOK true (flip 9) yv9 ws angular9) 14 1 = true := by decide +kernel
theorem yc9_15 : block (columnOK true (flip 9) yv9 ws angular9) 15 1 = true := by decide +kernel
theorem yc9_16 : block (columnOK true (flip 9) yv9 ws angular9) 16 1 = true := by decide +kernel
theorem yc9_17 : block (columnOK true (flip 9) yv9 ws angular9) 17 1 = true := by decide +kernel
theorem yc9_18 : block (columnOK true (flip 9) yv9 ws angular9) 18 1 = true := by decide +kernel
theorem yc9_19 : block (columnOK true (flip 9) yv9 ws angular9) 19 1 = true := by decide +kernel
theorem yc9_20 : block (columnOK true (flip 9) yv9 ws angular9) 20 1 = true := by decide +kernel
theorem yc9_21 : block (columnOK true (flip 9) yv9 ws angular9) 21 1 = true := by decide +kernel
theorem yc9_22 : block (columnOK true (flip 9) yv9 ws angular9) 22 1 = true := by decide +kernel
theorem yc9_23 : block (columnOK true (flip 9) yv9 ws angular9) 23 1 = true := by decide +kernel
theorem yc9_24 : block (columnOK true (flip 9) yv9 ws angular9) 24 1 = true := by decide +kernel
theorem yc9_25 : block (columnOK true (flip 9) yv9 ws angular9) 25 1 = true := by decide +kernel
theorem yc9_26 : block (columnOK true (flip 9) yv9 ws angular9) 26 1 = true := by decide +kernel
theorem yc9_27 : block (columnOK true (flip 9) yv9 ws angular9) 27 1 = true := by decide +kernel
theorem yc9_28 : block (columnOK true (flip 9) yv9 ws angular9) 28 1 = true := by decide +kernel
theorem yc9_29 : block (columnOK true (flip 9) yv9 ws angular9) 29 1 = true := by decide +kernel
theorem yc9_30 : block (columnOK true (flip 9) yv9 ws angular9) 30 1 = true := by decide +kernel
theorem yc9_31 : block (columnOK true (flip 9) yv9 ws angular9) 31 1 = true := by decide +kernel
theorem yc9_32 : block (columnOK true (flip 9) yv9 ws angular9) 32 1 = true := by decide +kernel
theorem yc9_33 : block (columnOK true (flip 9) yv9 ws angular9) 33 1 = true := by decide +kernel
theorem yc9_34 : block (columnOK true (flip 9) yv9 ws angular9) 34 1 = true := by decide +kernel
theorem yc9_35 : block (columnOK true (flip 9) yv9 ws angular9) 35 1 = true := by decide +kernel
theorem yc9_36 : block (columnOK true (flip 9) yv9 ws angular9) 36 1 = true := by decide +kernel
theorem yc9_37 : block (columnOK true (flip 9) yv9 ws angular9) 37 1 = true := by decide +kernel
theorem yc9_38 : block (columnOK true (flip 9) yv9 ws angular9) 38 1 = true := by decide +kernel
theorem yc9_39 : block (columnOK true (flip 9) yv9 ws angular9) 39 1 = true := by decide +kernel
theorem yc9_40 : block (columnOK true (flip 9) yv9 ws angular9) 40 1 = true := by decide +kernel
theorem yc9_41 : block (columnOK true (flip 9) yv9 ws angular9) 41 1 = true := by decide +kernel
theorem yc9_42 : block (columnOK true (flip 9) yv9 ws angular9) 42 1 = true := by decide +kernel
theorem yc9_43 : block (columnOK true (flip 9) yv9 ws angular9) 43 1 = true := by decide +kernel
theorem yc9_44 : block (columnOK true (flip 9) yv9 ws angular9) 44 1 = true := by decide +kernel
theorem yc9_45 : block (columnOK true (flip 9) yv9 ws angular9) 45 1 = true := by decide +kernel
theorem yc9_46 : block (columnOK true (flip 9) yv9 ws angular9) 46 1 = true := by decide +kernel
theorem yc9_47 : block (columnOK true (flip 9) yv9 ws angular9) 47 1 = true := by decide +kernel
theorem yc9_48 : block (columnOK true (flip 9) yv9 ws angular9) 48 1 = true := by decide +kernel
theorem yc9_49 : block (columnOK true (flip 9) yv9 ws angular9) 49 1 = true := by decide +kernel
theorem yc9_50 : block (columnOK true (flip 9) yv9 ws angular9) 50 1 = true := by decide +kernel
theorem yc9_51 : block (columnOK true (flip 9) yv9 ws angular9) 51 1 = true := by decide +kernel
theorem yc9_52 : block (columnOK true (flip 9) yv9 ws angular9) 52 1 = true := by decide +kernel
theorem yc9_53 : block (columnOK true (flip 9) yv9 ws angular9) 53 1 = true := by decide +kernel
theorem yc9_54 : block (columnOK true (flip 9) yv9 ws angular9) 54 1 = true := by decide +kernel
theorem yc9_55 : block (columnOK true (flip 9) yv9 ws angular9) 55 1 = true := by decide +kernel
theorem yc9_56 : block (columnOK true (flip 9) yv9 ws angular9) 56 1 = true := by decide +kernel
theorem yc9_57 : block (columnOK true (flip 9) yv9 ws angular9) 57 1 = true := by decide +kernel
theorem yc9_58 : block (columnOK true (flip 9) yv9 ws angular9) 58 1 = true := by decide +kernel
theorem yc9_59 : block (columnOK true (flip 9) yv9 ws angular9) 59 1 = true := by decide +kernel
theorem yc9_60 : block (columnOK true (flip 9) yv9 ws angular9) 60 1 = true := by decide +kernel
theorem yc9 : every (columnOK true (flip 9) yv9 ws angular9) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc9_0 yc9_1 rfl rfl) yc9_2 rfl rfl) yc9_3 rfl rfl) yc9_4 rfl rfl) yc9_5 rfl rfl) yc9_6 rfl rfl) yc9_7 rfl rfl) yc9_8 rfl rfl) yc9_9 rfl rfl) yc9_10 rfl rfl) yc9_11 rfl rfl) yc9_12 rfl rfl) yc9_13 rfl rfl) yc9_14 rfl rfl) yc9_15 rfl rfl) yc9_16 rfl rfl) yc9_17 rfl rfl) yc9_18 rfl rfl) yc9_19 rfl rfl) yc9_20 rfl rfl) yc9_21 rfl rfl) yc9_22 rfl rfl) yc9_23 rfl rfl) yc9_24 rfl rfl) yc9_25 rfl rfl) yc9_26 rfl rfl) yc9_27 rfl rfl) yc9_28 rfl rfl) yc9_29 rfl rfl) yc9_30 rfl rfl) yc9_31 rfl rfl) yc9_32 rfl rfl) yc9_33 rfl rfl) yc9_34 rfl rfl) yc9_35 rfl rfl) yc9_36 rfl rfl) yc9_37 rfl rfl) yc9_38 rfl rfl) yc9_39 rfl rfl) yc9_40 rfl rfl) yc9_41 rfl rfl) yc9_42 rfl rfl) yc9_43 rfl rfl) yc9_44 rfl rfl) yc9_45 rfl rfl) yc9_46 rfl rfl) yc9_47 rfl rfl) yc9_48 rfl rfl) yc9_49 rfl rfl) yc9_50 rfl rfl) yc9_51 rfl rfl) yc9_52 rfl rfl) yc9_53 rfl rfl) yc9_54 rfl rfl) yc9_55 rfl rfl) yc9_56 rfl rfl) yc9_57 rfl rfl) yc9_58 rfl rfl) yc9_59 rfl rfl) yc9_60 rfl rfl)
theorem yl9 : link 1026 true (flip 9) (read b9) yv9 ws angular9 = true :=
  linkFull yt9 yc9 (by decide +kernel)
theorem mid9 : intermediateOK angular9 = true := by decide +kernel
theorem yc106_0 : block (columnOK true (flip 106) yv9 ws angular106) 0 1 = true := by decide +kernel
theorem yc106_1 : block (columnOK true (flip 106) yv9 ws angular106) 1 1 = true := by decide +kernel
theorem yc106_2 : block (columnOK true (flip 106) yv9 ws angular106) 2 1 = true := by decide +kernel
theorem yc106_3 : block (columnOK true (flip 106) yv9 ws angular106) 3 1 = true := by decide +kernel
theorem yc106_4 : block (columnOK true (flip 106) yv9 ws angular106) 4 1 = true := by decide +kernel
theorem yc106_5 : block (columnOK true (flip 106) yv9 ws angular106) 5 1 = true := by decide +kernel
theorem yc106_6 : block (columnOK true (flip 106) yv9 ws angular106) 6 1 = true := by decide +kernel
theorem yc106_7 : block (columnOK true (flip 106) yv9 ws angular106) 7 1 = true := by decide +kernel
theorem yc106_8 : block (columnOK true (flip 106) yv9 ws angular106) 8 1 = true := by decide +kernel
theorem yc106_9 : block (columnOK true (flip 106) yv9 ws angular106) 9 1 = true := by decide +kernel
theorem yc106_10 : block (columnOK true (flip 106) yv9 ws angular106) 10 1 = true := by decide +kernel
theorem yc106_11 : block (columnOK true (flip 106) yv9 ws angular106) 11 1 = true := by decide +kernel
theorem yc106_12 : block (columnOK true (flip 106) yv9 ws angular106) 12 1 = true := by decide +kernel
theorem yc106_13 : block (columnOK true (flip 106) yv9 ws angular106) 13 1 = true := by decide +kernel
theorem yc106_14 : block (columnOK true (flip 106) yv9 ws angular106) 14 1 = true := by decide +kernel
theorem yc106_15 : block (columnOK true (flip 106) yv9 ws angular106) 15 1 = true := by decide +kernel
theorem yc106_16 : block (columnOK true (flip 106) yv9 ws angular106) 16 1 = true := by decide +kernel
theorem yc106_17 : block (columnOK true (flip 106) yv9 ws angular106) 17 1 = true := by decide +kernel
theorem yc106_18 : block (columnOK true (flip 106) yv9 ws angular106) 18 1 = true := by decide +kernel
theorem yc106_19 : block (columnOK true (flip 106) yv9 ws angular106) 19 1 = true := by decide +kernel
theorem yc106_20 : block (columnOK true (flip 106) yv9 ws angular106) 20 1 = true := by decide +kernel
theorem yc106_21 : block (columnOK true (flip 106) yv9 ws angular106) 21 1 = true := by decide +kernel
theorem yc106_22 : block (columnOK true (flip 106) yv9 ws angular106) 22 1 = true := by decide +kernel
theorem yc106_23 : block (columnOK true (flip 106) yv9 ws angular106) 23 1 = true := by decide +kernel
theorem yc106_24 : block (columnOK true (flip 106) yv9 ws angular106) 24 1 = true := by decide +kernel
theorem yc106_25 : block (columnOK true (flip 106) yv9 ws angular106) 25 1 = true := by decide +kernel
theorem yc106_26 : block (columnOK true (flip 106) yv9 ws angular106) 26 1 = true := by decide +kernel
theorem yc106_27 : block (columnOK true (flip 106) yv9 ws angular106) 27 1 = true := by decide +kernel
theorem yc106_28 : block (columnOK true (flip 106) yv9 ws angular106) 28 1 = true := by decide +kernel
theorem yc106_29 : block (columnOK true (flip 106) yv9 ws angular106) 29 1 = true := by decide +kernel
theorem yc106_30 : block (columnOK true (flip 106) yv9 ws angular106) 30 1 = true := by decide +kernel
theorem yc106_31 : block (columnOK true (flip 106) yv9 ws angular106) 31 1 = true := by decide +kernel
theorem yc106_32 : block (columnOK true (flip 106) yv9 ws angular106) 32 1 = true := by decide +kernel
theorem yc106_33 : block (columnOK true (flip 106) yv9 ws angular106) 33 1 = true := by decide +kernel
theorem yc106_34 : block (columnOK true (flip 106) yv9 ws angular106) 34 1 = true := by decide +kernel
theorem yc106_35 : block (columnOK true (flip 106) yv9 ws angular106) 35 1 = true := by decide +kernel
theorem yc106_36 : block (columnOK true (flip 106) yv9 ws angular106) 36 1 = true := by decide +kernel
theorem yc106_37 : block (columnOK true (flip 106) yv9 ws angular106) 37 1 = true := by decide +kernel
theorem yc106_38 : block (columnOK true (flip 106) yv9 ws angular106) 38 1 = true := by decide +kernel
theorem yc106_39 : block (columnOK true (flip 106) yv9 ws angular106) 39 1 = true := by decide +kernel
theorem yc106_40 : block (columnOK true (flip 106) yv9 ws angular106) 40 1 = true := by decide +kernel
theorem yc106_41 : block (columnOK true (flip 106) yv9 ws angular106) 41 1 = true := by decide +kernel
theorem yc106_42 : block (columnOK true (flip 106) yv9 ws angular106) 42 1 = true := by decide +kernel
theorem yc106_43 : block (columnOK true (flip 106) yv9 ws angular106) 43 1 = true := by decide +kernel
theorem yc106_44 : block (columnOK true (flip 106) yv9 ws angular106) 44 1 = true := by decide +kernel
theorem yc106_45 : block (columnOK true (flip 106) yv9 ws angular106) 45 1 = true := by decide +kernel
theorem yc106_46 : block (columnOK true (flip 106) yv9 ws angular106) 46 1 = true := by decide +kernel
theorem yc106_47 : block (columnOK true (flip 106) yv9 ws angular106) 47 1 = true := by decide +kernel
theorem yc106_48 : block (columnOK true (flip 106) yv9 ws angular106) 48 1 = true := by decide +kernel
theorem yc106_49 : block (columnOK true (flip 106) yv9 ws angular106) 49 1 = true := by decide +kernel
theorem yc106_50 : block (columnOK true (flip 106) yv9 ws angular106) 50 1 = true := by decide +kernel
theorem yc106_51 : block (columnOK true (flip 106) yv9 ws angular106) 51 1 = true := by decide +kernel
theorem yc106_52 : block (columnOK true (flip 106) yv9 ws angular106) 52 1 = true := by decide +kernel
theorem yc106_53 : block (columnOK true (flip 106) yv9 ws angular106) 53 1 = true := by decide +kernel
theorem yc106_54 : block (columnOK true (flip 106) yv9 ws angular106) 54 1 = true := by decide +kernel
theorem yc106_55 : block (columnOK true (flip 106) yv9 ws angular106) 55 1 = true := by decide +kernel
theorem yc106_56 : block (columnOK true (flip 106) yv9 ws angular106) 56 1 = true := by decide +kernel
theorem yc106_57 : block (columnOK true (flip 106) yv9 ws angular106) 57 1 = true := by decide +kernel
theorem yc106_58 : block (columnOK true (flip 106) yv9 ws angular106) 58 1 = true := by decide +kernel
theorem yc106_59 : block (columnOK true (flip 106) yv9 ws angular106) 59 1 = true := by decide +kernel
theorem yc106_60 : block (columnOK true (flip 106) yv9 ws angular106) 60 1 = true := by decide +kernel
theorem yc106 : every (columnOK true (flip 106) yv9 ws angular106) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc106_0 yc106_1 rfl rfl) yc106_2 rfl rfl) yc106_3 rfl rfl) yc106_4 rfl rfl) yc106_5 rfl rfl) yc106_6 rfl rfl) yc106_7 rfl rfl) yc106_8 rfl rfl) yc106_9 rfl rfl) yc106_10 rfl rfl) yc106_11 rfl rfl) yc106_12 rfl rfl) yc106_13 rfl rfl) yc106_14 rfl rfl) yc106_15 rfl rfl) yc106_16 rfl rfl) yc106_17 rfl rfl) yc106_18 rfl rfl) yc106_19 rfl rfl) yc106_20 rfl rfl) yc106_21 rfl rfl) yc106_22 rfl rfl) yc106_23 rfl rfl) yc106_24 rfl rfl) yc106_25 rfl rfl) yc106_26 rfl rfl) yc106_27 rfl rfl) yc106_28 rfl rfl) yc106_29 rfl rfl) yc106_30 rfl rfl) yc106_31 rfl rfl) yc106_32 rfl rfl) yc106_33 rfl rfl) yc106_34 rfl rfl) yc106_35 rfl rfl) yc106_36 rfl rfl) yc106_37 rfl rfl) yc106_38 rfl rfl) yc106_39 rfl rfl) yc106_40 rfl rfl) yc106_41 rfl rfl) yc106_42 rfl rfl) yc106_43 rfl rfl) yc106_44 rfl rfl) yc106_45 rfl rfl) yc106_46 rfl rfl) yc106_47 rfl rfl) yc106_48 rfl rfl) yc106_49 rfl rfl) yc106_50 rfl rfl) yc106_51 rfl rfl) yc106_52 rfl rfl) yc106_53 rfl rfl) yc106_54 rfl rfl) yc106_55 rfl rfl) yc106_56 rfl rfl) yc106_57 rfl rfl) yc106_58 rfl rfl) yc106_59 rfl rfl) yc106_60 rfl rfl)
theorem yl106 : link 1026 true (flip 106) (read b9) yv9 ws angular106 = true :=
  linkFull yt9 yc106 (by decide +kernel)
theorem mid106 : intermediateOK angular106 = true := by decide +kernel
