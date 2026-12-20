import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a13 : Data := yReal 13
def b13 : Data := yImag 13
theorem yr13_0 : block (angChecks 13 a13 b13) 0 34 = true := angBlock_to_block 13 a13 b13 0 34 (by decide +kernel)
theorem yr13_1 : block (angChecks 13 a13 b13) 34 34 = true := angBlock_to_block 13 a13 b13 34 34 (by decide +kernel)
theorem yr13_2 : block (angChecks 13 a13 b13) 68 34 = true := angBlock_to_block 13 a13 b13 68 34 (by decide +kernel)
theorem yr13_3 : block (angChecks 13 a13 b13) 102 34 = true := angBlock_to_block 13 a13 b13 102 34 (by decide +kernel)
theorem yr13_4 : block (angChecks 13 a13 b13) 136 34 = true := angBlock_to_block 13 a13 b13 136 34 (by decide +kernel)
theorem yr13_5 : block (angChecks 13 a13 b13) 170 34 = true := angBlock_to_block 13 a13 b13 170 34 (by decide +kernel)
theorem yr13_6 : block (angChecks 13 a13 b13) 204 34 = true := angBlock_to_block 13 a13 b13 204 34 (by decide +kernel)
theorem yr13_7 : block (angChecks 13 a13 b13) 238 34 = true := angBlock_to_block 13 a13 b13 238 34 (by decide +kernel)
theorem yr13_8 : block (angChecks 13 a13 b13) 272 34 = true := angBlock_to_block 13 a13 b13 272 34 (by decide +kernel)
theorem yr13_9 : block (angChecks 13 a13 b13) 306 34 = true := angBlock_to_block 13 a13 b13 306 34 (by decide +kernel)
theorem yr13_10 : block (angChecks 13 a13 b13) 340 34 = true := angBlock_to_block 13 a13 b13 340 34 (by decide +kernel)
theorem yr13_11 : block (angChecks 13 a13 b13) 374 34 = true := angBlock_to_block 13 a13 b13 374 34 (by decide +kernel)
theorem yr13_12 : block (angChecks 13 a13 b13) 408 34 = true := angBlock_to_block 13 a13 b13 408 34 (by decide +kernel)
theorem yr13_13 : block (angChecks 13 a13 b13) 442 34 = true := angBlock_to_block 13 a13 b13 442 34 (by decide +kernel)
theorem yr13_14 : block (angChecks 13 a13 b13) 476 34 = true := angBlock_to_block 13 a13 b13 476 34 (by decide +kernel)
theorem yr13_15 : block (angChecks 13 a13 b13) 510 34 = true := angBlock_to_block 13 a13 b13 510 34 (by decide +kernel)
theorem yr13_16 : block (angChecks 13 a13 b13) 544 34 = true := angBlock_to_block 13 a13 b13 544 34 (by decide +kernel)
theorem yr13_17 : block (angChecks 13 a13 b13) 578 34 = true := angBlock_to_block 13 a13 b13 578 34 (by decide +kernel)
theorem yr13_18 : block (angChecks 13 a13 b13) 612 34 = true := angBlock_to_block 13 a13 b13 612 34 (by decide +kernel)
theorem yr13_19 : block (angChecks 13 a13 b13) 646 34 = true := angBlock_to_block 13 a13 b13 646 34 (by decide +kernel)
theorem yr13_20 : block (angChecks 13 a13 b13) 680 34 = true := angBlock_to_block 13 a13 b13 680 34 (by decide +kernel)
theorem yr13_21 : block (angChecks 13 a13 b13) 714 34 = true := angBlock_to_block 13 a13 b13 714 34 (by decide +kernel)
theorem yr13_22 : block (angChecks 13 a13 b13) 748 34 = true := angBlock_to_block 13 a13 b13 748 34 (by decide +kernel)
theorem yr13_23 : block (angChecks 13 a13 b13) 782 34 = true := angBlock_to_block 13 a13 b13 782 34 (by decide +kernel)
theorem yr13_24 : block (angChecks 13 a13 b13) 816 34 = true := angBlock_to_block 13 a13 b13 816 34 (by decide +kernel)
theorem yr13_25 : block (angChecks 13 a13 b13) 850 34 = true := angBlock_to_block 13 a13 b13 850 34 (by decide +kernel)
theorem yr13_26 : block (angChecks 13 a13 b13) 884 34 = true := angBlock_to_block 13 a13 b13 884 34 (by decide +kernel)
theorem yr13_27 : block (angChecks 13 a13 b13) 918 34 = true := angBlock_to_block 13 a13 b13 918 34 (by decide +kernel)
theorem yr13_28 : block (angChecks 13 a13 b13) 952 34 = true := angBlock_to_block 13 a13 b13 952 34 (by decide +kernel)
theorem yr13_29 : block (angChecks 13 a13 b13) 986 34 = true := angBlock_to_block 13 a13 b13 986 34 (by decide +kernel)
theorem yr13_30 : block (angChecks 13 a13 b13) 1020 6 = true := angBlock_to_block 13 a13 b13 1020 6 (by decide +kernel)
theorem yr13 : angularOK (ycell 13) (read a13) (read b13) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr13_0 yr13_1 rfl rfl) yr13_2 rfl rfl) yr13_3 rfl rfl) yr13_4 rfl rfl) yr13_5 rfl rfl) yr13_6 rfl rfl) yr13_7 rfl rfl) yr13_8 rfl rfl) yr13_9 rfl rfl) yr13_10 rfl rfl) yr13_11 rfl rfl) yr13_12 rfl rfl) yr13_13 rfl rfl) yr13_14 rfl rfl) yr13_15 rfl rfl) yr13_16 rfl rfl) yr13_17 rfl rfl) yr13_18 rfl rfl) yr13_19 rfl rfl) yr13_20 rfl rfl) yr13_21 rfl rfl) yr13_22 rfl rfl) yr13_23 rfl rfl) yr13_24 rfl rfl) yr13_25 rfl rfl) yr13_26 rfl rfl) yr13_27 rfl rfl) yr13_28 rfl rfl) yr13_29 rfl rfl) yr13_30 rfl rfl) (by decide +kernel)

def yv13 : PackedRows := yPacked 13
theorem yt13_0 : block (taylorOK (read b13) yv13) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 0 65 (by decide +kernel)
theorem yt13_1 : block (taylorOK (read b13) yv13) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 65 65 (by decide +kernel)
theorem yt13_2 : block (taylorOK (read b13) yv13) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 130 65 (by decide +kernel)
theorem yt13_3 : block (taylorOK (read b13) yv13) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 195 65 (by decide +kernel)
theorem yt13_4 : block (taylorOK (read b13) yv13) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 260 65 (by decide +kernel)
theorem yt13_5 : block (taylorOK (read b13) yv13) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 325 65 (by decide +kernel)
theorem yt13_6 : block (taylorOK (read b13) yv13) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 390 65 (by decide +kernel)
theorem yt13_7 : block (taylorOK (read b13) yv13) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 455 65 (by decide +kernel)
theorem yt13_8 : block (taylorOK (read b13) yv13) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 520 65 (by decide +kernel)
theorem yt13_9 : block (taylorOK (read b13) yv13) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 585 65 (by decide +kernel)
theorem yt13_10 : block (taylorOK (read b13) yv13) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 650 65 (by decide +kernel)
theorem yt13_11 : block (taylorOK (read b13) yv13) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 715 65 (by decide +kernel)
theorem yt13_12 : block (taylorOK (read b13) yv13) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 780 65 (by decide +kernel)
theorem yt13_13 : block (taylorOK (read b13) yv13) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 845 65 (by decide +kernel)
theorem yt13_14 : block (taylorOK (read b13) yv13) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 910 65 (by decide +kernel)
theorem yt13_15 : block (taylorOK (read b13) yv13) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b13 yv13 975 51 (by decide +kernel)
theorem yt13 : every (taylorOK (read b13) yv13) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt13_0 yt13_1 rfl rfl) yt13_2 rfl rfl) yt13_3 rfl rfl) yt13_4 rfl rfl) yt13_5 rfl rfl) yt13_6 rfl rfl) yt13_7 rfl rfl) yt13_8 rfl rfl) yt13_9 rfl rfl) yt13_10 rfl rfl) yt13_11 rfl rfl) yt13_12 rfl rfl) yt13_13 rfl rfl) yt13_14 rfl rfl) yt13_15 rfl rfl)
theorem yc13_0 : block (columnOK true (flip 13) yv13 ws angular13) 0 1 = true := by decide +kernel
theorem yc13_1 : block (columnOK true (flip 13) yv13 ws angular13) 1 1 = true := by decide +kernel
theorem yc13_2 : block (columnOK true (flip 13) yv13 ws angular13) 2 1 = true := by decide +kernel
theorem yc13_3 : block (columnOK true (flip 13) yv13 ws angular13) 3 1 = true := by decide +kernel
theorem yc13_4 : block (columnOK true (flip 13) yv13 ws angular13) 4 1 = true := by decide +kernel
theorem yc13_5 : block (columnOK true (flip 13) yv13 ws angular13) 5 1 = true := by decide +kernel
theorem yc13_6 : block (columnOK true (flip 13) yv13 ws angular13) 6 1 = true := by decide +kernel
theorem yc13_7 : block (columnOK true (flip 13) yv13 ws angular13) 7 1 = true := by decide +kernel
theorem yc13_8 : block (columnOK true (flip 13) yv13 ws angular13) 8 1 = true := by decide +kernel
theorem yc13_9 : block (columnOK true (flip 13) yv13 ws angular13) 9 1 = true := by decide +kernel
theorem yc13_10 : block (columnOK true (flip 13) yv13 ws angular13) 10 1 = true := by decide +kernel
theorem yc13_11 : block (columnOK true (flip 13) yv13 ws angular13) 11 1 = true := by decide +kernel
theorem yc13_12 : block (columnOK true (flip 13) yv13 ws angular13) 12 1 = true := by decide +kernel
theorem yc13_13 : block (columnOK true (flip 13) yv13 ws angular13) 13 1 = true := by decide +kernel
theorem yc13_14 : block (columnOK true (flip 13) yv13 ws angular13) 14 1 = true := by decide +kernel
theorem yc13_15 : block (columnOK true (flip 13) yv13 ws angular13) 15 1 = true := by decide +kernel
theorem yc13_16 : block (columnOK true (flip 13) yv13 ws angular13) 16 1 = true := by decide +kernel
theorem yc13_17 : block (columnOK true (flip 13) yv13 ws angular13) 17 1 = true := by decide +kernel
theorem yc13_18 : block (columnOK true (flip 13) yv13 ws angular13) 18 1 = true := by decide +kernel
theorem yc13_19 : block (columnOK true (flip 13) yv13 ws angular13) 19 1 = true := by decide +kernel
theorem yc13_20 : block (columnOK true (flip 13) yv13 ws angular13) 20 1 = true := by decide +kernel
theorem yc13_21 : block (columnOK true (flip 13) yv13 ws angular13) 21 1 = true := by decide +kernel
theorem yc13_22 : block (columnOK true (flip 13) yv13 ws angular13) 22 1 = true := by decide +kernel
theorem yc13_23 : block (columnOK true (flip 13) yv13 ws angular13) 23 1 = true := by decide +kernel
theorem yc13_24 : block (columnOK true (flip 13) yv13 ws angular13) 24 1 = true := by decide +kernel
theorem yc13_25 : block (columnOK true (flip 13) yv13 ws angular13) 25 1 = true := by decide +kernel
theorem yc13_26 : block (columnOK true (flip 13) yv13 ws angular13) 26 1 = true := by decide +kernel
theorem yc13_27 : block (columnOK true (flip 13) yv13 ws angular13) 27 1 = true := by decide +kernel
theorem yc13_28 : block (columnOK true (flip 13) yv13 ws angular13) 28 1 = true := by decide +kernel
theorem yc13_29 : block (columnOK true (flip 13) yv13 ws angular13) 29 1 = true := by decide +kernel
theorem yc13_30 : block (columnOK true (flip 13) yv13 ws angular13) 30 1 = true := by decide +kernel
theorem yc13_31 : block (columnOK true (flip 13) yv13 ws angular13) 31 1 = true := by decide +kernel
theorem yc13_32 : block (columnOK true (flip 13) yv13 ws angular13) 32 1 = true := by decide +kernel
theorem yc13_33 : block (columnOK true (flip 13) yv13 ws angular13) 33 1 = true := by decide +kernel
theorem yc13_34 : block (columnOK true (flip 13) yv13 ws angular13) 34 1 = true := by decide +kernel
theorem yc13_35 : block (columnOK true (flip 13) yv13 ws angular13) 35 1 = true := by decide +kernel
theorem yc13_36 : block (columnOK true (flip 13) yv13 ws angular13) 36 1 = true := by decide +kernel
theorem yc13_37 : block (columnOK true (flip 13) yv13 ws angular13) 37 1 = true := by decide +kernel
theorem yc13_38 : block (columnOK true (flip 13) yv13 ws angular13) 38 1 = true := by decide +kernel
theorem yc13_39 : block (columnOK true (flip 13) yv13 ws angular13) 39 1 = true := by decide +kernel
theorem yc13_40 : block (columnOK true (flip 13) yv13 ws angular13) 40 1 = true := by decide +kernel
theorem yc13_41 : block (columnOK true (flip 13) yv13 ws angular13) 41 1 = true := by decide +kernel
theorem yc13_42 : block (columnOK true (flip 13) yv13 ws angular13) 42 1 = true := by decide +kernel
theorem yc13_43 : block (columnOK true (flip 13) yv13 ws angular13) 43 1 = true := by decide +kernel
theorem yc13_44 : block (columnOK true (flip 13) yv13 ws angular13) 44 1 = true := by decide +kernel
theorem yc13_45 : block (columnOK true (flip 13) yv13 ws angular13) 45 1 = true := by decide +kernel
theorem yc13_46 : block (columnOK true (flip 13) yv13 ws angular13) 46 1 = true := by decide +kernel
theorem yc13_47 : block (columnOK true (flip 13) yv13 ws angular13) 47 1 = true := by decide +kernel
theorem yc13_48 : block (columnOK true (flip 13) yv13 ws angular13) 48 1 = true := by decide +kernel
theorem yc13_49 : block (columnOK true (flip 13) yv13 ws angular13) 49 1 = true := by decide +kernel
theorem yc13_50 : block (columnOK true (flip 13) yv13 ws angular13) 50 1 = true := by decide +kernel
theorem yc13_51 : block (columnOK true (flip 13) yv13 ws angular13) 51 1 = true := by decide +kernel
theorem yc13_52 : block (columnOK true (flip 13) yv13 ws angular13) 52 1 = true := by decide +kernel
theorem yc13_53 : block (columnOK true (flip 13) yv13 ws angular13) 53 1 = true := by decide +kernel
theorem yc13_54 : block (columnOK true (flip 13) yv13 ws angular13) 54 1 = true := by decide +kernel
theorem yc13_55 : block (columnOK true (flip 13) yv13 ws angular13) 55 1 = true := by decide +kernel
theorem yc13_56 : block (columnOK true (flip 13) yv13 ws angular13) 56 1 = true := by decide +kernel
theorem yc13_57 : block (columnOK true (flip 13) yv13 ws angular13) 57 1 = true := by decide +kernel
theorem yc13_58 : block (columnOK true (flip 13) yv13 ws angular13) 58 1 = true := by decide +kernel
theorem yc13_59 : block (columnOK true (flip 13) yv13 ws angular13) 59 1 = true := by decide +kernel
theorem yc13_60 : block (columnOK true (flip 13) yv13 ws angular13) 60 1 = true := by decide +kernel
theorem yc13 : every (columnOK true (flip 13) yv13 ws angular13) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc13_0 yc13_1 rfl rfl) yc13_2 rfl rfl) yc13_3 rfl rfl) yc13_4 rfl rfl) yc13_5 rfl rfl) yc13_6 rfl rfl) yc13_7 rfl rfl) yc13_8 rfl rfl) yc13_9 rfl rfl) yc13_10 rfl rfl) yc13_11 rfl rfl) yc13_12 rfl rfl) yc13_13 rfl rfl) yc13_14 rfl rfl) yc13_15 rfl rfl) yc13_16 rfl rfl) yc13_17 rfl rfl) yc13_18 rfl rfl) yc13_19 rfl rfl) yc13_20 rfl rfl) yc13_21 rfl rfl) yc13_22 rfl rfl) yc13_23 rfl rfl) yc13_24 rfl rfl) yc13_25 rfl rfl) yc13_26 rfl rfl) yc13_27 rfl rfl) yc13_28 rfl rfl) yc13_29 rfl rfl) yc13_30 rfl rfl) yc13_31 rfl rfl) yc13_32 rfl rfl) yc13_33 rfl rfl) yc13_34 rfl rfl) yc13_35 rfl rfl) yc13_36 rfl rfl) yc13_37 rfl rfl) yc13_38 rfl rfl) yc13_39 rfl rfl) yc13_40 rfl rfl) yc13_41 rfl rfl) yc13_42 rfl rfl) yc13_43 rfl rfl) yc13_44 rfl rfl) yc13_45 rfl rfl) yc13_46 rfl rfl) yc13_47 rfl rfl) yc13_48 rfl rfl) yc13_49 rfl rfl) yc13_50 rfl rfl) yc13_51 rfl rfl) yc13_52 rfl rfl) yc13_53 rfl rfl) yc13_54 rfl rfl) yc13_55 rfl rfl) yc13_56 rfl rfl) yc13_57 rfl rfl) yc13_58 rfl rfl) yc13_59 rfl rfl) yc13_60 rfl rfl)
theorem yl13 : link 1026 true (flip 13) (read b13) yv13 ws angular13 = true :=
  linkFull yt13 yc13 (by decide +kernel)
theorem mid13 : intermediateOK angular13 = true := by decide +kernel
theorem yc110_0 : block (columnOK true (flip 110) yv13 ws angular110) 0 1 = true := by decide +kernel
theorem yc110_1 : block (columnOK true (flip 110) yv13 ws angular110) 1 1 = true := by decide +kernel
theorem yc110_2 : block (columnOK true (flip 110) yv13 ws angular110) 2 1 = true := by decide +kernel
theorem yc110_3 : block (columnOK true (flip 110) yv13 ws angular110) 3 1 = true := by decide +kernel
theorem yc110_4 : block (columnOK true (flip 110) yv13 ws angular110) 4 1 = true := by decide +kernel
theorem yc110_5 : block (columnOK true (flip 110) yv13 ws angular110) 5 1 = true := by decide +kernel
theorem yc110_6 : block (columnOK true (flip 110) yv13 ws angular110) 6 1 = true := by decide +kernel
theorem yc110_7 : block (columnOK true (flip 110) yv13 ws angular110) 7 1 = true := by decide +kernel
theorem yc110_8 : block (columnOK true (flip 110) yv13 ws angular110) 8 1 = true := by decide +kernel
theorem yc110_9 : block (columnOK true (flip 110) yv13 ws angular110) 9 1 = true := by decide +kernel
theorem yc110_10 : block (columnOK true (flip 110) yv13 ws angular110) 10 1 = true := by decide +kernel
theorem yc110_11 : block (columnOK true (flip 110) yv13 ws angular110) 11 1 = true := by decide +kernel
theorem yc110_12 : block (columnOK true (flip 110) yv13 ws angular110) 12 1 = true := by decide +kernel
theorem yc110_13 : block (columnOK true (flip 110) yv13 ws angular110) 13 1 = true := by decide +kernel
theorem yc110_14 : block (columnOK true (flip 110) yv13 ws angular110) 14 1 = true := by decide +kernel
theorem yc110_15 : block (columnOK true (flip 110) yv13 ws angular110) 15 1 = true := by decide +kernel
theorem yc110_16 : block (columnOK true (flip 110) yv13 ws angular110) 16 1 = true := by decide +kernel
theorem yc110_17 : block (columnOK true (flip 110) yv13 ws angular110) 17 1 = true := by decide +kernel
theorem yc110_18 : block (columnOK true (flip 110) yv13 ws angular110) 18 1 = true := by decide +kernel
theorem yc110_19 : block (columnOK true (flip 110) yv13 ws angular110) 19 1 = true := by decide +kernel
theorem yc110_20 : block (columnOK true (flip 110) yv13 ws angular110) 20 1 = true := by decide +kernel
theorem yc110_21 : block (columnOK true (flip 110) yv13 ws angular110) 21 1 = true := by decide +kernel
theorem yc110_22 : block (columnOK true (flip 110) yv13 ws angular110) 22 1 = true := by decide +kernel
theorem yc110_23 : block (columnOK true (flip 110) yv13 ws angular110) 23 1 = true := by decide +kernel
theorem yc110_24 : block (columnOK true (flip 110) yv13 ws angular110) 24 1 = true := by decide +kernel
theorem yc110_25 : block (columnOK true (flip 110) yv13 ws angular110) 25 1 = true := by decide +kernel
theorem yc110_26 : block (columnOK true (flip 110) yv13 ws angular110) 26 1 = true := by decide +kernel
theorem yc110_27 : block (columnOK true (flip 110) yv13 ws angular110) 27 1 = true := by decide +kernel
theorem yc110_28 : block (columnOK true (flip 110) yv13 ws angular110) 28 1 = true := by decide +kernel
theorem yc110_29 : block (columnOK true (flip 110) yv13 ws angular110) 29 1 = true := by decide +kernel
theorem yc110_30 : block (columnOK true (flip 110) yv13 ws angular110) 30 1 = true := by decide +kernel
theorem yc110_31 : block (columnOK true (flip 110) yv13 ws angular110) 31 1 = true := by decide +kernel
theorem yc110_32 : block (columnOK true (flip 110) yv13 ws angular110) 32 1 = true := by decide +kernel
theorem yc110_33 : block (columnOK true (flip 110) yv13 ws angular110) 33 1 = true := by decide +kernel
theorem yc110_34 : block (columnOK true (flip 110) yv13 ws angular110) 34 1 = true := by decide +kernel
theorem yc110_35 : block (columnOK true (flip 110) yv13 ws angular110) 35 1 = true := by decide +kernel
theorem yc110_36 : block (columnOK true (flip 110) yv13 ws angular110) 36 1 = true := by decide +kernel
theorem yc110_37 : block (columnOK true (flip 110) yv13 ws angular110) 37 1 = true := by decide +kernel
theorem yc110_38 : block (columnOK true (flip 110) yv13 ws angular110) 38 1 = true := by decide +kernel
theorem yc110_39 : block (columnOK true (flip 110) yv13 ws angular110) 39 1 = true := by decide +kernel
theorem yc110_40 : block (columnOK true (flip 110) yv13 ws angular110) 40 1 = true := by decide +kernel
theorem yc110_41 : block (columnOK true (flip 110) yv13 ws angular110) 41 1 = true := by decide +kernel
theorem yc110_42 : block (columnOK true (flip 110) yv13 ws angular110) 42 1 = true := by decide +kernel
theorem yc110_43 : block (columnOK true (flip 110) yv13 ws angular110) 43 1 = true := by decide +kernel
theorem yc110_44 : block (columnOK true (flip 110) yv13 ws angular110) 44 1 = true := by decide +kernel
theorem yc110_45 : block (columnOK true (flip 110) yv13 ws angular110) 45 1 = true := by decide +kernel
theorem yc110_46 : block (columnOK true (flip 110) yv13 ws angular110) 46 1 = true := by decide +kernel
theorem yc110_47 : block (columnOK true (flip 110) yv13 ws angular110) 47 1 = true := by decide +kernel
theorem yc110_48 : block (columnOK true (flip 110) yv13 ws angular110) 48 1 = true := by decide +kernel
theorem yc110_49 : block (columnOK true (flip 110) yv13 ws angular110) 49 1 = true := by decide +kernel
theorem yc110_50 : block (columnOK true (flip 110) yv13 ws angular110) 50 1 = true := by decide +kernel
theorem yc110_51 : block (columnOK true (flip 110) yv13 ws angular110) 51 1 = true := by decide +kernel
theorem yc110_52 : block (columnOK true (flip 110) yv13 ws angular110) 52 1 = true := by decide +kernel
theorem yc110_53 : block (columnOK true (flip 110) yv13 ws angular110) 53 1 = true := by decide +kernel
theorem yc110_54 : block (columnOK true (flip 110) yv13 ws angular110) 54 1 = true := by decide +kernel
theorem yc110_55 : block (columnOK true (flip 110) yv13 ws angular110) 55 1 = true := by decide +kernel
theorem yc110_56 : block (columnOK true (flip 110) yv13 ws angular110) 56 1 = true := by decide +kernel
theorem yc110_57 : block (columnOK true (flip 110) yv13 ws angular110) 57 1 = true := by decide +kernel
theorem yc110_58 : block (columnOK true (flip 110) yv13 ws angular110) 58 1 = true := by decide +kernel
theorem yc110_59 : block (columnOK true (flip 110) yv13 ws angular110) 59 1 = true := by decide +kernel
theorem yc110_60 : block (columnOK true (flip 110) yv13 ws angular110) 60 1 = true := by decide +kernel
theorem yc110 : every (columnOK true (flip 110) yv13 ws angular110) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc110_0 yc110_1 rfl rfl) yc110_2 rfl rfl) yc110_3 rfl rfl) yc110_4 rfl rfl) yc110_5 rfl rfl) yc110_6 rfl rfl) yc110_7 rfl rfl) yc110_8 rfl rfl) yc110_9 rfl rfl) yc110_10 rfl rfl) yc110_11 rfl rfl) yc110_12 rfl rfl) yc110_13 rfl rfl) yc110_14 rfl rfl) yc110_15 rfl rfl) yc110_16 rfl rfl) yc110_17 rfl rfl) yc110_18 rfl rfl) yc110_19 rfl rfl) yc110_20 rfl rfl) yc110_21 rfl rfl) yc110_22 rfl rfl) yc110_23 rfl rfl) yc110_24 rfl rfl) yc110_25 rfl rfl) yc110_26 rfl rfl) yc110_27 rfl rfl) yc110_28 rfl rfl) yc110_29 rfl rfl) yc110_30 rfl rfl) yc110_31 rfl rfl) yc110_32 rfl rfl) yc110_33 rfl rfl) yc110_34 rfl rfl) yc110_35 rfl rfl) yc110_36 rfl rfl) yc110_37 rfl rfl) yc110_38 rfl rfl) yc110_39 rfl rfl) yc110_40 rfl rfl) yc110_41 rfl rfl) yc110_42 rfl rfl) yc110_43 rfl rfl) yc110_44 rfl rfl) yc110_45 rfl rfl) yc110_46 rfl rfl) yc110_47 rfl rfl) yc110_48 rfl rfl) yc110_49 rfl rfl) yc110_50 rfl rfl) yc110_51 rfl rfl) yc110_52 rfl rfl) yc110_53 rfl rfl) yc110_54 rfl rfl) yc110_55 rfl rfl) yc110_56 rfl rfl) yc110_57 rfl rfl) yc110_58 rfl rfl) yc110_59 rfl rfl) yc110_60 rfl rfl)
theorem yl110 : link 1026 true (flip 110) (read b13) yv13 ws angular110 = true :=
  linkFull yt13 yc110 (by decide +kernel)
theorem mid110 : intermediateOK angular110 = true := by decide +kernel
