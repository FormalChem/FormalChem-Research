import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a77 : Data := yReal 77
def b77 : Data := yImag 77
theorem yr77_0 : block (angChecks 77 a77 b77) 0 34 = true := angBlock_to_block 77 a77 b77 0 34 (by decide +kernel)
theorem yr77_1 : block (angChecks 77 a77 b77) 34 34 = true := angBlock_to_block 77 a77 b77 34 34 (by decide +kernel)
theorem yr77_2 : block (angChecks 77 a77 b77) 68 34 = true := angBlock_to_block 77 a77 b77 68 34 (by decide +kernel)
theorem yr77_3 : block (angChecks 77 a77 b77) 102 34 = true := angBlock_to_block 77 a77 b77 102 34 (by decide +kernel)
theorem yr77_4 : block (angChecks 77 a77 b77) 136 34 = true := angBlock_to_block 77 a77 b77 136 34 (by decide +kernel)
theorem yr77_5 : block (angChecks 77 a77 b77) 170 34 = true := angBlock_to_block 77 a77 b77 170 34 (by decide +kernel)
theorem yr77_6 : block (angChecks 77 a77 b77) 204 34 = true := angBlock_to_block 77 a77 b77 204 34 (by decide +kernel)
theorem yr77_7 : block (angChecks 77 a77 b77) 238 34 = true := angBlock_to_block 77 a77 b77 238 34 (by decide +kernel)
theorem yr77_8 : block (angChecks 77 a77 b77) 272 34 = true := angBlock_to_block 77 a77 b77 272 34 (by decide +kernel)
theorem yr77_9 : block (angChecks 77 a77 b77) 306 34 = true := angBlock_to_block 77 a77 b77 306 34 (by decide +kernel)
theorem yr77_10 : block (angChecks 77 a77 b77) 340 34 = true := angBlock_to_block 77 a77 b77 340 34 (by decide +kernel)
theorem yr77_11 : block (angChecks 77 a77 b77) 374 34 = true := angBlock_to_block 77 a77 b77 374 34 (by decide +kernel)
theorem yr77_12 : block (angChecks 77 a77 b77) 408 34 = true := angBlock_to_block 77 a77 b77 408 34 (by decide +kernel)
theorem yr77_13 : block (angChecks 77 a77 b77) 442 34 = true := angBlock_to_block 77 a77 b77 442 34 (by decide +kernel)
theorem yr77_14 : block (angChecks 77 a77 b77) 476 34 = true := angBlock_to_block 77 a77 b77 476 34 (by decide +kernel)
theorem yr77_15 : block (angChecks 77 a77 b77) 510 34 = true := angBlock_to_block 77 a77 b77 510 34 (by decide +kernel)
theorem yr77_16 : block (angChecks 77 a77 b77) 544 34 = true := angBlock_to_block 77 a77 b77 544 34 (by decide +kernel)
theorem yr77_17 : block (angChecks 77 a77 b77) 578 34 = true := angBlock_to_block 77 a77 b77 578 34 (by decide +kernel)
theorem yr77_18 : block (angChecks 77 a77 b77) 612 34 = true := angBlock_to_block 77 a77 b77 612 34 (by decide +kernel)
theorem yr77_19 : block (angChecks 77 a77 b77) 646 34 = true := angBlock_to_block 77 a77 b77 646 34 (by decide +kernel)
theorem yr77_20 : block (angChecks 77 a77 b77) 680 34 = true := angBlock_to_block 77 a77 b77 680 34 (by decide +kernel)
theorem yr77_21 : block (angChecks 77 a77 b77) 714 34 = true := angBlock_to_block 77 a77 b77 714 34 (by decide +kernel)
theorem yr77_22 : block (angChecks 77 a77 b77) 748 34 = true := angBlock_to_block 77 a77 b77 748 34 (by decide +kernel)
theorem yr77_23 : block (angChecks 77 a77 b77) 782 34 = true := angBlock_to_block 77 a77 b77 782 34 (by decide +kernel)
theorem yr77_24 : block (angChecks 77 a77 b77) 816 34 = true := angBlock_to_block 77 a77 b77 816 34 (by decide +kernel)
theorem yr77_25 : block (angChecks 77 a77 b77) 850 34 = true := angBlock_to_block 77 a77 b77 850 34 (by decide +kernel)
theorem yr77_26 : block (angChecks 77 a77 b77) 884 34 = true := angBlock_to_block 77 a77 b77 884 34 (by decide +kernel)
theorem yr77_27 : block (angChecks 77 a77 b77) 918 34 = true := angBlock_to_block 77 a77 b77 918 34 (by decide +kernel)
theorem yr77_28 : block (angChecks 77 a77 b77) 952 34 = true := angBlock_to_block 77 a77 b77 952 34 (by decide +kernel)
theorem yr77_29 : block (angChecks 77 a77 b77) 986 34 = true := angBlock_to_block 77 a77 b77 986 34 (by decide +kernel)
theorem yr77_30 : block (angChecks 77 a77 b77) 1020 6 = true := angBlock_to_block 77 a77 b77 1020 6 (by decide +kernel)
theorem yr77 : angularOK (ycell 77) (read a77) (read b77) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr77_0 yr77_1 rfl rfl) yr77_2 rfl rfl) yr77_3 rfl rfl) yr77_4 rfl rfl) yr77_5 rfl rfl) yr77_6 rfl rfl) yr77_7 rfl rfl) yr77_8 rfl rfl) yr77_9 rfl rfl) yr77_10 rfl rfl) yr77_11 rfl rfl) yr77_12 rfl rfl) yr77_13 rfl rfl) yr77_14 rfl rfl) yr77_15 rfl rfl) yr77_16 rfl rfl) yr77_17 rfl rfl) yr77_18 rfl rfl) yr77_19 rfl rfl) yr77_20 rfl rfl) yr77_21 rfl rfl) yr77_22 rfl rfl) yr77_23 rfl rfl) yr77_24 rfl rfl) yr77_25 rfl rfl) yr77_26 rfl rfl) yr77_27 rfl rfl) yr77_28 rfl rfl) yr77_29 rfl rfl) yr77_30 rfl rfl) (by decide +kernel)

def yv77 : PackedRows := yPacked 77
theorem yt77_0 : block (taylorOK (read b77) yv77) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 0 65 (by decide +kernel)
theorem yt77_1 : block (taylorOK (read b77) yv77) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 65 65 (by decide +kernel)
theorem yt77_2 : block (taylorOK (read b77) yv77) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 130 65 (by decide +kernel)
theorem yt77_3 : block (taylorOK (read b77) yv77) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 195 65 (by decide +kernel)
theorem yt77_4 : block (taylorOK (read b77) yv77) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 260 65 (by decide +kernel)
theorem yt77_5 : block (taylorOK (read b77) yv77) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 325 65 (by decide +kernel)
theorem yt77_6 : block (taylorOK (read b77) yv77) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 390 65 (by decide +kernel)
theorem yt77_7 : block (taylorOK (read b77) yv77) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 455 65 (by decide +kernel)
theorem yt77_8 : block (taylorOK (read b77) yv77) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 520 65 (by decide +kernel)
theorem yt77_9 : block (taylorOK (read b77) yv77) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 585 65 (by decide +kernel)
theorem yt77_10 : block (taylorOK (read b77) yv77) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 650 65 (by decide +kernel)
theorem yt77_11 : block (taylorOK (read b77) yv77) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 715 65 (by decide +kernel)
theorem yt77_12 : block (taylorOK (read b77) yv77) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 780 65 (by decide +kernel)
theorem yt77_13 : block (taylorOK (read b77) yv77) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 845 65 (by decide +kernel)
theorem yt77_14 : block (taylorOK (read b77) yv77) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 910 65 (by decide +kernel)
theorem yt77_15 : block (taylorOK (read b77) yv77) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b77 yv77 975 51 (by decide +kernel)
theorem yt77 : every (taylorOK (read b77) yv77) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt77_0 yt77_1 rfl rfl) yt77_2 rfl rfl) yt77_3 rfl rfl) yt77_4 rfl rfl) yt77_5 rfl rfl) yt77_6 rfl rfl) yt77_7 rfl rfl) yt77_8 rfl rfl) yt77_9 rfl rfl) yt77_10 rfl rfl) yt77_11 rfl rfl) yt77_12 rfl rfl) yt77_13 rfl rfl) yt77_14 rfl rfl) yt77_15 rfl rfl)
theorem yc77_0 : block (columnOK true (flip 77) yv77 ws angular77) 0 1 = true := by decide +kernel
theorem yc77_1 : block (columnOK true (flip 77) yv77 ws angular77) 1 1 = true := by decide +kernel
theorem yc77_2 : block (columnOK true (flip 77) yv77 ws angular77) 2 1 = true := by decide +kernel
theorem yc77_3 : block (columnOK true (flip 77) yv77 ws angular77) 3 1 = true := by decide +kernel
theorem yc77_4 : block (columnOK true (flip 77) yv77 ws angular77) 4 1 = true := by decide +kernel
theorem yc77_5 : block (columnOK true (flip 77) yv77 ws angular77) 5 1 = true := by decide +kernel
theorem yc77_6 : block (columnOK true (flip 77) yv77 ws angular77) 6 1 = true := by decide +kernel
theorem yc77_7 : block (columnOK true (flip 77) yv77 ws angular77) 7 1 = true := by decide +kernel
theorem yc77_8 : block (columnOK true (flip 77) yv77 ws angular77) 8 1 = true := by decide +kernel
theorem yc77_9 : block (columnOK true (flip 77) yv77 ws angular77) 9 1 = true := by decide +kernel
theorem yc77_10 : block (columnOK true (flip 77) yv77 ws angular77) 10 1 = true := by decide +kernel
theorem yc77_11 : block (columnOK true (flip 77) yv77 ws angular77) 11 1 = true := by decide +kernel
theorem yc77_12 : block (columnOK true (flip 77) yv77 ws angular77) 12 1 = true := by decide +kernel
theorem yc77_13 : block (columnOK true (flip 77) yv77 ws angular77) 13 1 = true := by decide +kernel
theorem yc77_14 : block (columnOK true (flip 77) yv77 ws angular77) 14 1 = true := by decide +kernel
theorem yc77_15 : block (columnOK true (flip 77) yv77 ws angular77) 15 1 = true := by decide +kernel
theorem yc77_16 : block (columnOK true (flip 77) yv77 ws angular77) 16 1 = true := by decide +kernel
theorem yc77_17 : block (columnOK true (flip 77) yv77 ws angular77) 17 1 = true := by decide +kernel
theorem yc77_18 : block (columnOK true (flip 77) yv77 ws angular77) 18 1 = true := by decide +kernel
theorem yc77_19 : block (columnOK true (flip 77) yv77 ws angular77) 19 1 = true := by decide +kernel
theorem yc77_20 : block (columnOK true (flip 77) yv77 ws angular77) 20 1 = true := by decide +kernel
theorem yc77_21 : block (columnOK true (flip 77) yv77 ws angular77) 21 1 = true := by decide +kernel
theorem yc77_22 : block (columnOK true (flip 77) yv77 ws angular77) 22 1 = true := by decide +kernel
theorem yc77_23 : block (columnOK true (flip 77) yv77 ws angular77) 23 1 = true := by decide +kernel
theorem yc77_24 : block (columnOK true (flip 77) yv77 ws angular77) 24 1 = true := by decide +kernel
theorem yc77_25 : block (columnOK true (flip 77) yv77 ws angular77) 25 1 = true := by decide +kernel
theorem yc77_26 : block (columnOK true (flip 77) yv77 ws angular77) 26 1 = true := by decide +kernel
theorem yc77_27 : block (columnOK true (flip 77) yv77 ws angular77) 27 1 = true := by decide +kernel
theorem yc77_28 : block (columnOK true (flip 77) yv77 ws angular77) 28 1 = true := by decide +kernel
theorem yc77_29 : block (columnOK true (flip 77) yv77 ws angular77) 29 1 = true := by decide +kernel
theorem yc77_30 : block (columnOK true (flip 77) yv77 ws angular77) 30 1 = true := by decide +kernel
theorem yc77_31 : block (columnOK true (flip 77) yv77 ws angular77) 31 1 = true := by decide +kernel
theorem yc77_32 : block (columnOK true (flip 77) yv77 ws angular77) 32 1 = true := by decide +kernel
theorem yc77_33 : block (columnOK true (flip 77) yv77 ws angular77) 33 1 = true := by decide +kernel
theorem yc77_34 : block (columnOK true (flip 77) yv77 ws angular77) 34 1 = true := by decide +kernel
theorem yc77_35 : block (columnOK true (flip 77) yv77 ws angular77) 35 1 = true := by decide +kernel
theorem yc77_36 : block (columnOK true (flip 77) yv77 ws angular77) 36 1 = true := by decide +kernel
theorem yc77_37 : block (columnOK true (flip 77) yv77 ws angular77) 37 1 = true := by decide +kernel
theorem yc77_38 : block (columnOK true (flip 77) yv77 ws angular77) 38 1 = true := by decide +kernel
theorem yc77_39 : block (columnOK true (flip 77) yv77 ws angular77) 39 1 = true := by decide +kernel
theorem yc77_40 : block (columnOK true (flip 77) yv77 ws angular77) 40 1 = true := by decide +kernel
theorem yc77_41 : block (columnOK true (flip 77) yv77 ws angular77) 41 1 = true := by decide +kernel
theorem yc77_42 : block (columnOK true (flip 77) yv77 ws angular77) 42 1 = true := by decide +kernel
theorem yc77_43 : block (columnOK true (flip 77) yv77 ws angular77) 43 1 = true := by decide +kernel
theorem yc77_44 : block (columnOK true (flip 77) yv77 ws angular77) 44 1 = true := by decide +kernel
theorem yc77_45 : block (columnOK true (flip 77) yv77 ws angular77) 45 1 = true := by decide +kernel
theorem yc77_46 : block (columnOK true (flip 77) yv77 ws angular77) 46 1 = true := by decide +kernel
theorem yc77_47 : block (columnOK true (flip 77) yv77 ws angular77) 47 1 = true := by decide +kernel
theorem yc77_48 : block (columnOK true (flip 77) yv77 ws angular77) 48 1 = true := by decide +kernel
theorem yc77_49 : block (columnOK true (flip 77) yv77 ws angular77) 49 1 = true := by decide +kernel
theorem yc77_50 : block (columnOK true (flip 77) yv77 ws angular77) 50 1 = true := by decide +kernel
theorem yc77_51 : block (columnOK true (flip 77) yv77 ws angular77) 51 1 = true := by decide +kernel
theorem yc77_52 : block (columnOK true (flip 77) yv77 ws angular77) 52 1 = true := by decide +kernel
theorem yc77_53 : block (columnOK true (flip 77) yv77 ws angular77) 53 1 = true := by decide +kernel
theorem yc77_54 : block (columnOK true (flip 77) yv77 ws angular77) 54 1 = true := by decide +kernel
theorem yc77_55 : block (columnOK true (flip 77) yv77 ws angular77) 55 1 = true := by decide +kernel
theorem yc77_56 : block (columnOK true (flip 77) yv77 ws angular77) 56 1 = true := by decide +kernel
theorem yc77_57 : block (columnOK true (flip 77) yv77 ws angular77) 57 1 = true := by decide +kernel
theorem yc77_58 : block (columnOK true (flip 77) yv77 ws angular77) 58 1 = true := by decide +kernel
theorem yc77_59 : block (columnOK true (flip 77) yv77 ws angular77) 59 1 = true := by decide +kernel
theorem yc77_60 : block (columnOK true (flip 77) yv77 ws angular77) 60 1 = true := by decide +kernel
theorem yc77 : every (columnOK true (flip 77) yv77 ws angular77) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc77_0 yc77_1 rfl rfl) yc77_2 rfl rfl) yc77_3 rfl rfl) yc77_4 rfl rfl) yc77_5 rfl rfl) yc77_6 rfl rfl) yc77_7 rfl rfl) yc77_8 rfl rfl) yc77_9 rfl rfl) yc77_10 rfl rfl) yc77_11 rfl rfl) yc77_12 rfl rfl) yc77_13 rfl rfl) yc77_14 rfl rfl) yc77_15 rfl rfl) yc77_16 rfl rfl) yc77_17 rfl rfl) yc77_18 rfl rfl) yc77_19 rfl rfl) yc77_20 rfl rfl) yc77_21 rfl rfl) yc77_22 rfl rfl) yc77_23 rfl rfl) yc77_24 rfl rfl) yc77_25 rfl rfl) yc77_26 rfl rfl) yc77_27 rfl rfl) yc77_28 rfl rfl) yc77_29 rfl rfl) yc77_30 rfl rfl) yc77_31 rfl rfl) yc77_32 rfl rfl) yc77_33 rfl rfl) yc77_34 rfl rfl) yc77_35 rfl rfl) yc77_36 rfl rfl) yc77_37 rfl rfl) yc77_38 rfl rfl) yc77_39 rfl rfl) yc77_40 rfl rfl) yc77_41 rfl rfl) yc77_42 rfl rfl) yc77_43 rfl rfl) yc77_44 rfl rfl) yc77_45 rfl rfl) yc77_46 rfl rfl) yc77_47 rfl rfl) yc77_48 rfl rfl) yc77_49 rfl rfl) yc77_50 rfl rfl) yc77_51 rfl rfl) yc77_52 rfl rfl) yc77_53 rfl rfl) yc77_54 rfl rfl) yc77_55 rfl rfl) yc77_56 rfl rfl) yc77_57 rfl rfl) yc77_58 rfl rfl) yc77_59 rfl rfl) yc77_60 rfl rfl)
theorem yl77 : link 1026 true (flip 77) (read b77) yv77 ws angular77 = true :=
  linkFull yt77 yc77 (by decide +kernel)
theorem mid77 : intermediateOK angular77 = true := by decide +kernel
theorem yc174_0 : block (columnOK true (flip 174) yv77 ws angular174) 0 1 = true := by decide +kernel
theorem yc174_1 : block (columnOK true (flip 174) yv77 ws angular174) 1 1 = true := by decide +kernel
theorem yc174_2 : block (columnOK true (flip 174) yv77 ws angular174) 2 1 = true := by decide +kernel
theorem yc174_3 : block (columnOK true (flip 174) yv77 ws angular174) 3 1 = true := by decide +kernel
theorem yc174_4 : block (columnOK true (flip 174) yv77 ws angular174) 4 1 = true := by decide +kernel
theorem yc174_5 : block (columnOK true (flip 174) yv77 ws angular174) 5 1 = true := by decide +kernel
theorem yc174_6 : block (columnOK true (flip 174) yv77 ws angular174) 6 1 = true := by decide +kernel
theorem yc174_7 : block (columnOK true (flip 174) yv77 ws angular174) 7 1 = true := by decide +kernel
theorem yc174_8 : block (columnOK true (flip 174) yv77 ws angular174) 8 1 = true := by decide +kernel
theorem yc174_9 : block (columnOK true (flip 174) yv77 ws angular174) 9 1 = true := by decide +kernel
theorem yc174_10 : block (columnOK true (flip 174) yv77 ws angular174) 10 1 = true := by decide +kernel
theorem yc174_11 : block (columnOK true (flip 174) yv77 ws angular174) 11 1 = true := by decide +kernel
theorem yc174_12 : block (columnOK true (flip 174) yv77 ws angular174) 12 1 = true := by decide +kernel
theorem yc174_13 : block (columnOK true (flip 174) yv77 ws angular174) 13 1 = true := by decide +kernel
theorem yc174_14 : block (columnOK true (flip 174) yv77 ws angular174) 14 1 = true := by decide +kernel
theorem yc174_15 : block (columnOK true (flip 174) yv77 ws angular174) 15 1 = true := by decide +kernel
theorem yc174_16 : block (columnOK true (flip 174) yv77 ws angular174) 16 1 = true := by decide +kernel
theorem yc174_17 : block (columnOK true (flip 174) yv77 ws angular174) 17 1 = true := by decide +kernel
theorem yc174_18 : block (columnOK true (flip 174) yv77 ws angular174) 18 1 = true := by decide +kernel
theorem yc174_19 : block (columnOK true (flip 174) yv77 ws angular174) 19 1 = true := by decide +kernel
theorem yc174_20 : block (columnOK true (flip 174) yv77 ws angular174) 20 1 = true := by decide +kernel
theorem yc174_21 : block (columnOK true (flip 174) yv77 ws angular174) 21 1 = true := by decide +kernel
theorem yc174_22 : block (columnOK true (flip 174) yv77 ws angular174) 22 1 = true := by decide +kernel
theorem yc174_23 : block (columnOK true (flip 174) yv77 ws angular174) 23 1 = true := by decide +kernel
theorem yc174_24 : block (columnOK true (flip 174) yv77 ws angular174) 24 1 = true := by decide +kernel
theorem yc174_25 : block (columnOK true (flip 174) yv77 ws angular174) 25 1 = true := by decide +kernel
theorem yc174_26 : block (columnOK true (flip 174) yv77 ws angular174) 26 1 = true := by decide +kernel
theorem yc174_27 : block (columnOK true (flip 174) yv77 ws angular174) 27 1 = true := by decide +kernel
theorem yc174_28 : block (columnOK true (flip 174) yv77 ws angular174) 28 1 = true := by decide +kernel
theorem yc174_29 : block (columnOK true (flip 174) yv77 ws angular174) 29 1 = true := by decide +kernel
theorem yc174_30 : block (columnOK true (flip 174) yv77 ws angular174) 30 1 = true := by decide +kernel
theorem yc174_31 : block (columnOK true (flip 174) yv77 ws angular174) 31 1 = true := by decide +kernel
theorem yc174_32 : block (columnOK true (flip 174) yv77 ws angular174) 32 1 = true := by decide +kernel
theorem yc174_33 : block (columnOK true (flip 174) yv77 ws angular174) 33 1 = true := by decide +kernel
theorem yc174_34 : block (columnOK true (flip 174) yv77 ws angular174) 34 1 = true := by decide +kernel
theorem yc174_35 : block (columnOK true (flip 174) yv77 ws angular174) 35 1 = true := by decide +kernel
theorem yc174_36 : block (columnOK true (flip 174) yv77 ws angular174) 36 1 = true := by decide +kernel
theorem yc174_37 : block (columnOK true (flip 174) yv77 ws angular174) 37 1 = true := by decide +kernel
theorem yc174_38 : block (columnOK true (flip 174) yv77 ws angular174) 38 1 = true := by decide +kernel
theorem yc174_39 : block (columnOK true (flip 174) yv77 ws angular174) 39 1 = true := by decide +kernel
theorem yc174_40 : block (columnOK true (flip 174) yv77 ws angular174) 40 1 = true := by decide +kernel
theorem yc174_41 : block (columnOK true (flip 174) yv77 ws angular174) 41 1 = true := by decide +kernel
theorem yc174_42 : block (columnOK true (flip 174) yv77 ws angular174) 42 1 = true := by decide +kernel
theorem yc174_43 : block (columnOK true (flip 174) yv77 ws angular174) 43 1 = true := by decide +kernel
theorem yc174_44 : block (columnOK true (flip 174) yv77 ws angular174) 44 1 = true := by decide +kernel
theorem yc174_45 : block (columnOK true (flip 174) yv77 ws angular174) 45 1 = true := by decide +kernel
theorem yc174_46 : block (columnOK true (flip 174) yv77 ws angular174) 46 1 = true := by decide +kernel
theorem yc174_47 : block (columnOK true (flip 174) yv77 ws angular174) 47 1 = true := by decide +kernel
theorem yc174_48 : block (columnOK true (flip 174) yv77 ws angular174) 48 1 = true := by decide +kernel
theorem yc174_49 : block (columnOK true (flip 174) yv77 ws angular174) 49 1 = true := by decide +kernel
theorem yc174_50 : block (columnOK true (flip 174) yv77 ws angular174) 50 1 = true := by decide +kernel
theorem yc174_51 : block (columnOK true (flip 174) yv77 ws angular174) 51 1 = true := by decide +kernel
theorem yc174_52 : block (columnOK true (flip 174) yv77 ws angular174) 52 1 = true := by decide +kernel
theorem yc174_53 : block (columnOK true (flip 174) yv77 ws angular174) 53 1 = true := by decide +kernel
theorem yc174_54 : block (columnOK true (flip 174) yv77 ws angular174) 54 1 = true := by decide +kernel
theorem yc174_55 : block (columnOK true (flip 174) yv77 ws angular174) 55 1 = true := by decide +kernel
theorem yc174_56 : block (columnOK true (flip 174) yv77 ws angular174) 56 1 = true := by decide +kernel
theorem yc174_57 : block (columnOK true (flip 174) yv77 ws angular174) 57 1 = true := by decide +kernel
theorem yc174_58 : block (columnOK true (flip 174) yv77 ws angular174) 58 1 = true := by decide +kernel
theorem yc174_59 : block (columnOK true (flip 174) yv77 ws angular174) 59 1 = true := by decide +kernel
theorem yc174_60 : block (columnOK true (flip 174) yv77 ws angular174) 60 1 = true := by decide +kernel
theorem yc174 : every (columnOK true (flip 174) yv77 ws angular174) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc174_0 yc174_1 rfl rfl) yc174_2 rfl rfl) yc174_3 rfl rfl) yc174_4 rfl rfl) yc174_5 rfl rfl) yc174_6 rfl rfl) yc174_7 rfl rfl) yc174_8 rfl rfl) yc174_9 rfl rfl) yc174_10 rfl rfl) yc174_11 rfl rfl) yc174_12 rfl rfl) yc174_13 rfl rfl) yc174_14 rfl rfl) yc174_15 rfl rfl) yc174_16 rfl rfl) yc174_17 rfl rfl) yc174_18 rfl rfl) yc174_19 rfl rfl) yc174_20 rfl rfl) yc174_21 rfl rfl) yc174_22 rfl rfl) yc174_23 rfl rfl) yc174_24 rfl rfl) yc174_25 rfl rfl) yc174_26 rfl rfl) yc174_27 rfl rfl) yc174_28 rfl rfl) yc174_29 rfl rfl) yc174_30 rfl rfl) yc174_31 rfl rfl) yc174_32 rfl rfl) yc174_33 rfl rfl) yc174_34 rfl rfl) yc174_35 rfl rfl) yc174_36 rfl rfl) yc174_37 rfl rfl) yc174_38 rfl rfl) yc174_39 rfl rfl) yc174_40 rfl rfl) yc174_41 rfl rfl) yc174_42 rfl rfl) yc174_43 rfl rfl) yc174_44 rfl rfl) yc174_45 rfl rfl) yc174_46 rfl rfl) yc174_47 rfl rfl) yc174_48 rfl rfl) yc174_49 rfl rfl) yc174_50 rfl rfl) yc174_51 rfl rfl) yc174_52 rfl rfl) yc174_53 rfl rfl) yc174_54 rfl rfl) yc174_55 rfl rfl) yc174_56 rfl rfl) yc174_57 rfl rfl) yc174_58 rfl rfl) yc174_59 rfl rfl) yc174_60 rfl rfl)
theorem yl174 : link 1026 true (flip 174) (read b77) yv77 ws angular174 = true :=
  linkFull yt77 yc174 (by decide +kernel)
theorem mid174 : intermediateOK angular174 = true := by decide +kernel
