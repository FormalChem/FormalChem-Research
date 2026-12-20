import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a6 : Data := yReal 6
def b6 : Data := yImag 6
theorem yr6_0 : block (angChecks 6 a6 b6) 0 34 = true := angBlock_to_block 6 a6 b6 0 34 (by decide +kernel)
theorem yr6_1 : block (angChecks 6 a6 b6) 34 34 = true := angBlock_to_block 6 a6 b6 34 34 (by decide +kernel)
theorem yr6_2 : block (angChecks 6 a6 b6) 68 34 = true := angBlock_to_block 6 a6 b6 68 34 (by decide +kernel)
theorem yr6_3 : block (angChecks 6 a6 b6) 102 34 = true := angBlock_to_block 6 a6 b6 102 34 (by decide +kernel)
theorem yr6_4 : block (angChecks 6 a6 b6) 136 34 = true := angBlock_to_block 6 a6 b6 136 34 (by decide +kernel)
theorem yr6_5 : block (angChecks 6 a6 b6) 170 34 = true := angBlock_to_block 6 a6 b6 170 34 (by decide +kernel)
theorem yr6_6 : block (angChecks 6 a6 b6) 204 34 = true := angBlock_to_block 6 a6 b6 204 34 (by decide +kernel)
theorem yr6_7 : block (angChecks 6 a6 b6) 238 34 = true := angBlock_to_block 6 a6 b6 238 34 (by decide +kernel)
theorem yr6_8 : block (angChecks 6 a6 b6) 272 34 = true := angBlock_to_block 6 a6 b6 272 34 (by decide +kernel)
theorem yr6_9 : block (angChecks 6 a6 b6) 306 34 = true := angBlock_to_block 6 a6 b6 306 34 (by decide +kernel)
theorem yr6_10 : block (angChecks 6 a6 b6) 340 34 = true := angBlock_to_block 6 a6 b6 340 34 (by decide +kernel)
theorem yr6_11 : block (angChecks 6 a6 b6) 374 34 = true := angBlock_to_block 6 a6 b6 374 34 (by decide +kernel)
theorem yr6_12 : block (angChecks 6 a6 b6) 408 34 = true := angBlock_to_block 6 a6 b6 408 34 (by decide +kernel)
theorem yr6_13 : block (angChecks 6 a6 b6) 442 34 = true := angBlock_to_block 6 a6 b6 442 34 (by decide +kernel)
theorem yr6_14 : block (angChecks 6 a6 b6) 476 34 = true := angBlock_to_block 6 a6 b6 476 34 (by decide +kernel)
theorem yr6_15 : block (angChecks 6 a6 b6) 510 34 = true := angBlock_to_block 6 a6 b6 510 34 (by decide +kernel)
theorem yr6_16 : block (angChecks 6 a6 b6) 544 34 = true := angBlock_to_block 6 a6 b6 544 34 (by decide +kernel)
theorem yr6_17 : block (angChecks 6 a6 b6) 578 34 = true := angBlock_to_block 6 a6 b6 578 34 (by decide +kernel)
theorem yr6_18 : block (angChecks 6 a6 b6) 612 34 = true := angBlock_to_block 6 a6 b6 612 34 (by decide +kernel)
theorem yr6_19 : block (angChecks 6 a6 b6) 646 34 = true := angBlock_to_block 6 a6 b6 646 34 (by decide +kernel)
theorem yr6_20 : block (angChecks 6 a6 b6) 680 34 = true := angBlock_to_block 6 a6 b6 680 34 (by decide +kernel)
theorem yr6_21 : block (angChecks 6 a6 b6) 714 34 = true := angBlock_to_block 6 a6 b6 714 34 (by decide +kernel)
theorem yr6_22 : block (angChecks 6 a6 b6) 748 34 = true := angBlock_to_block 6 a6 b6 748 34 (by decide +kernel)
theorem yr6_23 : block (angChecks 6 a6 b6) 782 34 = true := angBlock_to_block 6 a6 b6 782 34 (by decide +kernel)
theorem yr6_24 : block (angChecks 6 a6 b6) 816 34 = true := angBlock_to_block 6 a6 b6 816 34 (by decide +kernel)
theorem yr6_25 : block (angChecks 6 a6 b6) 850 34 = true := angBlock_to_block 6 a6 b6 850 34 (by decide +kernel)
theorem yr6_26 : block (angChecks 6 a6 b6) 884 34 = true := angBlock_to_block 6 a6 b6 884 34 (by decide +kernel)
theorem yr6_27 : block (angChecks 6 a6 b6) 918 34 = true := angBlock_to_block 6 a6 b6 918 34 (by decide +kernel)
theorem yr6_28 : block (angChecks 6 a6 b6) 952 34 = true := angBlock_to_block 6 a6 b6 952 34 (by decide +kernel)
theorem yr6_29 : block (angChecks 6 a6 b6) 986 34 = true := angBlock_to_block 6 a6 b6 986 34 (by decide +kernel)
theorem yr6_30 : block (angChecks 6 a6 b6) 1020 6 = true := angBlock_to_block 6 a6 b6 1020 6 (by decide +kernel)
theorem yr6 : angularOK (ycell 6) (read a6) (read b6) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr6_0 yr6_1 rfl rfl) yr6_2 rfl rfl) yr6_3 rfl rfl) yr6_4 rfl rfl) yr6_5 rfl rfl) yr6_6 rfl rfl) yr6_7 rfl rfl) yr6_8 rfl rfl) yr6_9 rfl rfl) yr6_10 rfl rfl) yr6_11 rfl rfl) yr6_12 rfl rfl) yr6_13 rfl rfl) yr6_14 rfl rfl) yr6_15 rfl rfl) yr6_16 rfl rfl) yr6_17 rfl rfl) yr6_18 rfl rfl) yr6_19 rfl rfl) yr6_20 rfl rfl) yr6_21 rfl rfl) yr6_22 rfl rfl) yr6_23 rfl rfl) yr6_24 rfl rfl) yr6_25 rfl rfl) yr6_26 rfl rfl) yr6_27 rfl rfl) yr6_28 rfl rfl) yr6_29 rfl rfl) yr6_30 rfl rfl) (by decide +kernel)

def yv6 : PackedRows := yPacked 6
theorem yt6_0 : block (taylorOK (read b6) yv6) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 0 65 (by decide +kernel)
theorem yt6_1 : block (taylorOK (read b6) yv6) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 65 65 (by decide +kernel)
theorem yt6_2 : block (taylorOK (read b6) yv6) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 130 65 (by decide +kernel)
theorem yt6_3 : block (taylorOK (read b6) yv6) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 195 65 (by decide +kernel)
theorem yt6_4 : block (taylorOK (read b6) yv6) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 260 65 (by decide +kernel)
theorem yt6_5 : block (taylorOK (read b6) yv6) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 325 65 (by decide +kernel)
theorem yt6_6 : block (taylorOK (read b6) yv6) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 390 65 (by decide +kernel)
theorem yt6_7 : block (taylorOK (read b6) yv6) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 455 65 (by decide +kernel)
theorem yt6_8 : block (taylorOK (read b6) yv6) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 520 65 (by decide +kernel)
theorem yt6_9 : block (taylorOK (read b6) yv6) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 585 65 (by decide +kernel)
theorem yt6_10 : block (taylorOK (read b6) yv6) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 650 65 (by decide +kernel)
theorem yt6_11 : block (taylorOK (read b6) yv6) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 715 65 (by decide +kernel)
theorem yt6_12 : block (taylorOK (read b6) yv6) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 780 65 (by decide +kernel)
theorem yt6_13 : block (taylorOK (read b6) yv6) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 845 65 (by decide +kernel)
theorem yt6_14 : block (taylorOK (read b6) yv6) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 910 65 (by decide +kernel)
theorem yt6_15 : block (taylorOK (read b6) yv6) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b6 yv6 975 51 (by decide +kernel)
theorem yt6 : every (taylorOK (read b6) yv6) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt6_0 yt6_1 rfl rfl) yt6_2 rfl rfl) yt6_3 rfl rfl) yt6_4 rfl rfl) yt6_5 rfl rfl) yt6_6 rfl rfl) yt6_7 rfl rfl) yt6_8 rfl rfl) yt6_9 rfl rfl) yt6_10 rfl rfl) yt6_11 rfl rfl) yt6_12 rfl rfl) yt6_13 rfl rfl) yt6_14 rfl rfl) yt6_15 rfl rfl)
theorem yc6_0 : block (columnOK true (flip 6) yv6 ws angular6) 0 1 = true := by decide +kernel
theorem yc6_1 : block (columnOK true (flip 6) yv6 ws angular6) 1 1 = true := by decide +kernel
theorem yc6_2 : block (columnOK true (flip 6) yv6 ws angular6) 2 1 = true := by decide +kernel
theorem yc6_3 : block (columnOK true (flip 6) yv6 ws angular6) 3 1 = true := by decide +kernel
theorem yc6_4 : block (columnOK true (flip 6) yv6 ws angular6) 4 1 = true := by decide +kernel
theorem yc6_5 : block (columnOK true (flip 6) yv6 ws angular6) 5 1 = true := by decide +kernel
theorem yc6_6 : block (columnOK true (flip 6) yv6 ws angular6) 6 1 = true := by decide +kernel
theorem yc6_7 : block (columnOK true (flip 6) yv6 ws angular6) 7 1 = true := by decide +kernel
theorem yc6_8 : block (columnOK true (flip 6) yv6 ws angular6) 8 1 = true := by decide +kernel
theorem yc6_9 : block (columnOK true (flip 6) yv6 ws angular6) 9 1 = true := by decide +kernel
theorem yc6_10 : block (columnOK true (flip 6) yv6 ws angular6) 10 1 = true := by decide +kernel
theorem yc6_11 : block (columnOK true (flip 6) yv6 ws angular6) 11 1 = true := by decide +kernel
theorem yc6_12 : block (columnOK true (flip 6) yv6 ws angular6) 12 1 = true := by decide +kernel
theorem yc6_13 : block (columnOK true (flip 6) yv6 ws angular6) 13 1 = true := by decide +kernel
theorem yc6_14 : block (columnOK true (flip 6) yv6 ws angular6) 14 1 = true := by decide +kernel
theorem yc6_15 : block (columnOK true (flip 6) yv6 ws angular6) 15 1 = true := by decide +kernel
theorem yc6_16 : block (columnOK true (flip 6) yv6 ws angular6) 16 1 = true := by decide +kernel
theorem yc6_17 : block (columnOK true (flip 6) yv6 ws angular6) 17 1 = true := by decide +kernel
theorem yc6_18 : block (columnOK true (flip 6) yv6 ws angular6) 18 1 = true := by decide +kernel
theorem yc6_19 : block (columnOK true (flip 6) yv6 ws angular6) 19 1 = true := by decide +kernel
theorem yc6_20 : block (columnOK true (flip 6) yv6 ws angular6) 20 1 = true := by decide +kernel
theorem yc6_21 : block (columnOK true (flip 6) yv6 ws angular6) 21 1 = true := by decide +kernel
theorem yc6_22 : block (columnOK true (flip 6) yv6 ws angular6) 22 1 = true := by decide +kernel
theorem yc6_23 : block (columnOK true (flip 6) yv6 ws angular6) 23 1 = true := by decide +kernel
theorem yc6_24 : block (columnOK true (flip 6) yv6 ws angular6) 24 1 = true := by decide +kernel
theorem yc6_25 : block (columnOK true (flip 6) yv6 ws angular6) 25 1 = true := by decide +kernel
theorem yc6_26 : block (columnOK true (flip 6) yv6 ws angular6) 26 1 = true := by decide +kernel
theorem yc6_27 : block (columnOK true (flip 6) yv6 ws angular6) 27 1 = true := by decide +kernel
theorem yc6_28 : block (columnOK true (flip 6) yv6 ws angular6) 28 1 = true := by decide +kernel
theorem yc6_29 : block (columnOK true (flip 6) yv6 ws angular6) 29 1 = true := by decide +kernel
theorem yc6_30 : block (columnOK true (flip 6) yv6 ws angular6) 30 1 = true := by decide +kernel
theorem yc6_31 : block (columnOK true (flip 6) yv6 ws angular6) 31 1 = true := by decide +kernel
theorem yc6_32 : block (columnOK true (flip 6) yv6 ws angular6) 32 1 = true := by decide +kernel
theorem yc6_33 : block (columnOK true (flip 6) yv6 ws angular6) 33 1 = true := by decide +kernel
theorem yc6_34 : block (columnOK true (flip 6) yv6 ws angular6) 34 1 = true := by decide +kernel
theorem yc6_35 : block (columnOK true (flip 6) yv6 ws angular6) 35 1 = true := by decide +kernel
theorem yc6_36 : block (columnOK true (flip 6) yv6 ws angular6) 36 1 = true := by decide +kernel
theorem yc6_37 : block (columnOK true (flip 6) yv6 ws angular6) 37 1 = true := by decide +kernel
theorem yc6_38 : block (columnOK true (flip 6) yv6 ws angular6) 38 1 = true := by decide +kernel
theorem yc6_39 : block (columnOK true (flip 6) yv6 ws angular6) 39 1 = true := by decide +kernel
theorem yc6_40 : block (columnOK true (flip 6) yv6 ws angular6) 40 1 = true := by decide +kernel
theorem yc6_41 : block (columnOK true (flip 6) yv6 ws angular6) 41 1 = true := by decide +kernel
theorem yc6_42 : block (columnOK true (flip 6) yv6 ws angular6) 42 1 = true := by decide +kernel
theorem yc6_43 : block (columnOK true (flip 6) yv6 ws angular6) 43 1 = true := by decide +kernel
theorem yc6_44 : block (columnOK true (flip 6) yv6 ws angular6) 44 1 = true := by decide +kernel
theorem yc6_45 : block (columnOK true (flip 6) yv6 ws angular6) 45 1 = true := by decide +kernel
theorem yc6_46 : block (columnOK true (flip 6) yv6 ws angular6) 46 1 = true := by decide +kernel
theorem yc6_47 : block (columnOK true (flip 6) yv6 ws angular6) 47 1 = true := by decide +kernel
theorem yc6_48 : block (columnOK true (flip 6) yv6 ws angular6) 48 1 = true := by decide +kernel
theorem yc6_49 : block (columnOK true (flip 6) yv6 ws angular6) 49 1 = true := by decide +kernel
theorem yc6_50 : block (columnOK true (flip 6) yv6 ws angular6) 50 1 = true := by decide +kernel
theorem yc6_51 : block (columnOK true (flip 6) yv6 ws angular6) 51 1 = true := by decide +kernel
theorem yc6_52 : block (columnOK true (flip 6) yv6 ws angular6) 52 1 = true := by decide +kernel
theorem yc6_53 : block (columnOK true (flip 6) yv6 ws angular6) 53 1 = true := by decide +kernel
theorem yc6_54 : block (columnOK true (flip 6) yv6 ws angular6) 54 1 = true := by decide +kernel
theorem yc6_55 : block (columnOK true (flip 6) yv6 ws angular6) 55 1 = true := by decide +kernel
theorem yc6_56 : block (columnOK true (flip 6) yv6 ws angular6) 56 1 = true := by decide +kernel
theorem yc6_57 : block (columnOK true (flip 6) yv6 ws angular6) 57 1 = true := by decide +kernel
theorem yc6_58 : block (columnOK true (flip 6) yv6 ws angular6) 58 1 = true := by decide +kernel
theorem yc6_59 : block (columnOK true (flip 6) yv6 ws angular6) 59 1 = true := by decide +kernel
theorem yc6_60 : block (columnOK true (flip 6) yv6 ws angular6) 60 1 = true := by decide +kernel
theorem yc6 : every (columnOK true (flip 6) yv6 ws angular6) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc6_0 yc6_1 rfl rfl) yc6_2 rfl rfl) yc6_3 rfl rfl) yc6_4 rfl rfl) yc6_5 rfl rfl) yc6_6 rfl rfl) yc6_7 rfl rfl) yc6_8 rfl rfl) yc6_9 rfl rfl) yc6_10 rfl rfl) yc6_11 rfl rfl) yc6_12 rfl rfl) yc6_13 rfl rfl) yc6_14 rfl rfl) yc6_15 rfl rfl) yc6_16 rfl rfl) yc6_17 rfl rfl) yc6_18 rfl rfl) yc6_19 rfl rfl) yc6_20 rfl rfl) yc6_21 rfl rfl) yc6_22 rfl rfl) yc6_23 rfl rfl) yc6_24 rfl rfl) yc6_25 rfl rfl) yc6_26 rfl rfl) yc6_27 rfl rfl) yc6_28 rfl rfl) yc6_29 rfl rfl) yc6_30 rfl rfl) yc6_31 rfl rfl) yc6_32 rfl rfl) yc6_33 rfl rfl) yc6_34 rfl rfl) yc6_35 rfl rfl) yc6_36 rfl rfl) yc6_37 rfl rfl) yc6_38 rfl rfl) yc6_39 rfl rfl) yc6_40 rfl rfl) yc6_41 rfl rfl) yc6_42 rfl rfl) yc6_43 rfl rfl) yc6_44 rfl rfl) yc6_45 rfl rfl) yc6_46 rfl rfl) yc6_47 rfl rfl) yc6_48 rfl rfl) yc6_49 rfl rfl) yc6_50 rfl rfl) yc6_51 rfl rfl) yc6_52 rfl rfl) yc6_53 rfl rfl) yc6_54 rfl rfl) yc6_55 rfl rfl) yc6_56 rfl rfl) yc6_57 rfl rfl) yc6_58 rfl rfl) yc6_59 rfl rfl) yc6_60 rfl rfl)
theorem yl6 : link 1026 true (flip 6) (read b6) yv6 ws angular6 = true :=
  linkFull yt6 yc6 (by decide +kernel)
theorem mid6 : intermediateOK angular6 = true := by decide +kernel
theorem yc103_0 : block (columnOK true (flip 103) yv6 ws angular103) 0 1 = true := by decide +kernel
theorem yc103_1 : block (columnOK true (flip 103) yv6 ws angular103) 1 1 = true := by decide +kernel
theorem yc103_2 : block (columnOK true (flip 103) yv6 ws angular103) 2 1 = true := by decide +kernel
theorem yc103_3 : block (columnOK true (flip 103) yv6 ws angular103) 3 1 = true := by decide +kernel
theorem yc103_4 : block (columnOK true (flip 103) yv6 ws angular103) 4 1 = true := by decide +kernel
theorem yc103_5 : block (columnOK true (flip 103) yv6 ws angular103) 5 1 = true := by decide +kernel
theorem yc103_6 : block (columnOK true (flip 103) yv6 ws angular103) 6 1 = true := by decide +kernel
theorem yc103_7 : block (columnOK true (flip 103) yv6 ws angular103) 7 1 = true := by decide +kernel
theorem yc103_8 : block (columnOK true (flip 103) yv6 ws angular103) 8 1 = true := by decide +kernel
theorem yc103_9 : block (columnOK true (flip 103) yv6 ws angular103) 9 1 = true := by decide +kernel
theorem yc103_10 : block (columnOK true (flip 103) yv6 ws angular103) 10 1 = true := by decide +kernel
theorem yc103_11 : block (columnOK true (flip 103) yv6 ws angular103) 11 1 = true := by decide +kernel
theorem yc103_12 : block (columnOK true (flip 103) yv6 ws angular103) 12 1 = true := by decide +kernel
theorem yc103_13 : block (columnOK true (flip 103) yv6 ws angular103) 13 1 = true := by decide +kernel
theorem yc103_14 : block (columnOK true (flip 103) yv6 ws angular103) 14 1 = true := by decide +kernel
theorem yc103_15 : block (columnOK true (flip 103) yv6 ws angular103) 15 1 = true := by decide +kernel
theorem yc103_16 : block (columnOK true (flip 103) yv6 ws angular103) 16 1 = true := by decide +kernel
theorem yc103_17 : block (columnOK true (flip 103) yv6 ws angular103) 17 1 = true := by decide +kernel
theorem yc103_18 : block (columnOK true (flip 103) yv6 ws angular103) 18 1 = true := by decide +kernel
theorem yc103_19 : block (columnOK true (flip 103) yv6 ws angular103) 19 1 = true := by decide +kernel
theorem yc103_20 : block (columnOK true (flip 103) yv6 ws angular103) 20 1 = true := by decide +kernel
theorem yc103_21 : block (columnOK true (flip 103) yv6 ws angular103) 21 1 = true := by decide +kernel
theorem yc103_22 : block (columnOK true (flip 103) yv6 ws angular103) 22 1 = true := by decide +kernel
theorem yc103_23 : block (columnOK true (flip 103) yv6 ws angular103) 23 1 = true := by decide +kernel
theorem yc103_24 : block (columnOK true (flip 103) yv6 ws angular103) 24 1 = true := by decide +kernel
theorem yc103_25 : block (columnOK true (flip 103) yv6 ws angular103) 25 1 = true := by decide +kernel
theorem yc103_26 : block (columnOK true (flip 103) yv6 ws angular103) 26 1 = true := by decide +kernel
theorem yc103_27 : block (columnOK true (flip 103) yv6 ws angular103) 27 1 = true := by decide +kernel
theorem yc103_28 : block (columnOK true (flip 103) yv6 ws angular103) 28 1 = true := by decide +kernel
theorem yc103_29 : block (columnOK true (flip 103) yv6 ws angular103) 29 1 = true := by decide +kernel
theorem yc103_30 : block (columnOK true (flip 103) yv6 ws angular103) 30 1 = true := by decide +kernel
theorem yc103_31 : block (columnOK true (flip 103) yv6 ws angular103) 31 1 = true := by decide +kernel
theorem yc103_32 : block (columnOK true (flip 103) yv6 ws angular103) 32 1 = true := by decide +kernel
theorem yc103_33 : block (columnOK true (flip 103) yv6 ws angular103) 33 1 = true := by decide +kernel
theorem yc103_34 : block (columnOK true (flip 103) yv6 ws angular103) 34 1 = true := by decide +kernel
theorem yc103_35 : block (columnOK true (flip 103) yv6 ws angular103) 35 1 = true := by decide +kernel
theorem yc103_36 : block (columnOK true (flip 103) yv6 ws angular103) 36 1 = true := by decide +kernel
theorem yc103_37 : block (columnOK true (flip 103) yv6 ws angular103) 37 1 = true := by decide +kernel
theorem yc103_38 : block (columnOK true (flip 103) yv6 ws angular103) 38 1 = true := by decide +kernel
theorem yc103_39 : block (columnOK true (flip 103) yv6 ws angular103) 39 1 = true := by decide +kernel
theorem yc103_40 : block (columnOK true (flip 103) yv6 ws angular103) 40 1 = true := by decide +kernel
theorem yc103_41 : block (columnOK true (flip 103) yv6 ws angular103) 41 1 = true := by decide +kernel
theorem yc103_42 : block (columnOK true (flip 103) yv6 ws angular103) 42 1 = true := by decide +kernel
theorem yc103_43 : block (columnOK true (flip 103) yv6 ws angular103) 43 1 = true := by decide +kernel
theorem yc103_44 : block (columnOK true (flip 103) yv6 ws angular103) 44 1 = true := by decide +kernel
theorem yc103_45 : block (columnOK true (flip 103) yv6 ws angular103) 45 1 = true := by decide +kernel
theorem yc103_46 : block (columnOK true (flip 103) yv6 ws angular103) 46 1 = true := by decide +kernel
theorem yc103_47 : block (columnOK true (flip 103) yv6 ws angular103) 47 1 = true := by decide +kernel
theorem yc103_48 : block (columnOK true (flip 103) yv6 ws angular103) 48 1 = true := by decide +kernel
theorem yc103_49 : block (columnOK true (flip 103) yv6 ws angular103) 49 1 = true := by decide +kernel
theorem yc103_50 : block (columnOK true (flip 103) yv6 ws angular103) 50 1 = true := by decide +kernel
theorem yc103_51 : block (columnOK true (flip 103) yv6 ws angular103) 51 1 = true := by decide +kernel
theorem yc103_52 : block (columnOK true (flip 103) yv6 ws angular103) 52 1 = true := by decide +kernel
theorem yc103_53 : block (columnOK true (flip 103) yv6 ws angular103) 53 1 = true := by decide +kernel
theorem yc103_54 : block (columnOK true (flip 103) yv6 ws angular103) 54 1 = true := by decide +kernel
theorem yc103_55 : block (columnOK true (flip 103) yv6 ws angular103) 55 1 = true := by decide +kernel
theorem yc103_56 : block (columnOK true (flip 103) yv6 ws angular103) 56 1 = true := by decide +kernel
theorem yc103_57 : block (columnOK true (flip 103) yv6 ws angular103) 57 1 = true := by decide +kernel
theorem yc103_58 : block (columnOK true (flip 103) yv6 ws angular103) 58 1 = true := by decide +kernel
theorem yc103_59 : block (columnOK true (flip 103) yv6 ws angular103) 59 1 = true := by decide +kernel
theorem yc103_60 : block (columnOK true (flip 103) yv6 ws angular103) 60 1 = true := by decide +kernel
theorem yc103 : every (columnOK true (flip 103) yv6 ws angular103) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc103_0 yc103_1 rfl rfl) yc103_2 rfl rfl) yc103_3 rfl rfl) yc103_4 rfl rfl) yc103_5 rfl rfl) yc103_6 rfl rfl) yc103_7 rfl rfl) yc103_8 rfl rfl) yc103_9 rfl rfl) yc103_10 rfl rfl) yc103_11 rfl rfl) yc103_12 rfl rfl) yc103_13 rfl rfl) yc103_14 rfl rfl) yc103_15 rfl rfl) yc103_16 rfl rfl) yc103_17 rfl rfl) yc103_18 rfl rfl) yc103_19 rfl rfl) yc103_20 rfl rfl) yc103_21 rfl rfl) yc103_22 rfl rfl) yc103_23 rfl rfl) yc103_24 rfl rfl) yc103_25 rfl rfl) yc103_26 rfl rfl) yc103_27 rfl rfl) yc103_28 rfl rfl) yc103_29 rfl rfl) yc103_30 rfl rfl) yc103_31 rfl rfl) yc103_32 rfl rfl) yc103_33 rfl rfl) yc103_34 rfl rfl) yc103_35 rfl rfl) yc103_36 rfl rfl) yc103_37 rfl rfl) yc103_38 rfl rfl) yc103_39 rfl rfl) yc103_40 rfl rfl) yc103_41 rfl rfl) yc103_42 rfl rfl) yc103_43 rfl rfl) yc103_44 rfl rfl) yc103_45 rfl rfl) yc103_46 rfl rfl) yc103_47 rfl rfl) yc103_48 rfl rfl) yc103_49 rfl rfl) yc103_50 rfl rfl) yc103_51 rfl rfl) yc103_52 rfl rfl) yc103_53 rfl rfl) yc103_54 rfl rfl) yc103_55 rfl rfl) yc103_56 rfl rfl) yc103_57 rfl rfl) yc103_58 rfl rfl) yc103_59 rfl rfl) yc103_60 rfl rfl)
theorem yl103 : link 1026 true (flip 103) (read b6) yv6 ws angular103 = true :=
  linkFull yt6 yc103 (by decide +kernel)
theorem mid103 : intermediateOK angular103 = true := by decide +kernel
