import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a90 : Data := yReal 90
def b90 : Data := yImag 90
theorem yr90_0 : block (angChecks 90 a90 b90) 0 34 = true := angBlock_to_block 90 a90 b90 0 34 (by decide +kernel)
theorem yr90_1 : block (angChecks 90 a90 b90) 34 34 = true := angBlock_to_block 90 a90 b90 34 34 (by decide +kernel)
theorem yr90_2 : block (angChecks 90 a90 b90) 68 34 = true := angBlock_to_block 90 a90 b90 68 34 (by decide +kernel)
theorem yr90_3 : block (angChecks 90 a90 b90) 102 34 = true := angBlock_to_block 90 a90 b90 102 34 (by decide +kernel)
theorem yr90_4 : block (angChecks 90 a90 b90) 136 34 = true := angBlock_to_block 90 a90 b90 136 34 (by decide +kernel)
theorem yr90_5 : block (angChecks 90 a90 b90) 170 34 = true := angBlock_to_block 90 a90 b90 170 34 (by decide +kernel)
theorem yr90_6 : block (angChecks 90 a90 b90) 204 34 = true := angBlock_to_block 90 a90 b90 204 34 (by decide +kernel)
theorem yr90_7 : block (angChecks 90 a90 b90) 238 34 = true := angBlock_to_block 90 a90 b90 238 34 (by decide +kernel)
theorem yr90_8 : block (angChecks 90 a90 b90) 272 34 = true := angBlock_to_block 90 a90 b90 272 34 (by decide +kernel)
theorem yr90_9 : block (angChecks 90 a90 b90) 306 34 = true := angBlock_to_block 90 a90 b90 306 34 (by decide +kernel)
theorem yr90_10 : block (angChecks 90 a90 b90) 340 34 = true := angBlock_to_block 90 a90 b90 340 34 (by decide +kernel)
theorem yr90_11 : block (angChecks 90 a90 b90) 374 34 = true := angBlock_to_block 90 a90 b90 374 34 (by decide +kernel)
theorem yr90_12 : block (angChecks 90 a90 b90) 408 34 = true := angBlock_to_block 90 a90 b90 408 34 (by decide +kernel)
theorem yr90_13 : block (angChecks 90 a90 b90) 442 34 = true := angBlock_to_block 90 a90 b90 442 34 (by decide +kernel)
theorem yr90_14 : block (angChecks 90 a90 b90) 476 34 = true := angBlock_to_block 90 a90 b90 476 34 (by decide +kernel)
theorem yr90_15 : block (angChecks 90 a90 b90) 510 34 = true := angBlock_to_block 90 a90 b90 510 34 (by decide +kernel)
theorem yr90_16 : block (angChecks 90 a90 b90) 544 34 = true := angBlock_to_block 90 a90 b90 544 34 (by decide +kernel)
theorem yr90_17 : block (angChecks 90 a90 b90) 578 34 = true := angBlock_to_block 90 a90 b90 578 34 (by decide +kernel)
theorem yr90_18 : block (angChecks 90 a90 b90) 612 34 = true := angBlock_to_block 90 a90 b90 612 34 (by decide +kernel)
theorem yr90_19 : block (angChecks 90 a90 b90) 646 34 = true := angBlock_to_block 90 a90 b90 646 34 (by decide +kernel)
theorem yr90_20 : block (angChecks 90 a90 b90) 680 34 = true := angBlock_to_block 90 a90 b90 680 34 (by decide +kernel)
theorem yr90_21 : block (angChecks 90 a90 b90) 714 34 = true := angBlock_to_block 90 a90 b90 714 34 (by decide +kernel)
theorem yr90_22 : block (angChecks 90 a90 b90) 748 34 = true := angBlock_to_block 90 a90 b90 748 34 (by decide +kernel)
theorem yr90_23 : block (angChecks 90 a90 b90) 782 34 = true := angBlock_to_block 90 a90 b90 782 34 (by decide +kernel)
theorem yr90_24 : block (angChecks 90 a90 b90) 816 34 = true := angBlock_to_block 90 a90 b90 816 34 (by decide +kernel)
theorem yr90_25 : block (angChecks 90 a90 b90) 850 34 = true := angBlock_to_block 90 a90 b90 850 34 (by decide +kernel)
theorem yr90_26 : block (angChecks 90 a90 b90) 884 34 = true := angBlock_to_block 90 a90 b90 884 34 (by decide +kernel)
theorem yr90_27 : block (angChecks 90 a90 b90) 918 34 = true := angBlock_to_block 90 a90 b90 918 34 (by decide +kernel)
theorem yr90_28 : block (angChecks 90 a90 b90) 952 34 = true := angBlock_to_block 90 a90 b90 952 34 (by decide +kernel)
theorem yr90_29 : block (angChecks 90 a90 b90) 986 34 = true := angBlock_to_block 90 a90 b90 986 34 (by decide +kernel)
theorem yr90_30 : block (angChecks 90 a90 b90) 1020 6 = true := angBlock_to_block 90 a90 b90 1020 6 (by decide +kernel)
theorem yr90 : angularOK (ycell 90) (read a90) (read b90) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr90_0 yr90_1 rfl rfl) yr90_2 rfl rfl) yr90_3 rfl rfl) yr90_4 rfl rfl) yr90_5 rfl rfl) yr90_6 rfl rfl) yr90_7 rfl rfl) yr90_8 rfl rfl) yr90_9 rfl rfl) yr90_10 rfl rfl) yr90_11 rfl rfl) yr90_12 rfl rfl) yr90_13 rfl rfl) yr90_14 rfl rfl) yr90_15 rfl rfl) yr90_16 rfl rfl) yr90_17 rfl rfl) yr90_18 rfl rfl) yr90_19 rfl rfl) yr90_20 rfl rfl) yr90_21 rfl rfl) yr90_22 rfl rfl) yr90_23 rfl rfl) yr90_24 rfl rfl) yr90_25 rfl rfl) yr90_26 rfl rfl) yr90_27 rfl rfl) yr90_28 rfl rfl) yr90_29 rfl rfl) yr90_30 rfl rfl) (by decide +kernel)

def yv90 : PackedRows := yPacked 90
theorem yt90_0 : block (taylorOK (read b90) yv90) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 0 65 (by decide +kernel)
theorem yt90_1 : block (taylorOK (read b90) yv90) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 65 65 (by decide +kernel)
theorem yt90_2 : block (taylorOK (read b90) yv90) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 130 65 (by decide +kernel)
theorem yt90_3 : block (taylorOK (read b90) yv90) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 195 65 (by decide +kernel)
theorem yt90_4 : block (taylorOK (read b90) yv90) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 260 65 (by decide +kernel)
theorem yt90_5 : block (taylorOK (read b90) yv90) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 325 65 (by decide +kernel)
theorem yt90_6 : block (taylorOK (read b90) yv90) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 390 65 (by decide +kernel)
theorem yt90_7 : block (taylorOK (read b90) yv90) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 455 65 (by decide +kernel)
theorem yt90_8 : block (taylorOK (read b90) yv90) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 520 65 (by decide +kernel)
theorem yt90_9 : block (taylorOK (read b90) yv90) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 585 65 (by decide +kernel)
theorem yt90_10 : block (taylorOK (read b90) yv90) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 650 65 (by decide +kernel)
theorem yt90_11 : block (taylorOK (read b90) yv90) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 715 65 (by decide +kernel)
theorem yt90_12 : block (taylorOK (read b90) yv90) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 780 65 (by decide +kernel)
theorem yt90_13 : block (taylorOK (read b90) yv90) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 845 65 (by decide +kernel)
theorem yt90_14 : block (taylorOK (read b90) yv90) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 910 65 (by decide +kernel)
theorem yt90_15 : block (taylorOK (read b90) yv90) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b90 yv90 975 51 (by decide +kernel)
theorem yt90 : every (taylorOK (read b90) yv90) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt90_0 yt90_1 rfl rfl) yt90_2 rfl rfl) yt90_3 rfl rfl) yt90_4 rfl rfl) yt90_5 rfl rfl) yt90_6 rfl rfl) yt90_7 rfl rfl) yt90_8 rfl rfl) yt90_9 rfl rfl) yt90_10 rfl rfl) yt90_11 rfl rfl) yt90_12 rfl rfl) yt90_13 rfl rfl) yt90_14 rfl rfl) yt90_15 rfl rfl)
theorem yc90_0 : block (columnOK true (flip 90) yv90 ws angular90) 0 1 = true := by decide +kernel
theorem yc90_1 : block (columnOK true (flip 90) yv90 ws angular90) 1 1 = true := by decide +kernel
theorem yc90_2 : block (columnOK true (flip 90) yv90 ws angular90) 2 1 = true := by decide +kernel
theorem yc90_3 : block (columnOK true (flip 90) yv90 ws angular90) 3 1 = true := by decide +kernel
theorem yc90_4 : block (columnOK true (flip 90) yv90 ws angular90) 4 1 = true := by decide +kernel
theorem yc90_5 : block (columnOK true (flip 90) yv90 ws angular90) 5 1 = true := by decide +kernel
theorem yc90_6 : block (columnOK true (flip 90) yv90 ws angular90) 6 1 = true := by decide +kernel
theorem yc90_7 : block (columnOK true (flip 90) yv90 ws angular90) 7 1 = true := by decide +kernel
theorem yc90_8 : block (columnOK true (flip 90) yv90 ws angular90) 8 1 = true := by decide +kernel
theorem yc90_9 : block (columnOK true (flip 90) yv90 ws angular90) 9 1 = true := by decide +kernel
theorem yc90_10 : block (columnOK true (flip 90) yv90 ws angular90) 10 1 = true := by decide +kernel
theorem yc90_11 : block (columnOK true (flip 90) yv90 ws angular90) 11 1 = true := by decide +kernel
theorem yc90_12 : block (columnOK true (flip 90) yv90 ws angular90) 12 1 = true := by decide +kernel
theorem yc90_13 : block (columnOK true (flip 90) yv90 ws angular90) 13 1 = true := by decide +kernel
theorem yc90_14 : block (columnOK true (flip 90) yv90 ws angular90) 14 1 = true := by decide +kernel
theorem yc90_15 : block (columnOK true (flip 90) yv90 ws angular90) 15 1 = true := by decide +kernel
theorem yc90_16 : block (columnOK true (flip 90) yv90 ws angular90) 16 1 = true := by decide +kernel
theorem yc90_17 : block (columnOK true (flip 90) yv90 ws angular90) 17 1 = true := by decide +kernel
theorem yc90_18 : block (columnOK true (flip 90) yv90 ws angular90) 18 1 = true := by decide +kernel
theorem yc90_19 : block (columnOK true (flip 90) yv90 ws angular90) 19 1 = true := by decide +kernel
theorem yc90_20 : block (columnOK true (flip 90) yv90 ws angular90) 20 1 = true := by decide +kernel
theorem yc90_21 : block (columnOK true (flip 90) yv90 ws angular90) 21 1 = true := by decide +kernel
theorem yc90_22 : block (columnOK true (flip 90) yv90 ws angular90) 22 1 = true := by decide +kernel
theorem yc90_23 : block (columnOK true (flip 90) yv90 ws angular90) 23 1 = true := by decide +kernel
theorem yc90_24 : block (columnOK true (flip 90) yv90 ws angular90) 24 1 = true := by decide +kernel
theorem yc90_25 : block (columnOK true (flip 90) yv90 ws angular90) 25 1 = true := by decide +kernel
theorem yc90_26 : block (columnOK true (flip 90) yv90 ws angular90) 26 1 = true := by decide +kernel
theorem yc90_27 : block (columnOK true (flip 90) yv90 ws angular90) 27 1 = true := by decide +kernel
theorem yc90_28 : block (columnOK true (flip 90) yv90 ws angular90) 28 1 = true := by decide +kernel
theorem yc90_29 : block (columnOK true (flip 90) yv90 ws angular90) 29 1 = true := by decide +kernel
theorem yc90_30 : block (columnOK true (flip 90) yv90 ws angular90) 30 1 = true := by decide +kernel
theorem yc90_31 : block (columnOK true (flip 90) yv90 ws angular90) 31 1 = true := by decide +kernel
theorem yc90_32 : block (columnOK true (flip 90) yv90 ws angular90) 32 1 = true := by decide +kernel
theorem yc90_33 : block (columnOK true (flip 90) yv90 ws angular90) 33 1 = true := by decide +kernel
theorem yc90_34 : block (columnOK true (flip 90) yv90 ws angular90) 34 1 = true := by decide +kernel
theorem yc90_35 : block (columnOK true (flip 90) yv90 ws angular90) 35 1 = true := by decide +kernel
theorem yc90_36 : block (columnOK true (flip 90) yv90 ws angular90) 36 1 = true := by decide +kernel
theorem yc90_37 : block (columnOK true (flip 90) yv90 ws angular90) 37 1 = true := by decide +kernel
theorem yc90_38 : block (columnOK true (flip 90) yv90 ws angular90) 38 1 = true := by decide +kernel
theorem yc90_39 : block (columnOK true (flip 90) yv90 ws angular90) 39 1 = true := by decide +kernel
theorem yc90_40 : block (columnOK true (flip 90) yv90 ws angular90) 40 1 = true := by decide +kernel
theorem yc90_41 : block (columnOK true (flip 90) yv90 ws angular90) 41 1 = true := by decide +kernel
theorem yc90_42 : block (columnOK true (flip 90) yv90 ws angular90) 42 1 = true := by decide +kernel
theorem yc90_43 : block (columnOK true (flip 90) yv90 ws angular90) 43 1 = true := by decide +kernel
theorem yc90_44 : block (columnOK true (flip 90) yv90 ws angular90) 44 1 = true := by decide +kernel
theorem yc90_45 : block (columnOK true (flip 90) yv90 ws angular90) 45 1 = true := by decide +kernel
theorem yc90_46 : block (columnOK true (flip 90) yv90 ws angular90) 46 1 = true := by decide +kernel
theorem yc90_47 : block (columnOK true (flip 90) yv90 ws angular90) 47 1 = true := by decide +kernel
theorem yc90_48 : block (columnOK true (flip 90) yv90 ws angular90) 48 1 = true := by decide +kernel
theorem yc90_49 : block (columnOK true (flip 90) yv90 ws angular90) 49 1 = true := by decide +kernel
theorem yc90_50 : block (columnOK true (flip 90) yv90 ws angular90) 50 1 = true := by decide +kernel
theorem yc90_51 : block (columnOK true (flip 90) yv90 ws angular90) 51 1 = true := by decide +kernel
theorem yc90_52 : block (columnOK true (flip 90) yv90 ws angular90) 52 1 = true := by decide +kernel
theorem yc90_53 : block (columnOK true (flip 90) yv90 ws angular90) 53 1 = true := by decide +kernel
theorem yc90_54 : block (columnOK true (flip 90) yv90 ws angular90) 54 1 = true := by decide +kernel
theorem yc90_55 : block (columnOK true (flip 90) yv90 ws angular90) 55 1 = true := by decide +kernel
theorem yc90_56 : block (columnOK true (flip 90) yv90 ws angular90) 56 1 = true := by decide +kernel
theorem yc90_57 : block (columnOK true (flip 90) yv90 ws angular90) 57 1 = true := by decide +kernel
theorem yc90_58 : block (columnOK true (flip 90) yv90 ws angular90) 58 1 = true := by decide +kernel
theorem yc90_59 : block (columnOK true (flip 90) yv90 ws angular90) 59 1 = true := by decide +kernel
theorem yc90_60 : block (columnOK true (flip 90) yv90 ws angular90) 60 1 = true := by decide +kernel
theorem yc90 : every (columnOK true (flip 90) yv90 ws angular90) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc90_0 yc90_1 rfl rfl) yc90_2 rfl rfl) yc90_3 rfl rfl) yc90_4 rfl rfl) yc90_5 rfl rfl) yc90_6 rfl rfl) yc90_7 rfl rfl) yc90_8 rfl rfl) yc90_9 rfl rfl) yc90_10 rfl rfl) yc90_11 rfl rfl) yc90_12 rfl rfl) yc90_13 rfl rfl) yc90_14 rfl rfl) yc90_15 rfl rfl) yc90_16 rfl rfl) yc90_17 rfl rfl) yc90_18 rfl rfl) yc90_19 rfl rfl) yc90_20 rfl rfl) yc90_21 rfl rfl) yc90_22 rfl rfl) yc90_23 rfl rfl) yc90_24 rfl rfl) yc90_25 rfl rfl) yc90_26 rfl rfl) yc90_27 rfl rfl) yc90_28 rfl rfl) yc90_29 rfl rfl) yc90_30 rfl rfl) yc90_31 rfl rfl) yc90_32 rfl rfl) yc90_33 rfl rfl) yc90_34 rfl rfl) yc90_35 rfl rfl) yc90_36 rfl rfl) yc90_37 rfl rfl) yc90_38 rfl rfl) yc90_39 rfl rfl) yc90_40 rfl rfl) yc90_41 rfl rfl) yc90_42 rfl rfl) yc90_43 rfl rfl) yc90_44 rfl rfl) yc90_45 rfl rfl) yc90_46 rfl rfl) yc90_47 rfl rfl) yc90_48 rfl rfl) yc90_49 rfl rfl) yc90_50 rfl rfl) yc90_51 rfl rfl) yc90_52 rfl rfl) yc90_53 rfl rfl) yc90_54 rfl rfl) yc90_55 rfl rfl) yc90_56 rfl rfl) yc90_57 rfl rfl) yc90_58 rfl rfl) yc90_59 rfl rfl) yc90_60 rfl rfl)
theorem yl90 : link 1026 true (flip 90) (read b90) yv90 ws angular90 = true :=
  linkFull yt90 yc90 (by decide +kernel)
theorem mid90 : intermediateOK angular90 = true := by decide +kernel
theorem yc187_0 : block (columnOK true (flip 187) yv90 ws angular187) 0 1 = true := by decide +kernel
theorem yc187_1 : block (columnOK true (flip 187) yv90 ws angular187) 1 1 = true := by decide +kernel
theorem yc187_2 : block (columnOK true (flip 187) yv90 ws angular187) 2 1 = true := by decide +kernel
theorem yc187_3 : block (columnOK true (flip 187) yv90 ws angular187) 3 1 = true := by decide +kernel
theorem yc187_4 : block (columnOK true (flip 187) yv90 ws angular187) 4 1 = true := by decide +kernel
theorem yc187_5 : block (columnOK true (flip 187) yv90 ws angular187) 5 1 = true := by decide +kernel
theorem yc187_6 : block (columnOK true (flip 187) yv90 ws angular187) 6 1 = true := by decide +kernel
theorem yc187_7 : block (columnOK true (flip 187) yv90 ws angular187) 7 1 = true := by decide +kernel
theorem yc187_8 : block (columnOK true (flip 187) yv90 ws angular187) 8 1 = true := by decide +kernel
theorem yc187_9 : block (columnOK true (flip 187) yv90 ws angular187) 9 1 = true := by decide +kernel
theorem yc187_10 : block (columnOK true (flip 187) yv90 ws angular187) 10 1 = true := by decide +kernel
theorem yc187_11 : block (columnOK true (flip 187) yv90 ws angular187) 11 1 = true := by decide +kernel
theorem yc187_12 : block (columnOK true (flip 187) yv90 ws angular187) 12 1 = true := by decide +kernel
theorem yc187_13 : block (columnOK true (flip 187) yv90 ws angular187) 13 1 = true := by decide +kernel
theorem yc187_14 : block (columnOK true (flip 187) yv90 ws angular187) 14 1 = true := by decide +kernel
theorem yc187_15 : block (columnOK true (flip 187) yv90 ws angular187) 15 1 = true := by decide +kernel
theorem yc187_16 : block (columnOK true (flip 187) yv90 ws angular187) 16 1 = true := by decide +kernel
theorem yc187_17 : block (columnOK true (flip 187) yv90 ws angular187) 17 1 = true := by decide +kernel
theorem yc187_18 : block (columnOK true (flip 187) yv90 ws angular187) 18 1 = true := by decide +kernel
theorem yc187_19 : block (columnOK true (flip 187) yv90 ws angular187) 19 1 = true := by decide +kernel
theorem yc187_20 : block (columnOK true (flip 187) yv90 ws angular187) 20 1 = true := by decide +kernel
theorem yc187_21 : block (columnOK true (flip 187) yv90 ws angular187) 21 1 = true := by decide +kernel
theorem yc187_22 : block (columnOK true (flip 187) yv90 ws angular187) 22 1 = true := by decide +kernel
theorem yc187_23 : block (columnOK true (flip 187) yv90 ws angular187) 23 1 = true := by decide +kernel
theorem yc187_24 : block (columnOK true (flip 187) yv90 ws angular187) 24 1 = true := by decide +kernel
theorem yc187_25 : block (columnOK true (flip 187) yv90 ws angular187) 25 1 = true := by decide +kernel
theorem yc187_26 : block (columnOK true (flip 187) yv90 ws angular187) 26 1 = true := by decide +kernel
theorem yc187_27 : block (columnOK true (flip 187) yv90 ws angular187) 27 1 = true := by decide +kernel
theorem yc187_28 : block (columnOK true (flip 187) yv90 ws angular187) 28 1 = true := by decide +kernel
theorem yc187_29 : block (columnOK true (flip 187) yv90 ws angular187) 29 1 = true := by decide +kernel
theorem yc187_30 : block (columnOK true (flip 187) yv90 ws angular187) 30 1 = true := by decide +kernel
theorem yc187_31 : block (columnOK true (flip 187) yv90 ws angular187) 31 1 = true := by decide +kernel
theorem yc187_32 : block (columnOK true (flip 187) yv90 ws angular187) 32 1 = true := by decide +kernel
theorem yc187_33 : block (columnOK true (flip 187) yv90 ws angular187) 33 1 = true := by decide +kernel
theorem yc187_34 : block (columnOK true (flip 187) yv90 ws angular187) 34 1 = true := by decide +kernel
theorem yc187_35 : block (columnOK true (flip 187) yv90 ws angular187) 35 1 = true := by decide +kernel
theorem yc187_36 : block (columnOK true (flip 187) yv90 ws angular187) 36 1 = true := by decide +kernel
theorem yc187_37 : block (columnOK true (flip 187) yv90 ws angular187) 37 1 = true := by decide +kernel
theorem yc187_38 : block (columnOK true (flip 187) yv90 ws angular187) 38 1 = true := by decide +kernel
theorem yc187_39 : block (columnOK true (flip 187) yv90 ws angular187) 39 1 = true := by decide +kernel
theorem yc187_40 : block (columnOK true (flip 187) yv90 ws angular187) 40 1 = true := by decide +kernel
theorem yc187_41 : block (columnOK true (flip 187) yv90 ws angular187) 41 1 = true := by decide +kernel
theorem yc187_42 : block (columnOK true (flip 187) yv90 ws angular187) 42 1 = true := by decide +kernel
theorem yc187_43 : block (columnOK true (flip 187) yv90 ws angular187) 43 1 = true := by decide +kernel
theorem yc187_44 : block (columnOK true (flip 187) yv90 ws angular187) 44 1 = true := by decide +kernel
theorem yc187_45 : block (columnOK true (flip 187) yv90 ws angular187) 45 1 = true := by decide +kernel
theorem yc187_46 : block (columnOK true (flip 187) yv90 ws angular187) 46 1 = true := by decide +kernel
theorem yc187_47 : block (columnOK true (flip 187) yv90 ws angular187) 47 1 = true := by decide +kernel
theorem yc187_48 : block (columnOK true (flip 187) yv90 ws angular187) 48 1 = true := by decide +kernel
theorem yc187_49 : block (columnOK true (flip 187) yv90 ws angular187) 49 1 = true := by decide +kernel
theorem yc187_50 : block (columnOK true (flip 187) yv90 ws angular187) 50 1 = true := by decide +kernel
theorem yc187_51 : block (columnOK true (flip 187) yv90 ws angular187) 51 1 = true := by decide +kernel
theorem yc187_52 : block (columnOK true (flip 187) yv90 ws angular187) 52 1 = true := by decide +kernel
theorem yc187_53 : block (columnOK true (flip 187) yv90 ws angular187) 53 1 = true := by decide +kernel
theorem yc187_54 : block (columnOK true (flip 187) yv90 ws angular187) 54 1 = true := by decide +kernel
theorem yc187_55 : block (columnOK true (flip 187) yv90 ws angular187) 55 1 = true := by decide +kernel
theorem yc187_56 : block (columnOK true (flip 187) yv90 ws angular187) 56 1 = true := by decide +kernel
theorem yc187_57 : block (columnOK true (flip 187) yv90 ws angular187) 57 1 = true := by decide +kernel
theorem yc187_58 : block (columnOK true (flip 187) yv90 ws angular187) 58 1 = true := by decide +kernel
theorem yc187_59 : block (columnOK true (flip 187) yv90 ws angular187) 59 1 = true := by decide +kernel
theorem yc187_60 : block (columnOK true (flip 187) yv90 ws angular187) 60 1 = true := by decide +kernel
theorem yc187 : every (columnOK true (flip 187) yv90 ws angular187) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc187_0 yc187_1 rfl rfl) yc187_2 rfl rfl) yc187_3 rfl rfl) yc187_4 rfl rfl) yc187_5 rfl rfl) yc187_6 rfl rfl) yc187_7 rfl rfl) yc187_8 rfl rfl) yc187_9 rfl rfl) yc187_10 rfl rfl) yc187_11 rfl rfl) yc187_12 rfl rfl) yc187_13 rfl rfl) yc187_14 rfl rfl) yc187_15 rfl rfl) yc187_16 rfl rfl) yc187_17 rfl rfl) yc187_18 rfl rfl) yc187_19 rfl rfl) yc187_20 rfl rfl) yc187_21 rfl rfl) yc187_22 rfl rfl) yc187_23 rfl rfl) yc187_24 rfl rfl) yc187_25 rfl rfl) yc187_26 rfl rfl) yc187_27 rfl rfl) yc187_28 rfl rfl) yc187_29 rfl rfl) yc187_30 rfl rfl) yc187_31 rfl rfl) yc187_32 rfl rfl) yc187_33 rfl rfl) yc187_34 rfl rfl) yc187_35 rfl rfl) yc187_36 rfl rfl) yc187_37 rfl rfl) yc187_38 rfl rfl) yc187_39 rfl rfl) yc187_40 rfl rfl) yc187_41 rfl rfl) yc187_42 rfl rfl) yc187_43 rfl rfl) yc187_44 rfl rfl) yc187_45 rfl rfl) yc187_46 rfl rfl) yc187_47 rfl rfl) yc187_48 rfl rfl) yc187_49 rfl rfl) yc187_50 rfl rfl) yc187_51 rfl rfl) yc187_52 rfl rfl) yc187_53 rfl rfl) yc187_54 rfl rfl) yc187_55 rfl rfl) yc187_56 rfl rfl) yc187_57 rfl rfl) yc187_58 rfl rfl) yc187_59 rfl rfl) yc187_60 rfl rfl)
theorem yl187 : link 1026 true (flip 187) (read b90) yv90 ws angular187 = true :=
  linkFull yt90 yc187 (by decide +kernel)
theorem mid187 : intermediateOK angular187 = true := by decide +kernel
