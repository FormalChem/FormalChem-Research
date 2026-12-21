import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a58 : Data := yReal 58
def b58 : Data := yImag 58
theorem yr58_0 : block (angChecks 58 a58 b58) 0 34 = true := angBlock_to_block 58 a58 b58 0 34 (by decide +kernel)
theorem yr58_1 : block (angChecks 58 a58 b58) 34 34 = true := angBlock_to_block 58 a58 b58 34 34 (by decide +kernel)
theorem yr58_2 : block (angChecks 58 a58 b58) 68 34 = true := angBlock_to_block 58 a58 b58 68 34 (by decide +kernel)
theorem yr58_3 : block (angChecks 58 a58 b58) 102 34 = true := angBlock_to_block 58 a58 b58 102 34 (by decide +kernel)
theorem yr58_4 : block (angChecks 58 a58 b58) 136 34 = true := angBlock_to_block 58 a58 b58 136 34 (by decide +kernel)
theorem yr58_5 : block (angChecks 58 a58 b58) 170 34 = true := angBlock_to_block 58 a58 b58 170 34 (by decide +kernel)
theorem yr58_6 : block (angChecks 58 a58 b58) 204 34 = true := angBlock_to_block 58 a58 b58 204 34 (by decide +kernel)
theorem yr58_7 : block (angChecks 58 a58 b58) 238 34 = true := angBlock_to_block 58 a58 b58 238 34 (by decide +kernel)
theorem yr58_8 : block (angChecks 58 a58 b58) 272 34 = true := angBlock_to_block 58 a58 b58 272 34 (by decide +kernel)
theorem yr58_9 : block (angChecks 58 a58 b58) 306 34 = true := angBlock_to_block 58 a58 b58 306 34 (by decide +kernel)
theorem yr58_10 : block (angChecks 58 a58 b58) 340 34 = true := angBlock_to_block 58 a58 b58 340 34 (by decide +kernel)
theorem yr58_11 : block (angChecks 58 a58 b58) 374 34 = true := angBlock_to_block 58 a58 b58 374 34 (by decide +kernel)
theorem yr58_12 : block (angChecks 58 a58 b58) 408 34 = true := angBlock_to_block 58 a58 b58 408 34 (by decide +kernel)
theorem yr58_13 : block (angChecks 58 a58 b58) 442 34 = true := angBlock_to_block 58 a58 b58 442 34 (by decide +kernel)
theorem yr58_14 : block (angChecks 58 a58 b58) 476 34 = true := angBlock_to_block 58 a58 b58 476 34 (by decide +kernel)
theorem yr58_15 : block (angChecks 58 a58 b58) 510 34 = true := angBlock_to_block 58 a58 b58 510 34 (by decide +kernel)
theorem yr58_16 : block (angChecks 58 a58 b58) 544 34 = true := angBlock_to_block 58 a58 b58 544 34 (by decide +kernel)
theorem yr58_17 : block (angChecks 58 a58 b58) 578 34 = true := angBlock_to_block 58 a58 b58 578 34 (by decide +kernel)
theorem yr58_18 : block (angChecks 58 a58 b58) 612 34 = true := angBlock_to_block 58 a58 b58 612 34 (by decide +kernel)
theorem yr58_19 : block (angChecks 58 a58 b58) 646 34 = true := angBlock_to_block 58 a58 b58 646 34 (by decide +kernel)
theorem yr58_20 : block (angChecks 58 a58 b58) 680 34 = true := angBlock_to_block 58 a58 b58 680 34 (by decide +kernel)
theorem yr58_21 : block (angChecks 58 a58 b58) 714 34 = true := angBlock_to_block 58 a58 b58 714 34 (by decide +kernel)
theorem yr58_22 : block (angChecks 58 a58 b58) 748 34 = true := angBlock_to_block 58 a58 b58 748 34 (by decide +kernel)
theorem yr58_23 : block (angChecks 58 a58 b58) 782 34 = true := angBlock_to_block 58 a58 b58 782 34 (by decide +kernel)
theorem yr58_24 : block (angChecks 58 a58 b58) 816 34 = true := angBlock_to_block 58 a58 b58 816 34 (by decide +kernel)
theorem yr58_25 : block (angChecks 58 a58 b58) 850 34 = true := angBlock_to_block 58 a58 b58 850 34 (by decide +kernel)
theorem yr58_26 : block (angChecks 58 a58 b58) 884 34 = true := angBlock_to_block 58 a58 b58 884 34 (by decide +kernel)
theorem yr58_27 : block (angChecks 58 a58 b58) 918 34 = true := angBlock_to_block 58 a58 b58 918 34 (by decide +kernel)
theorem yr58_28 : block (angChecks 58 a58 b58) 952 34 = true := angBlock_to_block 58 a58 b58 952 34 (by decide +kernel)
theorem yr58_29 : block (angChecks 58 a58 b58) 986 34 = true := angBlock_to_block 58 a58 b58 986 34 (by decide +kernel)
theorem yr58_30 : block (angChecks 58 a58 b58) 1020 6 = true := angBlock_to_block 58 a58 b58 1020 6 (by decide +kernel)
theorem yr58 : angularOK (ycell 58) (read a58) (read b58) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr58_0 yr58_1 rfl rfl) yr58_2 rfl rfl) yr58_3 rfl rfl) yr58_4 rfl rfl) yr58_5 rfl rfl) yr58_6 rfl rfl) yr58_7 rfl rfl) yr58_8 rfl rfl) yr58_9 rfl rfl) yr58_10 rfl rfl) yr58_11 rfl rfl) yr58_12 rfl rfl) yr58_13 rfl rfl) yr58_14 rfl rfl) yr58_15 rfl rfl) yr58_16 rfl rfl) yr58_17 rfl rfl) yr58_18 rfl rfl) yr58_19 rfl rfl) yr58_20 rfl rfl) yr58_21 rfl rfl) yr58_22 rfl rfl) yr58_23 rfl rfl) yr58_24 rfl rfl) yr58_25 rfl rfl) yr58_26 rfl rfl) yr58_27 rfl rfl) yr58_28 rfl rfl) yr58_29 rfl rfl) yr58_30 rfl rfl) (by decide +kernel)

def yv58 : PackedRows := yPacked 58
theorem yt58_0 : block (taylorOK (read b58) yv58) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 0 65 (by decide +kernel)
theorem yt58_1 : block (taylorOK (read b58) yv58) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 65 65 (by decide +kernel)
theorem yt58_2 : block (taylorOK (read b58) yv58) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 130 65 (by decide +kernel)
theorem yt58_3 : block (taylorOK (read b58) yv58) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 195 65 (by decide +kernel)
theorem yt58_4 : block (taylorOK (read b58) yv58) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 260 65 (by decide +kernel)
theorem yt58_5 : block (taylorOK (read b58) yv58) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 325 65 (by decide +kernel)
theorem yt58_6 : block (taylorOK (read b58) yv58) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 390 65 (by decide +kernel)
theorem yt58_7 : block (taylorOK (read b58) yv58) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 455 65 (by decide +kernel)
theorem yt58_8 : block (taylorOK (read b58) yv58) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 520 65 (by decide +kernel)
theorem yt58_9 : block (taylorOK (read b58) yv58) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 585 65 (by decide +kernel)
theorem yt58_10 : block (taylorOK (read b58) yv58) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 650 65 (by decide +kernel)
theorem yt58_11 : block (taylorOK (read b58) yv58) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 715 65 (by decide +kernel)
theorem yt58_12 : block (taylorOK (read b58) yv58) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 780 65 (by decide +kernel)
theorem yt58_13 : block (taylorOK (read b58) yv58) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 845 65 (by decide +kernel)
theorem yt58_14 : block (taylorOK (read b58) yv58) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 910 65 (by decide +kernel)
theorem yt58_15 : block (taylorOK (read b58) yv58) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b58 yv58 975 51 (by decide +kernel)
theorem yt58 : every (taylorOK (read b58) yv58) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt58_0 yt58_1 rfl rfl) yt58_2 rfl rfl) yt58_3 rfl rfl) yt58_4 rfl rfl) yt58_5 rfl rfl) yt58_6 rfl rfl) yt58_7 rfl rfl) yt58_8 rfl rfl) yt58_9 rfl rfl) yt58_10 rfl rfl) yt58_11 rfl rfl) yt58_12 rfl rfl) yt58_13 rfl rfl) yt58_14 rfl rfl) yt58_15 rfl rfl)
theorem yc58_0 : block (columnOK true (flip 58) yv58 ws angular58) 0 1 = true := by decide +kernel
theorem yc58_1 : block (columnOK true (flip 58) yv58 ws angular58) 1 1 = true := by decide +kernel
theorem yc58_2 : block (columnOK true (flip 58) yv58 ws angular58) 2 1 = true := by decide +kernel
theorem yc58_3 : block (columnOK true (flip 58) yv58 ws angular58) 3 1 = true := by decide +kernel
theorem yc58_4 : block (columnOK true (flip 58) yv58 ws angular58) 4 1 = true := by decide +kernel
theorem yc58_5 : block (columnOK true (flip 58) yv58 ws angular58) 5 1 = true := by decide +kernel
theorem yc58_6 : block (columnOK true (flip 58) yv58 ws angular58) 6 1 = true := by decide +kernel
theorem yc58_7 : block (columnOK true (flip 58) yv58 ws angular58) 7 1 = true := by decide +kernel
theorem yc58_8 : block (columnOK true (flip 58) yv58 ws angular58) 8 1 = true := by decide +kernel
theorem yc58_9 : block (columnOK true (flip 58) yv58 ws angular58) 9 1 = true := by decide +kernel
theorem yc58_10 : block (columnOK true (flip 58) yv58 ws angular58) 10 1 = true := by decide +kernel
theorem yc58_11 : block (columnOK true (flip 58) yv58 ws angular58) 11 1 = true := by decide +kernel
theorem yc58_12 : block (columnOK true (flip 58) yv58 ws angular58) 12 1 = true := by decide +kernel
theorem yc58_13 : block (columnOK true (flip 58) yv58 ws angular58) 13 1 = true := by decide +kernel
theorem yc58_14 : block (columnOK true (flip 58) yv58 ws angular58) 14 1 = true := by decide +kernel
theorem yc58_15 : block (columnOK true (flip 58) yv58 ws angular58) 15 1 = true := by decide +kernel
theorem yc58_16 : block (columnOK true (flip 58) yv58 ws angular58) 16 1 = true := by decide +kernel
theorem yc58_17 : block (columnOK true (flip 58) yv58 ws angular58) 17 1 = true := by decide +kernel
theorem yc58_18 : block (columnOK true (flip 58) yv58 ws angular58) 18 1 = true := by decide +kernel
theorem yc58_19 : block (columnOK true (flip 58) yv58 ws angular58) 19 1 = true := by decide +kernel
theorem yc58_20 : block (columnOK true (flip 58) yv58 ws angular58) 20 1 = true := by decide +kernel
theorem yc58_21 : block (columnOK true (flip 58) yv58 ws angular58) 21 1 = true := by decide +kernel
theorem yc58_22 : block (columnOK true (flip 58) yv58 ws angular58) 22 1 = true := by decide +kernel
theorem yc58_23 : block (columnOK true (flip 58) yv58 ws angular58) 23 1 = true := by decide +kernel
theorem yc58_24 : block (columnOK true (flip 58) yv58 ws angular58) 24 1 = true := by decide +kernel
theorem yc58_25 : block (columnOK true (flip 58) yv58 ws angular58) 25 1 = true := by decide +kernel
theorem yc58_26 : block (columnOK true (flip 58) yv58 ws angular58) 26 1 = true := by decide +kernel
theorem yc58_27 : block (columnOK true (flip 58) yv58 ws angular58) 27 1 = true := by decide +kernel
theorem yc58_28 : block (columnOK true (flip 58) yv58 ws angular58) 28 1 = true := by decide +kernel
theorem yc58_29 : block (columnOK true (flip 58) yv58 ws angular58) 29 1 = true := by decide +kernel
theorem yc58_30 : block (columnOK true (flip 58) yv58 ws angular58) 30 1 = true := by decide +kernel
theorem yc58_31 : block (columnOK true (flip 58) yv58 ws angular58) 31 1 = true := by decide +kernel
theorem yc58_32 : block (columnOK true (flip 58) yv58 ws angular58) 32 1 = true := by decide +kernel
theorem yc58_33 : block (columnOK true (flip 58) yv58 ws angular58) 33 1 = true := by decide +kernel
theorem yc58_34 : block (columnOK true (flip 58) yv58 ws angular58) 34 1 = true := by decide +kernel
theorem yc58_35 : block (columnOK true (flip 58) yv58 ws angular58) 35 1 = true := by decide +kernel
theorem yc58_36 : block (columnOK true (flip 58) yv58 ws angular58) 36 1 = true := by decide +kernel
theorem yc58_37 : block (columnOK true (flip 58) yv58 ws angular58) 37 1 = true := by decide +kernel
theorem yc58_38 : block (columnOK true (flip 58) yv58 ws angular58) 38 1 = true := by decide +kernel
theorem yc58_39 : block (columnOK true (flip 58) yv58 ws angular58) 39 1 = true := by decide +kernel
theorem yc58_40 : block (columnOK true (flip 58) yv58 ws angular58) 40 1 = true := by decide +kernel
theorem yc58_41 : block (columnOK true (flip 58) yv58 ws angular58) 41 1 = true := by decide +kernel
theorem yc58_42 : block (columnOK true (flip 58) yv58 ws angular58) 42 1 = true := by decide +kernel
theorem yc58_43 : block (columnOK true (flip 58) yv58 ws angular58) 43 1 = true := by decide +kernel
theorem yc58_44 : block (columnOK true (flip 58) yv58 ws angular58) 44 1 = true := by decide +kernel
theorem yc58_45 : block (columnOK true (flip 58) yv58 ws angular58) 45 1 = true := by decide +kernel
theorem yc58_46 : block (columnOK true (flip 58) yv58 ws angular58) 46 1 = true := by decide +kernel
theorem yc58_47 : block (columnOK true (flip 58) yv58 ws angular58) 47 1 = true := by decide +kernel
theorem yc58_48 : block (columnOK true (flip 58) yv58 ws angular58) 48 1 = true := by decide +kernel
theorem yc58_49 : block (columnOK true (flip 58) yv58 ws angular58) 49 1 = true := by decide +kernel
theorem yc58_50 : block (columnOK true (flip 58) yv58 ws angular58) 50 1 = true := by decide +kernel
theorem yc58_51 : block (columnOK true (flip 58) yv58 ws angular58) 51 1 = true := by decide +kernel
theorem yc58_52 : block (columnOK true (flip 58) yv58 ws angular58) 52 1 = true := by decide +kernel
theorem yc58_53 : block (columnOK true (flip 58) yv58 ws angular58) 53 1 = true := by decide +kernel
theorem yc58_54 : block (columnOK true (flip 58) yv58 ws angular58) 54 1 = true := by decide +kernel
theorem yc58_55 : block (columnOK true (flip 58) yv58 ws angular58) 55 1 = true := by decide +kernel
theorem yc58_56 : block (columnOK true (flip 58) yv58 ws angular58) 56 1 = true := by decide +kernel
theorem yc58_57 : block (columnOK true (flip 58) yv58 ws angular58) 57 1 = true := by decide +kernel
theorem yc58_58 : block (columnOK true (flip 58) yv58 ws angular58) 58 1 = true := by decide +kernel
theorem yc58_59 : block (columnOK true (flip 58) yv58 ws angular58) 59 1 = true := by decide +kernel
theorem yc58_60 : block (columnOK true (flip 58) yv58 ws angular58) 60 1 = true := by decide +kernel
theorem yc58 : every (columnOK true (flip 58) yv58 ws angular58) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc58_0 yc58_1 rfl rfl) yc58_2 rfl rfl) yc58_3 rfl rfl) yc58_4 rfl rfl) yc58_5 rfl rfl) yc58_6 rfl rfl) yc58_7 rfl rfl) yc58_8 rfl rfl) yc58_9 rfl rfl) yc58_10 rfl rfl) yc58_11 rfl rfl) yc58_12 rfl rfl) yc58_13 rfl rfl) yc58_14 rfl rfl) yc58_15 rfl rfl) yc58_16 rfl rfl) yc58_17 rfl rfl) yc58_18 rfl rfl) yc58_19 rfl rfl) yc58_20 rfl rfl) yc58_21 rfl rfl) yc58_22 rfl rfl) yc58_23 rfl rfl) yc58_24 rfl rfl) yc58_25 rfl rfl) yc58_26 rfl rfl) yc58_27 rfl rfl) yc58_28 rfl rfl) yc58_29 rfl rfl) yc58_30 rfl rfl) yc58_31 rfl rfl) yc58_32 rfl rfl) yc58_33 rfl rfl) yc58_34 rfl rfl) yc58_35 rfl rfl) yc58_36 rfl rfl) yc58_37 rfl rfl) yc58_38 rfl rfl) yc58_39 rfl rfl) yc58_40 rfl rfl) yc58_41 rfl rfl) yc58_42 rfl rfl) yc58_43 rfl rfl) yc58_44 rfl rfl) yc58_45 rfl rfl) yc58_46 rfl rfl) yc58_47 rfl rfl) yc58_48 rfl rfl) yc58_49 rfl rfl) yc58_50 rfl rfl) yc58_51 rfl rfl) yc58_52 rfl rfl) yc58_53 rfl rfl) yc58_54 rfl rfl) yc58_55 rfl rfl) yc58_56 rfl rfl) yc58_57 rfl rfl) yc58_58 rfl rfl) yc58_59 rfl rfl) yc58_60 rfl rfl)
theorem yl58 : link 1026 true (flip 58) (read b58) yv58 ws angular58 = true :=
  linkFull yt58 yc58 (by decide +kernel)
theorem mid58 : intermediateOK angular58 = true := by decide +kernel
theorem yc155_0 : block (columnOK true (flip 155) yv58 ws angular155) 0 1 = true := by decide +kernel
theorem yc155_1 : block (columnOK true (flip 155) yv58 ws angular155) 1 1 = true := by decide +kernel
theorem yc155_2 : block (columnOK true (flip 155) yv58 ws angular155) 2 1 = true := by decide +kernel
theorem yc155_3 : block (columnOK true (flip 155) yv58 ws angular155) 3 1 = true := by decide +kernel
theorem yc155_4 : block (columnOK true (flip 155) yv58 ws angular155) 4 1 = true := by decide +kernel
theorem yc155_5 : block (columnOK true (flip 155) yv58 ws angular155) 5 1 = true := by decide +kernel
theorem yc155_6 : block (columnOK true (flip 155) yv58 ws angular155) 6 1 = true := by decide +kernel
theorem yc155_7 : block (columnOK true (flip 155) yv58 ws angular155) 7 1 = true := by decide +kernel
theorem yc155_8 : block (columnOK true (flip 155) yv58 ws angular155) 8 1 = true := by decide +kernel
theorem yc155_9 : block (columnOK true (flip 155) yv58 ws angular155) 9 1 = true := by decide +kernel
theorem yc155_10 : block (columnOK true (flip 155) yv58 ws angular155) 10 1 = true := by decide +kernel
theorem yc155_11 : block (columnOK true (flip 155) yv58 ws angular155) 11 1 = true := by decide +kernel
theorem yc155_12 : block (columnOK true (flip 155) yv58 ws angular155) 12 1 = true := by decide +kernel
theorem yc155_13 : block (columnOK true (flip 155) yv58 ws angular155) 13 1 = true := by decide +kernel
theorem yc155_14 : block (columnOK true (flip 155) yv58 ws angular155) 14 1 = true := by decide +kernel
theorem yc155_15 : block (columnOK true (flip 155) yv58 ws angular155) 15 1 = true := by decide +kernel
theorem yc155_16 : block (columnOK true (flip 155) yv58 ws angular155) 16 1 = true := by decide +kernel
theorem yc155_17 : block (columnOK true (flip 155) yv58 ws angular155) 17 1 = true := by decide +kernel
theorem yc155_18 : block (columnOK true (flip 155) yv58 ws angular155) 18 1 = true := by decide +kernel
theorem yc155_19 : block (columnOK true (flip 155) yv58 ws angular155) 19 1 = true := by decide +kernel
theorem yc155_20 : block (columnOK true (flip 155) yv58 ws angular155) 20 1 = true := by decide +kernel
theorem yc155_21 : block (columnOK true (flip 155) yv58 ws angular155) 21 1 = true := by decide +kernel
theorem yc155_22 : block (columnOK true (flip 155) yv58 ws angular155) 22 1 = true := by decide +kernel
theorem yc155_23 : block (columnOK true (flip 155) yv58 ws angular155) 23 1 = true := by decide +kernel
theorem yc155_24 : block (columnOK true (flip 155) yv58 ws angular155) 24 1 = true := by decide +kernel
theorem yc155_25 : block (columnOK true (flip 155) yv58 ws angular155) 25 1 = true := by decide +kernel
theorem yc155_26 : block (columnOK true (flip 155) yv58 ws angular155) 26 1 = true := by decide +kernel
theorem yc155_27 : block (columnOK true (flip 155) yv58 ws angular155) 27 1 = true := by decide +kernel
theorem yc155_28 : block (columnOK true (flip 155) yv58 ws angular155) 28 1 = true := by decide +kernel
theorem yc155_29 : block (columnOK true (flip 155) yv58 ws angular155) 29 1 = true := by decide +kernel
theorem yc155_30 : block (columnOK true (flip 155) yv58 ws angular155) 30 1 = true := by decide +kernel
theorem yc155_31 : block (columnOK true (flip 155) yv58 ws angular155) 31 1 = true := by decide +kernel
theorem yc155_32 : block (columnOK true (flip 155) yv58 ws angular155) 32 1 = true := by decide +kernel
theorem yc155_33 : block (columnOK true (flip 155) yv58 ws angular155) 33 1 = true := by decide +kernel
theorem yc155_34 : block (columnOK true (flip 155) yv58 ws angular155) 34 1 = true := by decide +kernel
theorem yc155_35 : block (columnOK true (flip 155) yv58 ws angular155) 35 1 = true := by decide +kernel
theorem yc155_36 : block (columnOK true (flip 155) yv58 ws angular155) 36 1 = true := by decide +kernel
theorem yc155_37 : block (columnOK true (flip 155) yv58 ws angular155) 37 1 = true := by decide +kernel
theorem yc155_38 : block (columnOK true (flip 155) yv58 ws angular155) 38 1 = true := by decide +kernel
theorem yc155_39 : block (columnOK true (flip 155) yv58 ws angular155) 39 1 = true := by decide +kernel
theorem yc155_40 : block (columnOK true (flip 155) yv58 ws angular155) 40 1 = true := by decide +kernel
theorem yc155_41 : block (columnOK true (flip 155) yv58 ws angular155) 41 1 = true := by decide +kernel
theorem yc155_42 : block (columnOK true (flip 155) yv58 ws angular155) 42 1 = true := by decide +kernel
theorem yc155_43 : block (columnOK true (flip 155) yv58 ws angular155) 43 1 = true := by decide +kernel
theorem yc155_44 : block (columnOK true (flip 155) yv58 ws angular155) 44 1 = true := by decide +kernel
theorem yc155_45 : block (columnOK true (flip 155) yv58 ws angular155) 45 1 = true := by decide +kernel
theorem yc155_46 : block (columnOK true (flip 155) yv58 ws angular155) 46 1 = true := by decide +kernel
theorem yc155_47 : block (columnOK true (flip 155) yv58 ws angular155) 47 1 = true := by decide +kernel
theorem yc155_48 : block (columnOK true (flip 155) yv58 ws angular155) 48 1 = true := by decide +kernel
theorem yc155_49 : block (columnOK true (flip 155) yv58 ws angular155) 49 1 = true := by decide +kernel
theorem yc155_50 : block (columnOK true (flip 155) yv58 ws angular155) 50 1 = true := by decide +kernel
theorem yc155_51 : block (columnOK true (flip 155) yv58 ws angular155) 51 1 = true := by decide +kernel
theorem yc155_52 : block (columnOK true (flip 155) yv58 ws angular155) 52 1 = true := by decide +kernel
theorem yc155_53 : block (columnOK true (flip 155) yv58 ws angular155) 53 1 = true := by decide +kernel
theorem yc155_54 : block (columnOK true (flip 155) yv58 ws angular155) 54 1 = true := by decide +kernel
theorem yc155_55 : block (columnOK true (flip 155) yv58 ws angular155) 55 1 = true := by decide +kernel
theorem yc155_56 : block (columnOK true (flip 155) yv58 ws angular155) 56 1 = true := by decide +kernel
theorem yc155_57 : block (columnOK true (flip 155) yv58 ws angular155) 57 1 = true := by decide +kernel
theorem yc155_58 : block (columnOK true (flip 155) yv58 ws angular155) 58 1 = true := by decide +kernel
theorem yc155_59 : block (columnOK true (flip 155) yv58 ws angular155) 59 1 = true := by decide +kernel
theorem yc155_60 : block (columnOK true (flip 155) yv58 ws angular155) 60 1 = true := by decide +kernel
theorem yc155 : every (columnOK true (flip 155) yv58 ws angular155) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc155_0 yc155_1 rfl rfl) yc155_2 rfl rfl) yc155_3 rfl rfl) yc155_4 rfl rfl) yc155_5 rfl rfl) yc155_6 rfl rfl) yc155_7 rfl rfl) yc155_8 rfl rfl) yc155_9 rfl rfl) yc155_10 rfl rfl) yc155_11 rfl rfl) yc155_12 rfl rfl) yc155_13 rfl rfl) yc155_14 rfl rfl) yc155_15 rfl rfl) yc155_16 rfl rfl) yc155_17 rfl rfl) yc155_18 rfl rfl) yc155_19 rfl rfl) yc155_20 rfl rfl) yc155_21 rfl rfl) yc155_22 rfl rfl) yc155_23 rfl rfl) yc155_24 rfl rfl) yc155_25 rfl rfl) yc155_26 rfl rfl) yc155_27 rfl rfl) yc155_28 rfl rfl) yc155_29 rfl rfl) yc155_30 rfl rfl) yc155_31 rfl rfl) yc155_32 rfl rfl) yc155_33 rfl rfl) yc155_34 rfl rfl) yc155_35 rfl rfl) yc155_36 rfl rfl) yc155_37 rfl rfl) yc155_38 rfl rfl) yc155_39 rfl rfl) yc155_40 rfl rfl) yc155_41 rfl rfl) yc155_42 rfl rfl) yc155_43 rfl rfl) yc155_44 rfl rfl) yc155_45 rfl rfl) yc155_46 rfl rfl) yc155_47 rfl rfl) yc155_48 rfl rfl) yc155_49 rfl rfl) yc155_50 rfl rfl) yc155_51 rfl rfl) yc155_52 rfl rfl) yc155_53 rfl rfl) yc155_54 rfl rfl) yc155_55 rfl rfl) yc155_56 rfl rfl) yc155_57 rfl rfl) yc155_58 rfl rfl) yc155_59 rfl rfl) yc155_60 rfl rfl)
theorem yl155 : link 1026 true (flip 155) (read b58) yv58 ws angular155 = true :=
  linkFull yt58 yc155 (by decide +kernel)
theorem mid155 : intermediateOK angular155 = true := by decide +kernel
