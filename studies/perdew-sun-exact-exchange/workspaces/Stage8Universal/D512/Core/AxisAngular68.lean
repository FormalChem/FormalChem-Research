import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a68 : Data := yReal 68
def b68 : Data := yImag 68
theorem yr68_0 : block (angChecks 68 a68 b68) 0 34 = true := angBlock_to_block 68 a68 b68 0 34 (by decide +kernel)
theorem yr68_1 : block (angChecks 68 a68 b68) 34 34 = true := angBlock_to_block 68 a68 b68 34 34 (by decide +kernel)
theorem yr68_2 : block (angChecks 68 a68 b68) 68 34 = true := angBlock_to_block 68 a68 b68 68 34 (by decide +kernel)
theorem yr68_3 : block (angChecks 68 a68 b68) 102 34 = true := angBlock_to_block 68 a68 b68 102 34 (by decide +kernel)
theorem yr68_4 : block (angChecks 68 a68 b68) 136 34 = true := angBlock_to_block 68 a68 b68 136 34 (by decide +kernel)
theorem yr68_5 : block (angChecks 68 a68 b68) 170 34 = true := angBlock_to_block 68 a68 b68 170 34 (by decide +kernel)
theorem yr68_6 : block (angChecks 68 a68 b68) 204 34 = true := angBlock_to_block 68 a68 b68 204 34 (by decide +kernel)
theorem yr68_7 : block (angChecks 68 a68 b68) 238 34 = true := angBlock_to_block 68 a68 b68 238 34 (by decide +kernel)
theorem yr68_8 : block (angChecks 68 a68 b68) 272 34 = true := angBlock_to_block 68 a68 b68 272 34 (by decide +kernel)
theorem yr68_9 : block (angChecks 68 a68 b68) 306 34 = true := angBlock_to_block 68 a68 b68 306 34 (by decide +kernel)
theorem yr68_10 : block (angChecks 68 a68 b68) 340 34 = true := angBlock_to_block 68 a68 b68 340 34 (by decide +kernel)
theorem yr68_11 : block (angChecks 68 a68 b68) 374 34 = true := angBlock_to_block 68 a68 b68 374 34 (by decide +kernel)
theorem yr68_12 : block (angChecks 68 a68 b68) 408 34 = true := angBlock_to_block 68 a68 b68 408 34 (by decide +kernel)
theorem yr68_13 : block (angChecks 68 a68 b68) 442 34 = true := angBlock_to_block 68 a68 b68 442 34 (by decide +kernel)
theorem yr68_14 : block (angChecks 68 a68 b68) 476 34 = true := angBlock_to_block 68 a68 b68 476 34 (by decide +kernel)
theorem yr68_15 : block (angChecks 68 a68 b68) 510 34 = true := angBlock_to_block 68 a68 b68 510 34 (by decide +kernel)
theorem yr68_16 : block (angChecks 68 a68 b68) 544 34 = true := angBlock_to_block 68 a68 b68 544 34 (by decide +kernel)
theorem yr68_17 : block (angChecks 68 a68 b68) 578 34 = true := angBlock_to_block 68 a68 b68 578 34 (by decide +kernel)
theorem yr68_18 : block (angChecks 68 a68 b68) 612 34 = true := angBlock_to_block 68 a68 b68 612 34 (by decide +kernel)
theorem yr68_19 : block (angChecks 68 a68 b68) 646 34 = true := angBlock_to_block 68 a68 b68 646 34 (by decide +kernel)
theorem yr68_20 : block (angChecks 68 a68 b68) 680 34 = true := angBlock_to_block 68 a68 b68 680 34 (by decide +kernel)
theorem yr68_21 : block (angChecks 68 a68 b68) 714 34 = true := angBlock_to_block 68 a68 b68 714 34 (by decide +kernel)
theorem yr68_22 : block (angChecks 68 a68 b68) 748 34 = true := angBlock_to_block 68 a68 b68 748 34 (by decide +kernel)
theorem yr68_23 : block (angChecks 68 a68 b68) 782 34 = true := angBlock_to_block 68 a68 b68 782 34 (by decide +kernel)
theorem yr68_24 : block (angChecks 68 a68 b68) 816 34 = true := angBlock_to_block 68 a68 b68 816 34 (by decide +kernel)
theorem yr68_25 : block (angChecks 68 a68 b68) 850 34 = true := angBlock_to_block 68 a68 b68 850 34 (by decide +kernel)
theorem yr68_26 : block (angChecks 68 a68 b68) 884 34 = true := angBlock_to_block 68 a68 b68 884 34 (by decide +kernel)
theorem yr68_27 : block (angChecks 68 a68 b68) 918 34 = true := angBlock_to_block 68 a68 b68 918 34 (by decide +kernel)
theorem yr68_28 : block (angChecks 68 a68 b68) 952 34 = true := angBlock_to_block 68 a68 b68 952 34 (by decide +kernel)
theorem yr68_29 : block (angChecks 68 a68 b68) 986 34 = true := angBlock_to_block 68 a68 b68 986 34 (by decide +kernel)
theorem yr68_30 : block (angChecks 68 a68 b68) 1020 6 = true := angBlock_to_block 68 a68 b68 1020 6 (by decide +kernel)
theorem yr68 : angularOK (ycell 68) (read a68) (read b68) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr68_0 yr68_1 rfl rfl) yr68_2 rfl rfl) yr68_3 rfl rfl) yr68_4 rfl rfl) yr68_5 rfl rfl) yr68_6 rfl rfl) yr68_7 rfl rfl) yr68_8 rfl rfl) yr68_9 rfl rfl) yr68_10 rfl rfl) yr68_11 rfl rfl) yr68_12 rfl rfl) yr68_13 rfl rfl) yr68_14 rfl rfl) yr68_15 rfl rfl) yr68_16 rfl rfl) yr68_17 rfl rfl) yr68_18 rfl rfl) yr68_19 rfl rfl) yr68_20 rfl rfl) yr68_21 rfl rfl) yr68_22 rfl rfl) yr68_23 rfl rfl) yr68_24 rfl rfl) yr68_25 rfl rfl) yr68_26 rfl rfl) yr68_27 rfl rfl) yr68_28 rfl rfl) yr68_29 rfl rfl) yr68_30 rfl rfl) (by decide +kernel)

def yv68 : PackedRows := yPacked 68
theorem yt68_0 : block (taylorOK (read b68) yv68) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 0 65 (by decide +kernel)
theorem yt68_1 : block (taylorOK (read b68) yv68) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 65 65 (by decide +kernel)
theorem yt68_2 : block (taylorOK (read b68) yv68) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 130 65 (by decide +kernel)
theorem yt68_3 : block (taylorOK (read b68) yv68) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 195 65 (by decide +kernel)
theorem yt68_4 : block (taylorOK (read b68) yv68) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 260 65 (by decide +kernel)
theorem yt68_5 : block (taylorOK (read b68) yv68) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 325 65 (by decide +kernel)
theorem yt68_6 : block (taylorOK (read b68) yv68) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 390 65 (by decide +kernel)
theorem yt68_7 : block (taylorOK (read b68) yv68) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 455 65 (by decide +kernel)
theorem yt68_8 : block (taylorOK (read b68) yv68) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 520 65 (by decide +kernel)
theorem yt68_9 : block (taylorOK (read b68) yv68) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 585 65 (by decide +kernel)
theorem yt68_10 : block (taylorOK (read b68) yv68) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 650 65 (by decide +kernel)
theorem yt68_11 : block (taylorOK (read b68) yv68) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 715 65 (by decide +kernel)
theorem yt68_12 : block (taylorOK (read b68) yv68) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 780 65 (by decide +kernel)
theorem yt68_13 : block (taylorOK (read b68) yv68) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 845 65 (by decide +kernel)
theorem yt68_14 : block (taylorOK (read b68) yv68) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 910 65 (by decide +kernel)
theorem yt68_15 : block (taylorOK (read b68) yv68) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b68 yv68 975 51 (by decide +kernel)
theorem yt68 : every (taylorOK (read b68) yv68) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt68_0 yt68_1 rfl rfl) yt68_2 rfl rfl) yt68_3 rfl rfl) yt68_4 rfl rfl) yt68_5 rfl rfl) yt68_6 rfl rfl) yt68_7 rfl rfl) yt68_8 rfl rfl) yt68_9 rfl rfl) yt68_10 rfl rfl) yt68_11 rfl rfl) yt68_12 rfl rfl) yt68_13 rfl rfl) yt68_14 rfl rfl) yt68_15 rfl rfl)
theorem yc68_0 : block (columnOK true (flip 68) yv68 ws angular68) 0 1 = true := by decide +kernel
theorem yc68_1 : block (columnOK true (flip 68) yv68 ws angular68) 1 1 = true := by decide +kernel
theorem yc68_2 : block (columnOK true (flip 68) yv68 ws angular68) 2 1 = true := by decide +kernel
theorem yc68_3 : block (columnOK true (flip 68) yv68 ws angular68) 3 1 = true := by decide +kernel
theorem yc68_4 : block (columnOK true (flip 68) yv68 ws angular68) 4 1 = true := by decide +kernel
theorem yc68_5 : block (columnOK true (flip 68) yv68 ws angular68) 5 1 = true := by decide +kernel
theorem yc68_6 : block (columnOK true (flip 68) yv68 ws angular68) 6 1 = true := by decide +kernel
theorem yc68_7 : block (columnOK true (flip 68) yv68 ws angular68) 7 1 = true := by decide +kernel
theorem yc68_8 : block (columnOK true (flip 68) yv68 ws angular68) 8 1 = true := by decide +kernel
theorem yc68_9 : block (columnOK true (flip 68) yv68 ws angular68) 9 1 = true := by decide +kernel
theorem yc68_10 : block (columnOK true (flip 68) yv68 ws angular68) 10 1 = true := by decide +kernel
theorem yc68_11 : block (columnOK true (flip 68) yv68 ws angular68) 11 1 = true := by decide +kernel
theorem yc68_12 : block (columnOK true (flip 68) yv68 ws angular68) 12 1 = true := by decide +kernel
theorem yc68_13 : block (columnOK true (flip 68) yv68 ws angular68) 13 1 = true := by decide +kernel
theorem yc68_14 : block (columnOK true (flip 68) yv68 ws angular68) 14 1 = true := by decide +kernel
theorem yc68_15 : block (columnOK true (flip 68) yv68 ws angular68) 15 1 = true := by decide +kernel
theorem yc68_16 : block (columnOK true (flip 68) yv68 ws angular68) 16 1 = true := by decide +kernel
theorem yc68_17 : block (columnOK true (flip 68) yv68 ws angular68) 17 1 = true := by decide +kernel
theorem yc68_18 : block (columnOK true (flip 68) yv68 ws angular68) 18 1 = true := by decide +kernel
theorem yc68_19 : block (columnOK true (flip 68) yv68 ws angular68) 19 1 = true := by decide +kernel
theorem yc68_20 : block (columnOK true (flip 68) yv68 ws angular68) 20 1 = true := by decide +kernel
theorem yc68_21 : block (columnOK true (flip 68) yv68 ws angular68) 21 1 = true := by decide +kernel
theorem yc68_22 : block (columnOK true (flip 68) yv68 ws angular68) 22 1 = true := by decide +kernel
theorem yc68_23 : block (columnOK true (flip 68) yv68 ws angular68) 23 1 = true := by decide +kernel
theorem yc68_24 : block (columnOK true (flip 68) yv68 ws angular68) 24 1 = true := by decide +kernel
theorem yc68_25 : block (columnOK true (flip 68) yv68 ws angular68) 25 1 = true := by decide +kernel
theorem yc68_26 : block (columnOK true (flip 68) yv68 ws angular68) 26 1 = true := by decide +kernel
theorem yc68_27 : block (columnOK true (flip 68) yv68 ws angular68) 27 1 = true := by decide +kernel
theorem yc68_28 : block (columnOK true (flip 68) yv68 ws angular68) 28 1 = true := by decide +kernel
theorem yc68_29 : block (columnOK true (flip 68) yv68 ws angular68) 29 1 = true := by decide +kernel
theorem yc68_30 : block (columnOK true (flip 68) yv68 ws angular68) 30 1 = true := by decide +kernel
theorem yc68_31 : block (columnOK true (flip 68) yv68 ws angular68) 31 1 = true := by decide +kernel
theorem yc68_32 : block (columnOK true (flip 68) yv68 ws angular68) 32 1 = true := by decide +kernel
theorem yc68_33 : block (columnOK true (flip 68) yv68 ws angular68) 33 1 = true := by decide +kernel
theorem yc68_34 : block (columnOK true (flip 68) yv68 ws angular68) 34 1 = true := by decide +kernel
theorem yc68_35 : block (columnOK true (flip 68) yv68 ws angular68) 35 1 = true := by decide +kernel
theorem yc68_36 : block (columnOK true (flip 68) yv68 ws angular68) 36 1 = true := by decide +kernel
theorem yc68_37 : block (columnOK true (flip 68) yv68 ws angular68) 37 1 = true := by decide +kernel
theorem yc68_38 : block (columnOK true (flip 68) yv68 ws angular68) 38 1 = true := by decide +kernel
theorem yc68_39 : block (columnOK true (flip 68) yv68 ws angular68) 39 1 = true := by decide +kernel
theorem yc68_40 : block (columnOK true (flip 68) yv68 ws angular68) 40 1 = true := by decide +kernel
theorem yc68_41 : block (columnOK true (flip 68) yv68 ws angular68) 41 1 = true := by decide +kernel
theorem yc68_42 : block (columnOK true (flip 68) yv68 ws angular68) 42 1 = true := by decide +kernel
theorem yc68_43 : block (columnOK true (flip 68) yv68 ws angular68) 43 1 = true := by decide +kernel
theorem yc68_44 : block (columnOK true (flip 68) yv68 ws angular68) 44 1 = true := by decide +kernel
theorem yc68_45 : block (columnOK true (flip 68) yv68 ws angular68) 45 1 = true := by decide +kernel
theorem yc68_46 : block (columnOK true (flip 68) yv68 ws angular68) 46 1 = true := by decide +kernel
theorem yc68_47 : block (columnOK true (flip 68) yv68 ws angular68) 47 1 = true := by decide +kernel
theorem yc68_48 : block (columnOK true (flip 68) yv68 ws angular68) 48 1 = true := by decide +kernel
theorem yc68_49 : block (columnOK true (flip 68) yv68 ws angular68) 49 1 = true := by decide +kernel
theorem yc68_50 : block (columnOK true (flip 68) yv68 ws angular68) 50 1 = true := by decide +kernel
theorem yc68_51 : block (columnOK true (flip 68) yv68 ws angular68) 51 1 = true := by decide +kernel
theorem yc68_52 : block (columnOK true (flip 68) yv68 ws angular68) 52 1 = true := by decide +kernel
theorem yc68_53 : block (columnOK true (flip 68) yv68 ws angular68) 53 1 = true := by decide +kernel
theorem yc68_54 : block (columnOK true (flip 68) yv68 ws angular68) 54 1 = true := by decide +kernel
theorem yc68_55 : block (columnOK true (flip 68) yv68 ws angular68) 55 1 = true := by decide +kernel
theorem yc68_56 : block (columnOK true (flip 68) yv68 ws angular68) 56 1 = true := by decide +kernel
theorem yc68_57 : block (columnOK true (flip 68) yv68 ws angular68) 57 1 = true := by decide +kernel
theorem yc68_58 : block (columnOK true (flip 68) yv68 ws angular68) 58 1 = true := by decide +kernel
theorem yc68_59 : block (columnOK true (flip 68) yv68 ws angular68) 59 1 = true := by decide +kernel
theorem yc68_60 : block (columnOK true (flip 68) yv68 ws angular68) 60 1 = true := by decide +kernel
theorem yc68 : every (columnOK true (flip 68) yv68 ws angular68) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc68_0 yc68_1 rfl rfl) yc68_2 rfl rfl) yc68_3 rfl rfl) yc68_4 rfl rfl) yc68_5 rfl rfl) yc68_6 rfl rfl) yc68_7 rfl rfl) yc68_8 rfl rfl) yc68_9 rfl rfl) yc68_10 rfl rfl) yc68_11 rfl rfl) yc68_12 rfl rfl) yc68_13 rfl rfl) yc68_14 rfl rfl) yc68_15 rfl rfl) yc68_16 rfl rfl) yc68_17 rfl rfl) yc68_18 rfl rfl) yc68_19 rfl rfl) yc68_20 rfl rfl) yc68_21 rfl rfl) yc68_22 rfl rfl) yc68_23 rfl rfl) yc68_24 rfl rfl) yc68_25 rfl rfl) yc68_26 rfl rfl) yc68_27 rfl rfl) yc68_28 rfl rfl) yc68_29 rfl rfl) yc68_30 rfl rfl) yc68_31 rfl rfl) yc68_32 rfl rfl) yc68_33 rfl rfl) yc68_34 rfl rfl) yc68_35 rfl rfl) yc68_36 rfl rfl) yc68_37 rfl rfl) yc68_38 rfl rfl) yc68_39 rfl rfl) yc68_40 rfl rfl) yc68_41 rfl rfl) yc68_42 rfl rfl) yc68_43 rfl rfl) yc68_44 rfl rfl) yc68_45 rfl rfl) yc68_46 rfl rfl) yc68_47 rfl rfl) yc68_48 rfl rfl) yc68_49 rfl rfl) yc68_50 rfl rfl) yc68_51 rfl rfl) yc68_52 rfl rfl) yc68_53 rfl rfl) yc68_54 rfl rfl) yc68_55 rfl rfl) yc68_56 rfl rfl) yc68_57 rfl rfl) yc68_58 rfl rfl) yc68_59 rfl rfl) yc68_60 rfl rfl)
theorem yl68 : link 1026 true (flip 68) (read b68) yv68 ws angular68 = true :=
  linkFull yt68 yc68 (by decide +kernel)
theorem mid68 : intermediateOK angular68 = true := by decide +kernel
theorem yc165_0 : block (columnOK true (flip 165) yv68 ws angular165) 0 1 = true := by decide +kernel
theorem yc165_1 : block (columnOK true (flip 165) yv68 ws angular165) 1 1 = true := by decide +kernel
theorem yc165_2 : block (columnOK true (flip 165) yv68 ws angular165) 2 1 = true := by decide +kernel
theorem yc165_3 : block (columnOK true (flip 165) yv68 ws angular165) 3 1 = true := by decide +kernel
theorem yc165_4 : block (columnOK true (flip 165) yv68 ws angular165) 4 1 = true := by decide +kernel
theorem yc165_5 : block (columnOK true (flip 165) yv68 ws angular165) 5 1 = true := by decide +kernel
theorem yc165_6 : block (columnOK true (flip 165) yv68 ws angular165) 6 1 = true := by decide +kernel
theorem yc165_7 : block (columnOK true (flip 165) yv68 ws angular165) 7 1 = true := by decide +kernel
theorem yc165_8 : block (columnOK true (flip 165) yv68 ws angular165) 8 1 = true := by decide +kernel
theorem yc165_9 : block (columnOK true (flip 165) yv68 ws angular165) 9 1 = true := by decide +kernel
theorem yc165_10 : block (columnOK true (flip 165) yv68 ws angular165) 10 1 = true := by decide +kernel
theorem yc165_11 : block (columnOK true (flip 165) yv68 ws angular165) 11 1 = true := by decide +kernel
theorem yc165_12 : block (columnOK true (flip 165) yv68 ws angular165) 12 1 = true := by decide +kernel
theorem yc165_13 : block (columnOK true (flip 165) yv68 ws angular165) 13 1 = true := by decide +kernel
theorem yc165_14 : block (columnOK true (flip 165) yv68 ws angular165) 14 1 = true := by decide +kernel
theorem yc165_15 : block (columnOK true (flip 165) yv68 ws angular165) 15 1 = true := by decide +kernel
theorem yc165_16 : block (columnOK true (flip 165) yv68 ws angular165) 16 1 = true := by decide +kernel
theorem yc165_17 : block (columnOK true (flip 165) yv68 ws angular165) 17 1 = true := by decide +kernel
theorem yc165_18 : block (columnOK true (flip 165) yv68 ws angular165) 18 1 = true := by decide +kernel
theorem yc165_19 : block (columnOK true (flip 165) yv68 ws angular165) 19 1 = true := by decide +kernel
theorem yc165_20 : block (columnOK true (flip 165) yv68 ws angular165) 20 1 = true := by decide +kernel
theorem yc165_21 : block (columnOK true (flip 165) yv68 ws angular165) 21 1 = true := by decide +kernel
theorem yc165_22 : block (columnOK true (flip 165) yv68 ws angular165) 22 1 = true := by decide +kernel
theorem yc165_23 : block (columnOK true (flip 165) yv68 ws angular165) 23 1 = true := by decide +kernel
theorem yc165_24 : block (columnOK true (flip 165) yv68 ws angular165) 24 1 = true := by decide +kernel
theorem yc165_25 : block (columnOK true (flip 165) yv68 ws angular165) 25 1 = true := by decide +kernel
theorem yc165_26 : block (columnOK true (flip 165) yv68 ws angular165) 26 1 = true := by decide +kernel
theorem yc165_27 : block (columnOK true (flip 165) yv68 ws angular165) 27 1 = true := by decide +kernel
theorem yc165_28 : block (columnOK true (flip 165) yv68 ws angular165) 28 1 = true := by decide +kernel
theorem yc165_29 : block (columnOK true (flip 165) yv68 ws angular165) 29 1 = true := by decide +kernel
theorem yc165_30 : block (columnOK true (flip 165) yv68 ws angular165) 30 1 = true := by decide +kernel
theorem yc165_31 : block (columnOK true (flip 165) yv68 ws angular165) 31 1 = true := by decide +kernel
theorem yc165_32 : block (columnOK true (flip 165) yv68 ws angular165) 32 1 = true := by decide +kernel
theorem yc165_33 : block (columnOK true (flip 165) yv68 ws angular165) 33 1 = true := by decide +kernel
theorem yc165_34 : block (columnOK true (flip 165) yv68 ws angular165) 34 1 = true := by decide +kernel
theorem yc165_35 : block (columnOK true (flip 165) yv68 ws angular165) 35 1 = true := by decide +kernel
theorem yc165_36 : block (columnOK true (flip 165) yv68 ws angular165) 36 1 = true := by decide +kernel
theorem yc165_37 : block (columnOK true (flip 165) yv68 ws angular165) 37 1 = true := by decide +kernel
theorem yc165_38 : block (columnOK true (flip 165) yv68 ws angular165) 38 1 = true := by decide +kernel
theorem yc165_39 : block (columnOK true (flip 165) yv68 ws angular165) 39 1 = true := by decide +kernel
theorem yc165_40 : block (columnOK true (flip 165) yv68 ws angular165) 40 1 = true := by decide +kernel
theorem yc165_41 : block (columnOK true (flip 165) yv68 ws angular165) 41 1 = true := by decide +kernel
theorem yc165_42 : block (columnOK true (flip 165) yv68 ws angular165) 42 1 = true := by decide +kernel
theorem yc165_43 : block (columnOK true (flip 165) yv68 ws angular165) 43 1 = true := by decide +kernel
theorem yc165_44 : block (columnOK true (flip 165) yv68 ws angular165) 44 1 = true := by decide +kernel
theorem yc165_45 : block (columnOK true (flip 165) yv68 ws angular165) 45 1 = true := by decide +kernel
theorem yc165_46 : block (columnOK true (flip 165) yv68 ws angular165) 46 1 = true := by decide +kernel
theorem yc165_47 : block (columnOK true (flip 165) yv68 ws angular165) 47 1 = true := by decide +kernel
theorem yc165_48 : block (columnOK true (flip 165) yv68 ws angular165) 48 1 = true := by decide +kernel
theorem yc165_49 : block (columnOK true (flip 165) yv68 ws angular165) 49 1 = true := by decide +kernel
theorem yc165_50 : block (columnOK true (flip 165) yv68 ws angular165) 50 1 = true := by decide +kernel
theorem yc165_51 : block (columnOK true (flip 165) yv68 ws angular165) 51 1 = true := by decide +kernel
theorem yc165_52 : block (columnOK true (flip 165) yv68 ws angular165) 52 1 = true := by decide +kernel
theorem yc165_53 : block (columnOK true (flip 165) yv68 ws angular165) 53 1 = true := by decide +kernel
theorem yc165_54 : block (columnOK true (flip 165) yv68 ws angular165) 54 1 = true := by decide +kernel
theorem yc165_55 : block (columnOK true (flip 165) yv68 ws angular165) 55 1 = true := by decide +kernel
theorem yc165_56 : block (columnOK true (flip 165) yv68 ws angular165) 56 1 = true := by decide +kernel
theorem yc165_57 : block (columnOK true (flip 165) yv68 ws angular165) 57 1 = true := by decide +kernel
theorem yc165_58 : block (columnOK true (flip 165) yv68 ws angular165) 58 1 = true := by decide +kernel
theorem yc165_59 : block (columnOK true (flip 165) yv68 ws angular165) 59 1 = true := by decide +kernel
theorem yc165_60 : block (columnOK true (flip 165) yv68 ws angular165) 60 1 = true := by decide +kernel
theorem yc165 : every (columnOK true (flip 165) yv68 ws angular165) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc165_0 yc165_1 rfl rfl) yc165_2 rfl rfl) yc165_3 rfl rfl) yc165_4 rfl rfl) yc165_5 rfl rfl) yc165_6 rfl rfl) yc165_7 rfl rfl) yc165_8 rfl rfl) yc165_9 rfl rfl) yc165_10 rfl rfl) yc165_11 rfl rfl) yc165_12 rfl rfl) yc165_13 rfl rfl) yc165_14 rfl rfl) yc165_15 rfl rfl) yc165_16 rfl rfl) yc165_17 rfl rfl) yc165_18 rfl rfl) yc165_19 rfl rfl) yc165_20 rfl rfl) yc165_21 rfl rfl) yc165_22 rfl rfl) yc165_23 rfl rfl) yc165_24 rfl rfl) yc165_25 rfl rfl) yc165_26 rfl rfl) yc165_27 rfl rfl) yc165_28 rfl rfl) yc165_29 rfl rfl) yc165_30 rfl rfl) yc165_31 rfl rfl) yc165_32 rfl rfl) yc165_33 rfl rfl) yc165_34 rfl rfl) yc165_35 rfl rfl) yc165_36 rfl rfl) yc165_37 rfl rfl) yc165_38 rfl rfl) yc165_39 rfl rfl) yc165_40 rfl rfl) yc165_41 rfl rfl) yc165_42 rfl rfl) yc165_43 rfl rfl) yc165_44 rfl rfl) yc165_45 rfl rfl) yc165_46 rfl rfl) yc165_47 rfl rfl) yc165_48 rfl rfl) yc165_49 rfl rfl) yc165_50 rfl rfl) yc165_51 rfl rfl) yc165_52 rfl rfl) yc165_53 rfl rfl) yc165_54 rfl rfl) yc165_55 rfl rfl) yc165_56 rfl rfl) yc165_57 rfl rfl) yc165_58 rfl rfl) yc165_59 rfl rfl) yc165_60 rfl rfl)
theorem yl165 : link 1026 true (flip 165) (read b68) yv68 ws angular165 = true :=
  linkFull yt68 yc165 (by decide +kernel)
theorem mid165 : intermediateOK angular165 = true := by decide +kernel
