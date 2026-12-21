import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a94 : Data := yReal 94
def b94 : Data := yImag 94
theorem yr94_0 : block (angChecks 94 a94 b94) 0 34 = true := angBlock_to_block 94 a94 b94 0 34 (by decide +kernel)
theorem yr94_1 : block (angChecks 94 a94 b94) 34 34 = true := angBlock_to_block 94 a94 b94 34 34 (by decide +kernel)
theorem yr94_2 : block (angChecks 94 a94 b94) 68 34 = true := angBlock_to_block 94 a94 b94 68 34 (by decide +kernel)
theorem yr94_3 : block (angChecks 94 a94 b94) 102 34 = true := angBlock_to_block 94 a94 b94 102 34 (by decide +kernel)
theorem yr94_4 : block (angChecks 94 a94 b94) 136 34 = true := angBlock_to_block 94 a94 b94 136 34 (by decide +kernel)
theorem yr94_5 : block (angChecks 94 a94 b94) 170 34 = true := angBlock_to_block 94 a94 b94 170 34 (by decide +kernel)
theorem yr94_6 : block (angChecks 94 a94 b94) 204 34 = true := angBlock_to_block 94 a94 b94 204 34 (by decide +kernel)
theorem yr94_7 : block (angChecks 94 a94 b94) 238 34 = true := angBlock_to_block 94 a94 b94 238 34 (by decide +kernel)
theorem yr94_8 : block (angChecks 94 a94 b94) 272 34 = true := angBlock_to_block 94 a94 b94 272 34 (by decide +kernel)
theorem yr94_9 : block (angChecks 94 a94 b94) 306 34 = true := angBlock_to_block 94 a94 b94 306 34 (by decide +kernel)
theorem yr94_10 : block (angChecks 94 a94 b94) 340 34 = true := angBlock_to_block 94 a94 b94 340 34 (by decide +kernel)
theorem yr94_11 : block (angChecks 94 a94 b94) 374 34 = true := angBlock_to_block 94 a94 b94 374 34 (by decide +kernel)
theorem yr94_12 : block (angChecks 94 a94 b94) 408 34 = true := angBlock_to_block 94 a94 b94 408 34 (by decide +kernel)
theorem yr94_13 : block (angChecks 94 a94 b94) 442 34 = true := angBlock_to_block 94 a94 b94 442 34 (by decide +kernel)
theorem yr94_14 : block (angChecks 94 a94 b94) 476 34 = true := angBlock_to_block 94 a94 b94 476 34 (by decide +kernel)
theorem yr94_15 : block (angChecks 94 a94 b94) 510 34 = true := angBlock_to_block 94 a94 b94 510 34 (by decide +kernel)
theorem yr94_16 : block (angChecks 94 a94 b94) 544 34 = true := angBlock_to_block 94 a94 b94 544 34 (by decide +kernel)
theorem yr94_17 : block (angChecks 94 a94 b94) 578 34 = true := angBlock_to_block 94 a94 b94 578 34 (by decide +kernel)
theorem yr94_18 : block (angChecks 94 a94 b94) 612 34 = true := angBlock_to_block 94 a94 b94 612 34 (by decide +kernel)
theorem yr94_19 : block (angChecks 94 a94 b94) 646 34 = true := angBlock_to_block 94 a94 b94 646 34 (by decide +kernel)
theorem yr94_20 : block (angChecks 94 a94 b94) 680 34 = true := angBlock_to_block 94 a94 b94 680 34 (by decide +kernel)
theorem yr94_21 : block (angChecks 94 a94 b94) 714 34 = true := angBlock_to_block 94 a94 b94 714 34 (by decide +kernel)
theorem yr94_22 : block (angChecks 94 a94 b94) 748 34 = true := angBlock_to_block 94 a94 b94 748 34 (by decide +kernel)
theorem yr94_23 : block (angChecks 94 a94 b94) 782 34 = true := angBlock_to_block 94 a94 b94 782 34 (by decide +kernel)
theorem yr94_24 : block (angChecks 94 a94 b94) 816 34 = true := angBlock_to_block 94 a94 b94 816 34 (by decide +kernel)
theorem yr94_25 : block (angChecks 94 a94 b94) 850 34 = true := angBlock_to_block 94 a94 b94 850 34 (by decide +kernel)
theorem yr94_26 : block (angChecks 94 a94 b94) 884 34 = true := angBlock_to_block 94 a94 b94 884 34 (by decide +kernel)
theorem yr94_27 : block (angChecks 94 a94 b94) 918 34 = true := angBlock_to_block 94 a94 b94 918 34 (by decide +kernel)
theorem yr94_28 : block (angChecks 94 a94 b94) 952 34 = true := angBlock_to_block 94 a94 b94 952 34 (by decide +kernel)
theorem yr94_29 : block (angChecks 94 a94 b94) 986 34 = true := angBlock_to_block 94 a94 b94 986 34 (by decide +kernel)
theorem yr94_30 : block (angChecks 94 a94 b94) 1020 6 = true := angBlock_to_block 94 a94 b94 1020 6 (by decide +kernel)
theorem yr94 : angularOK (ycell 94) (read a94) (read b94) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr94_0 yr94_1 rfl rfl) yr94_2 rfl rfl) yr94_3 rfl rfl) yr94_4 rfl rfl) yr94_5 rfl rfl) yr94_6 rfl rfl) yr94_7 rfl rfl) yr94_8 rfl rfl) yr94_9 rfl rfl) yr94_10 rfl rfl) yr94_11 rfl rfl) yr94_12 rfl rfl) yr94_13 rfl rfl) yr94_14 rfl rfl) yr94_15 rfl rfl) yr94_16 rfl rfl) yr94_17 rfl rfl) yr94_18 rfl rfl) yr94_19 rfl rfl) yr94_20 rfl rfl) yr94_21 rfl rfl) yr94_22 rfl rfl) yr94_23 rfl rfl) yr94_24 rfl rfl) yr94_25 rfl rfl) yr94_26 rfl rfl) yr94_27 rfl rfl) yr94_28 rfl rfl) yr94_29 rfl rfl) yr94_30 rfl rfl) (by decide +kernel)

def yv94 : PackedRows := yPacked 94
theorem yt94_0 : block (taylorOK (read b94) yv94) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 0 65 (by decide +kernel)
theorem yt94_1 : block (taylorOK (read b94) yv94) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 65 65 (by decide +kernel)
theorem yt94_2 : block (taylorOK (read b94) yv94) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 130 65 (by decide +kernel)
theorem yt94_3 : block (taylorOK (read b94) yv94) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 195 65 (by decide +kernel)
theorem yt94_4 : block (taylorOK (read b94) yv94) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 260 65 (by decide +kernel)
theorem yt94_5 : block (taylorOK (read b94) yv94) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 325 65 (by decide +kernel)
theorem yt94_6 : block (taylorOK (read b94) yv94) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 390 65 (by decide +kernel)
theorem yt94_7 : block (taylorOK (read b94) yv94) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 455 65 (by decide +kernel)
theorem yt94_8 : block (taylorOK (read b94) yv94) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 520 65 (by decide +kernel)
theorem yt94_9 : block (taylorOK (read b94) yv94) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 585 65 (by decide +kernel)
theorem yt94_10 : block (taylorOK (read b94) yv94) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 650 65 (by decide +kernel)
theorem yt94_11 : block (taylorOK (read b94) yv94) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 715 65 (by decide +kernel)
theorem yt94_12 : block (taylorOK (read b94) yv94) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 780 65 (by decide +kernel)
theorem yt94_13 : block (taylorOK (read b94) yv94) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 845 65 (by decide +kernel)
theorem yt94_14 : block (taylorOK (read b94) yv94) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 910 65 (by decide +kernel)
theorem yt94_15 : block (taylorOK (read b94) yv94) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b94 yv94 975 51 (by decide +kernel)
theorem yt94 : every (taylorOK (read b94) yv94) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt94_0 yt94_1 rfl rfl) yt94_2 rfl rfl) yt94_3 rfl rfl) yt94_4 rfl rfl) yt94_5 rfl rfl) yt94_6 rfl rfl) yt94_7 rfl rfl) yt94_8 rfl rfl) yt94_9 rfl rfl) yt94_10 rfl rfl) yt94_11 rfl rfl) yt94_12 rfl rfl) yt94_13 rfl rfl) yt94_14 rfl rfl) yt94_15 rfl rfl)
theorem yc94_0 : block (columnOK true (flip 94) yv94 ws angular94) 0 1 = true := by decide +kernel
theorem yc94_1 : block (columnOK true (flip 94) yv94 ws angular94) 1 1 = true := by decide +kernel
theorem yc94_2 : block (columnOK true (flip 94) yv94 ws angular94) 2 1 = true := by decide +kernel
theorem yc94_3 : block (columnOK true (flip 94) yv94 ws angular94) 3 1 = true := by decide +kernel
theorem yc94_4 : block (columnOK true (flip 94) yv94 ws angular94) 4 1 = true := by decide +kernel
theorem yc94_5 : block (columnOK true (flip 94) yv94 ws angular94) 5 1 = true := by decide +kernel
theorem yc94_6 : block (columnOK true (flip 94) yv94 ws angular94) 6 1 = true := by decide +kernel
theorem yc94_7 : block (columnOK true (flip 94) yv94 ws angular94) 7 1 = true := by decide +kernel
theorem yc94_8 : block (columnOK true (flip 94) yv94 ws angular94) 8 1 = true := by decide +kernel
theorem yc94_9 : block (columnOK true (flip 94) yv94 ws angular94) 9 1 = true := by decide +kernel
theorem yc94_10 : block (columnOK true (flip 94) yv94 ws angular94) 10 1 = true := by decide +kernel
theorem yc94_11 : block (columnOK true (flip 94) yv94 ws angular94) 11 1 = true := by decide +kernel
theorem yc94_12 : block (columnOK true (flip 94) yv94 ws angular94) 12 1 = true := by decide +kernel
theorem yc94_13 : block (columnOK true (flip 94) yv94 ws angular94) 13 1 = true := by decide +kernel
theorem yc94_14 : block (columnOK true (flip 94) yv94 ws angular94) 14 1 = true := by decide +kernel
theorem yc94_15 : block (columnOK true (flip 94) yv94 ws angular94) 15 1 = true := by decide +kernel
theorem yc94_16 : block (columnOK true (flip 94) yv94 ws angular94) 16 1 = true := by decide +kernel
theorem yc94_17 : block (columnOK true (flip 94) yv94 ws angular94) 17 1 = true := by decide +kernel
theorem yc94_18 : block (columnOK true (flip 94) yv94 ws angular94) 18 1 = true := by decide +kernel
theorem yc94_19 : block (columnOK true (flip 94) yv94 ws angular94) 19 1 = true := by decide +kernel
theorem yc94_20 : block (columnOK true (flip 94) yv94 ws angular94) 20 1 = true := by decide +kernel
theorem yc94_21 : block (columnOK true (flip 94) yv94 ws angular94) 21 1 = true := by decide +kernel
theorem yc94_22 : block (columnOK true (flip 94) yv94 ws angular94) 22 1 = true := by decide +kernel
theorem yc94_23 : block (columnOK true (flip 94) yv94 ws angular94) 23 1 = true := by decide +kernel
theorem yc94_24 : block (columnOK true (flip 94) yv94 ws angular94) 24 1 = true := by decide +kernel
theorem yc94_25 : block (columnOK true (flip 94) yv94 ws angular94) 25 1 = true := by decide +kernel
theorem yc94_26 : block (columnOK true (flip 94) yv94 ws angular94) 26 1 = true := by decide +kernel
theorem yc94_27 : block (columnOK true (flip 94) yv94 ws angular94) 27 1 = true := by decide +kernel
theorem yc94_28 : block (columnOK true (flip 94) yv94 ws angular94) 28 1 = true := by decide +kernel
theorem yc94_29 : block (columnOK true (flip 94) yv94 ws angular94) 29 1 = true := by decide +kernel
theorem yc94_30 : block (columnOK true (flip 94) yv94 ws angular94) 30 1 = true := by decide +kernel
theorem yc94_31 : block (columnOK true (flip 94) yv94 ws angular94) 31 1 = true := by decide +kernel
theorem yc94_32 : block (columnOK true (flip 94) yv94 ws angular94) 32 1 = true := by decide +kernel
theorem yc94_33 : block (columnOK true (flip 94) yv94 ws angular94) 33 1 = true := by decide +kernel
theorem yc94_34 : block (columnOK true (flip 94) yv94 ws angular94) 34 1 = true := by decide +kernel
theorem yc94_35 : block (columnOK true (flip 94) yv94 ws angular94) 35 1 = true := by decide +kernel
theorem yc94_36 : block (columnOK true (flip 94) yv94 ws angular94) 36 1 = true := by decide +kernel
theorem yc94_37 : block (columnOK true (flip 94) yv94 ws angular94) 37 1 = true := by decide +kernel
theorem yc94_38 : block (columnOK true (flip 94) yv94 ws angular94) 38 1 = true := by decide +kernel
theorem yc94_39 : block (columnOK true (flip 94) yv94 ws angular94) 39 1 = true := by decide +kernel
theorem yc94_40 : block (columnOK true (flip 94) yv94 ws angular94) 40 1 = true := by decide +kernel
theorem yc94_41 : block (columnOK true (flip 94) yv94 ws angular94) 41 1 = true := by decide +kernel
theorem yc94_42 : block (columnOK true (flip 94) yv94 ws angular94) 42 1 = true := by decide +kernel
theorem yc94_43 : block (columnOK true (flip 94) yv94 ws angular94) 43 1 = true := by decide +kernel
theorem yc94_44 : block (columnOK true (flip 94) yv94 ws angular94) 44 1 = true := by decide +kernel
theorem yc94_45 : block (columnOK true (flip 94) yv94 ws angular94) 45 1 = true := by decide +kernel
theorem yc94_46 : block (columnOK true (flip 94) yv94 ws angular94) 46 1 = true := by decide +kernel
theorem yc94_47 : block (columnOK true (flip 94) yv94 ws angular94) 47 1 = true := by decide +kernel
theorem yc94_48 : block (columnOK true (flip 94) yv94 ws angular94) 48 1 = true := by decide +kernel
theorem yc94_49 : block (columnOK true (flip 94) yv94 ws angular94) 49 1 = true := by decide +kernel
theorem yc94_50 : block (columnOK true (flip 94) yv94 ws angular94) 50 1 = true := by decide +kernel
theorem yc94_51 : block (columnOK true (flip 94) yv94 ws angular94) 51 1 = true := by decide +kernel
theorem yc94_52 : block (columnOK true (flip 94) yv94 ws angular94) 52 1 = true := by decide +kernel
theorem yc94_53 : block (columnOK true (flip 94) yv94 ws angular94) 53 1 = true := by decide +kernel
theorem yc94_54 : block (columnOK true (flip 94) yv94 ws angular94) 54 1 = true := by decide +kernel
theorem yc94_55 : block (columnOK true (flip 94) yv94 ws angular94) 55 1 = true := by decide +kernel
theorem yc94_56 : block (columnOK true (flip 94) yv94 ws angular94) 56 1 = true := by decide +kernel
theorem yc94_57 : block (columnOK true (flip 94) yv94 ws angular94) 57 1 = true := by decide +kernel
theorem yc94_58 : block (columnOK true (flip 94) yv94 ws angular94) 58 1 = true := by decide +kernel
theorem yc94_59 : block (columnOK true (flip 94) yv94 ws angular94) 59 1 = true := by decide +kernel
theorem yc94_60 : block (columnOK true (flip 94) yv94 ws angular94) 60 1 = true := by decide +kernel
theorem yc94 : every (columnOK true (flip 94) yv94 ws angular94) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc94_0 yc94_1 rfl rfl) yc94_2 rfl rfl) yc94_3 rfl rfl) yc94_4 rfl rfl) yc94_5 rfl rfl) yc94_6 rfl rfl) yc94_7 rfl rfl) yc94_8 rfl rfl) yc94_9 rfl rfl) yc94_10 rfl rfl) yc94_11 rfl rfl) yc94_12 rfl rfl) yc94_13 rfl rfl) yc94_14 rfl rfl) yc94_15 rfl rfl) yc94_16 rfl rfl) yc94_17 rfl rfl) yc94_18 rfl rfl) yc94_19 rfl rfl) yc94_20 rfl rfl) yc94_21 rfl rfl) yc94_22 rfl rfl) yc94_23 rfl rfl) yc94_24 rfl rfl) yc94_25 rfl rfl) yc94_26 rfl rfl) yc94_27 rfl rfl) yc94_28 rfl rfl) yc94_29 rfl rfl) yc94_30 rfl rfl) yc94_31 rfl rfl) yc94_32 rfl rfl) yc94_33 rfl rfl) yc94_34 rfl rfl) yc94_35 rfl rfl) yc94_36 rfl rfl) yc94_37 rfl rfl) yc94_38 rfl rfl) yc94_39 rfl rfl) yc94_40 rfl rfl) yc94_41 rfl rfl) yc94_42 rfl rfl) yc94_43 rfl rfl) yc94_44 rfl rfl) yc94_45 rfl rfl) yc94_46 rfl rfl) yc94_47 rfl rfl) yc94_48 rfl rfl) yc94_49 rfl rfl) yc94_50 rfl rfl) yc94_51 rfl rfl) yc94_52 rfl rfl) yc94_53 rfl rfl) yc94_54 rfl rfl) yc94_55 rfl rfl) yc94_56 rfl rfl) yc94_57 rfl rfl) yc94_58 rfl rfl) yc94_59 rfl rfl) yc94_60 rfl rfl)
theorem yl94 : link 1026 true (flip 94) (read b94) yv94 ws angular94 = true :=
  linkFull yt94 yc94 (by decide +kernel)
theorem mid94 : intermediateOK angular94 = true := by decide +kernel
theorem yc191_0 : block (columnOK true (flip 191) yv94 ws angular191) 0 1 = true := by decide +kernel
theorem yc191_1 : block (columnOK true (flip 191) yv94 ws angular191) 1 1 = true := by decide +kernel
theorem yc191_2 : block (columnOK true (flip 191) yv94 ws angular191) 2 1 = true := by decide +kernel
theorem yc191_3 : block (columnOK true (flip 191) yv94 ws angular191) 3 1 = true := by decide +kernel
theorem yc191_4 : block (columnOK true (flip 191) yv94 ws angular191) 4 1 = true := by decide +kernel
theorem yc191_5 : block (columnOK true (flip 191) yv94 ws angular191) 5 1 = true := by decide +kernel
theorem yc191_6 : block (columnOK true (flip 191) yv94 ws angular191) 6 1 = true := by decide +kernel
theorem yc191_7 : block (columnOK true (flip 191) yv94 ws angular191) 7 1 = true := by decide +kernel
theorem yc191_8 : block (columnOK true (flip 191) yv94 ws angular191) 8 1 = true := by decide +kernel
theorem yc191_9 : block (columnOK true (flip 191) yv94 ws angular191) 9 1 = true := by decide +kernel
theorem yc191_10 : block (columnOK true (flip 191) yv94 ws angular191) 10 1 = true := by decide +kernel
theorem yc191_11 : block (columnOK true (flip 191) yv94 ws angular191) 11 1 = true := by decide +kernel
theorem yc191_12 : block (columnOK true (flip 191) yv94 ws angular191) 12 1 = true := by decide +kernel
theorem yc191_13 : block (columnOK true (flip 191) yv94 ws angular191) 13 1 = true := by decide +kernel
theorem yc191_14 : block (columnOK true (flip 191) yv94 ws angular191) 14 1 = true := by decide +kernel
theorem yc191_15 : block (columnOK true (flip 191) yv94 ws angular191) 15 1 = true := by decide +kernel
theorem yc191_16 : block (columnOK true (flip 191) yv94 ws angular191) 16 1 = true := by decide +kernel
theorem yc191_17 : block (columnOK true (flip 191) yv94 ws angular191) 17 1 = true := by decide +kernel
theorem yc191_18 : block (columnOK true (flip 191) yv94 ws angular191) 18 1 = true := by decide +kernel
theorem yc191_19 : block (columnOK true (flip 191) yv94 ws angular191) 19 1 = true := by decide +kernel
theorem yc191_20 : block (columnOK true (flip 191) yv94 ws angular191) 20 1 = true := by decide +kernel
theorem yc191_21 : block (columnOK true (flip 191) yv94 ws angular191) 21 1 = true := by decide +kernel
theorem yc191_22 : block (columnOK true (flip 191) yv94 ws angular191) 22 1 = true := by decide +kernel
theorem yc191_23 : block (columnOK true (flip 191) yv94 ws angular191) 23 1 = true := by decide +kernel
theorem yc191_24 : block (columnOK true (flip 191) yv94 ws angular191) 24 1 = true := by decide +kernel
theorem yc191_25 : block (columnOK true (flip 191) yv94 ws angular191) 25 1 = true := by decide +kernel
theorem yc191_26 : block (columnOK true (flip 191) yv94 ws angular191) 26 1 = true := by decide +kernel
theorem yc191_27 : block (columnOK true (flip 191) yv94 ws angular191) 27 1 = true := by decide +kernel
theorem yc191_28 : block (columnOK true (flip 191) yv94 ws angular191) 28 1 = true := by decide +kernel
theorem yc191_29 : block (columnOK true (flip 191) yv94 ws angular191) 29 1 = true := by decide +kernel
theorem yc191_30 : block (columnOK true (flip 191) yv94 ws angular191) 30 1 = true := by decide +kernel
theorem yc191_31 : block (columnOK true (flip 191) yv94 ws angular191) 31 1 = true := by decide +kernel
theorem yc191_32 : block (columnOK true (flip 191) yv94 ws angular191) 32 1 = true := by decide +kernel
theorem yc191_33 : block (columnOK true (flip 191) yv94 ws angular191) 33 1 = true := by decide +kernel
theorem yc191_34 : block (columnOK true (flip 191) yv94 ws angular191) 34 1 = true := by decide +kernel
theorem yc191_35 : block (columnOK true (flip 191) yv94 ws angular191) 35 1 = true := by decide +kernel
theorem yc191_36 : block (columnOK true (flip 191) yv94 ws angular191) 36 1 = true := by decide +kernel
theorem yc191_37 : block (columnOK true (flip 191) yv94 ws angular191) 37 1 = true := by decide +kernel
theorem yc191_38 : block (columnOK true (flip 191) yv94 ws angular191) 38 1 = true := by decide +kernel
theorem yc191_39 : block (columnOK true (flip 191) yv94 ws angular191) 39 1 = true := by decide +kernel
theorem yc191_40 : block (columnOK true (flip 191) yv94 ws angular191) 40 1 = true := by decide +kernel
theorem yc191_41 : block (columnOK true (flip 191) yv94 ws angular191) 41 1 = true := by decide +kernel
theorem yc191_42 : block (columnOK true (flip 191) yv94 ws angular191) 42 1 = true := by decide +kernel
theorem yc191_43 : block (columnOK true (flip 191) yv94 ws angular191) 43 1 = true := by decide +kernel
theorem yc191_44 : block (columnOK true (flip 191) yv94 ws angular191) 44 1 = true := by decide +kernel
theorem yc191_45 : block (columnOK true (flip 191) yv94 ws angular191) 45 1 = true := by decide +kernel
theorem yc191_46 : block (columnOK true (flip 191) yv94 ws angular191) 46 1 = true := by decide +kernel
theorem yc191_47 : block (columnOK true (flip 191) yv94 ws angular191) 47 1 = true := by decide +kernel
theorem yc191_48 : block (columnOK true (flip 191) yv94 ws angular191) 48 1 = true := by decide +kernel
theorem yc191_49 : block (columnOK true (flip 191) yv94 ws angular191) 49 1 = true := by decide +kernel
theorem yc191_50 : block (columnOK true (flip 191) yv94 ws angular191) 50 1 = true := by decide +kernel
theorem yc191_51 : block (columnOK true (flip 191) yv94 ws angular191) 51 1 = true := by decide +kernel
theorem yc191_52 : block (columnOK true (flip 191) yv94 ws angular191) 52 1 = true := by decide +kernel
theorem yc191_53 : block (columnOK true (flip 191) yv94 ws angular191) 53 1 = true := by decide +kernel
theorem yc191_54 : block (columnOK true (flip 191) yv94 ws angular191) 54 1 = true := by decide +kernel
theorem yc191_55 : block (columnOK true (flip 191) yv94 ws angular191) 55 1 = true := by decide +kernel
theorem yc191_56 : block (columnOK true (flip 191) yv94 ws angular191) 56 1 = true := by decide +kernel
theorem yc191_57 : block (columnOK true (flip 191) yv94 ws angular191) 57 1 = true := by decide +kernel
theorem yc191_58 : block (columnOK true (flip 191) yv94 ws angular191) 58 1 = true := by decide +kernel
theorem yc191_59 : block (columnOK true (flip 191) yv94 ws angular191) 59 1 = true := by decide +kernel
theorem yc191_60 : block (columnOK true (flip 191) yv94 ws angular191) 60 1 = true := by decide +kernel
theorem yc191 : every (columnOK true (flip 191) yv94 ws angular191) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc191_0 yc191_1 rfl rfl) yc191_2 rfl rfl) yc191_3 rfl rfl) yc191_4 rfl rfl) yc191_5 rfl rfl) yc191_6 rfl rfl) yc191_7 rfl rfl) yc191_8 rfl rfl) yc191_9 rfl rfl) yc191_10 rfl rfl) yc191_11 rfl rfl) yc191_12 rfl rfl) yc191_13 rfl rfl) yc191_14 rfl rfl) yc191_15 rfl rfl) yc191_16 rfl rfl) yc191_17 rfl rfl) yc191_18 rfl rfl) yc191_19 rfl rfl) yc191_20 rfl rfl) yc191_21 rfl rfl) yc191_22 rfl rfl) yc191_23 rfl rfl) yc191_24 rfl rfl) yc191_25 rfl rfl) yc191_26 rfl rfl) yc191_27 rfl rfl) yc191_28 rfl rfl) yc191_29 rfl rfl) yc191_30 rfl rfl) yc191_31 rfl rfl) yc191_32 rfl rfl) yc191_33 rfl rfl) yc191_34 rfl rfl) yc191_35 rfl rfl) yc191_36 rfl rfl) yc191_37 rfl rfl) yc191_38 rfl rfl) yc191_39 rfl rfl) yc191_40 rfl rfl) yc191_41 rfl rfl) yc191_42 rfl rfl) yc191_43 rfl rfl) yc191_44 rfl rfl) yc191_45 rfl rfl) yc191_46 rfl rfl) yc191_47 rfl rfl) yc191_48 rfl rfl) yc191_49 rfl rfl) yc191_50 rfl rfl) yc191_51 rfl rfl) yc191_52 rfl rfl) yc191_53 rfl rfl) yc191_54 rfl rfl) yc191_55 rfl rfl) yc191_56 rfl rfl) yc191_57 rfl rfl) yc191_58 rfl rfl) yc191_59 rfl rfl) yc191_60 rfl rfl)
theorem yl191 : link 1026 true (flip 191) (read b94) yv94 ws angular191 = true :=
  linkFull yt94 yc191 (by decide +kernel)
theorem mid191 : intermediateOK angular191 = true := by decide +kernel
