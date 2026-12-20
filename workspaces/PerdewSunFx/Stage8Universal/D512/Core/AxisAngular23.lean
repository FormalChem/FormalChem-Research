import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a23 : Data := yReal 23
def b23 : Data := yImag 23
theorem yr23_0 : block (angChecks 23 a23 b23) 0 34 = true := angBlock_to_block 23 a23 b23 0 34 (by decide +kernel)
theorem yr23_1 : block (angChecks 23 a23 b23) 34 34 = true := angBlock_to_block 23 a23 b23 34 34 (by decide +kernel)
theorem yr23_2 : block (angChecks 23 a23 b23) 68 34 = true := angBlock_to_block 23 a23 b23 68 34 (by decide +kernel)
theorem yr23_3 : block (angChecks 23 a23 b23) 102 34 = true := angBlock_to_block 23 a23 b23 102 34 (by decide +kernel)
theorem yr23_4 : block (angChecks 23 a23 b23) 136 34 = true := angBlock_to_block 23 a23 b23 136 34 (by decide +kernel)
theorem yr23_5 : block (angChecks 23 a23 b23) 170 34 = true := angBlock_to_block 23 a23 b23 170 34 (by decide +kernel)
theorem yr23_6 : block (angChecks 23 a23 b23) 204 34 = true := angBlock_to_block 23 a23 b23 204 34 (by decide +kernel)
theorem yr23_7 : block (angChecks 23 a23 b23) 238 34 = true := angBlock_to_block 23 a23 b23 238 34 (by decide +kernel)
theorem yr23_8 : block (angChecks 23 a23 b23) 272 34 = true := angBlock_to_block 23 a23 b23 272 34 (by decide +kernel)
theorem yr23_9 : block (angChecks 23 a23 b23) 306 34 = true := angBlock_to_block 23 a23 b23 306 34 (by decide +kernel)
theorem yr23_10 : block (angChecks 23 a23 b23) 340 34 = true := angBlock_to_block 23 a23 b23 340 34 (by decide +kernel)
theorem yr23_11 : block (angChecks 23 a23 b23) 374 34 = true := angBlock_to_block 23 a23 b23 374 34 (by decide +kernel)
theorem yr23_12 : block (angChecks 23 a23 b23) 408 34 = true := angBlock_to_block 23 a23 b23 408 34 (by decide +kernel)
theorem yr23_13 : block (angChecks 23 a23 b23) 442 34 = true := angBlock_to_block 23 a23 b23 442 34 (by decide +kernel)
theorem yr23_14 : block (angChecks 23 a23 b23) 476 34 = true := angBlock_to_block 23 a23 b23 476 34 (by decide +kernel)
theorem yr23_15 : block (angChecks 23 a23 b23) 510 34 = true := angBlock_to_block 23 a23 b23 510 34 (by decide +kernel)
theorem yr23_16 : block (angChecks 23 a23 b23) 544 34 = true := angBlock_to_block 23 a23 b23 544 34 (by decide +kernel)
theorem yr23_17 : block (angChecks 23 a23 b23) 578 34 = true := angBlock_to_block 23 a23 b23 578 34 (by decide +kernel)
theorem yr23_18 : block (angChecks 23 a23 b23) 612 34 = true := angBlock_to_block 23 a23 b23 612 34 (by decide +kernel)
theorem yr23_19 : block (angChecks 23 a23 b23) 646 34 = true := angBlock_to_block 23 a23 b23 646 34 (by decide +kernel)
theorem yr23_20 : block (angChecks 23 a23 b23) 680 34 = true := angBlock_to_block 23 a23 b23 680 34 (by decide +kernel)
theorem yr23_21 : block (angChecks 23 a23 b23) 714 34 = true := angBlock_to_block 23 a23 b23 714 34 (by decide +kernel)
theorem yr23_22 : block (angChecks 23 a23 b23) 748 34 = true := angBlock_to_block 23 a23 b23 748 34 (by decide +kernel)
theorem yr23_23 : block (angChecks 23 a23 b23) 782 34 = true := angBlock_to_block 23 a23 b23 782 34 (by decide +kernel)
theorem yr23_24 : block (angChecks 23 a23 b23) 816 34 = true := angBlock_to_block 23 a23 b23 816 34 (by decide +kernel)
theorem yr23_25 : block (angChecks 23 a23 b23) 850 34 = true := angBlock_to_block 23 a23 b23 850 34 (by decide +kernel)
theorem yr23_26 : block (angChecks 23 a23 b23) 884 34 = true := angBlock_to_block 23 a23 b23 884 34 (by decide +kernel)
theorem yr23_27 : block (angChecks 23 a23 b23) 918 34 = true := angBlock_to_block 23 a23 b23 918 34 (by decide +kernel)
theorem yr23_28 : block (angChecks 23 a23 b23) 952 34 = true := angBlock_to_block 23 a23 b23 952 34 (by decide +kernel)
theorem yr23_29 : block (angChecks 23 a23 b23) 986 34 = true := angBlock_to_block 23 a23 b23 986 34 (by decide +kernel)
theorem yr23_30 : block (angChecks 23 a23 b23) 1020 6 = true := angBlock_to_block 23 a23 b23 1020 6 (by decide +kernel)
theorem yr23 : angularOK (ycell 23) (read a23) (read b23) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr23_0 yr23_1 rfl rfl) yr23_2 rfl rfl) yr23_3 rfl rfl) yr23_4 rfl rfl) yr23_5 rfl rfl) yr23_6 rfl rfl) yr23_7 rfl rfl) yr23_8 rfl rfl) yr23_9 rfl rfl) yr23_10 rfl rfl) yr23_11 rfl rfl) yr23_12 rfl rfl) yr23_13 rfl rfl) yr23_14 rfl rfl) yr23_15 rfl rfl) yr23_16 rfl rfl) yr23_17 rfl rfl) yr23_18 rfl rfl) yr23_19 rfl rfl) yr23_20 rfl rfl) yr23_21 rfl rfl) yr23_22 rfl rfl) yr23_23 rfl rfl) yr23_24 rfl rfl) yr23_25 rfl rfl) yr23_26 rfl rfl) yr23_27 rfl rfl) yr23_28 rfl rfl) yr23_29 rfl rfl) yr23_30 rfl rfl) (by decide +kernel)

def yv23 : PackedRows := yPacked 23
theorem yt23_0 : block (taylorOK (read b23) yv23) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 0 65 (by decide +kernel)
theorem yt23_1 : block (taylorOK (read b23) yv23) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 65 65 (by decide +kernel)
theorem yt23_2 : block (taylorOK (read b23) yv23) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 130 65 (by decide +kernel)
theorem yt23_3 : block (taylorOK (read b23) yv23) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 195 65 (by decide +kernel)
theorem yt23_4 : block (taylorOK (read b23) yv23) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 260 65 (by decide +kernel)
theorem yt23_5 : block (taylorOK (read b23) yv23) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 325 65 (by decide +kernel)
theorem yt23_6 : block (taylorOK (read b23) yv23) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 390 65 (by decide +kernel)
theorem yt23_7 : block (taylorOK (read b23) yv23) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 455 65 (by decide +kernel)
theorem yt23_8 : block (taylorOK (read b23) yv23) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 520 65 (by decide +kernel)
theorem yt23_9 : block (taylorOK (read b23) yv23) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 585 65 (by decide +kernel)
theorem yt23_10 : block (taylorOK (read b23) yv23) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 650 65 (by decide +kernel)
theorem yt23_11 : block (taylorOK (read b23) yv23) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 715 65 (by decide +kernel)
theorem yt23_12 : block (taylorOK (read b23) yv23) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 780 65 (by decide +kernel)
theorem yt23_13 : block (taylorOK (read b23) yv23) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 845 65 (by decide +kernel)
theorem yt23_14 : block (taylorOK (read b23) yv23) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 910 65 (by decide +kernel)
theorem yt23_15 : block (taylorOK (read b23) yv23) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b23 yv23 975 51 (by decide +kernel)
theorem yt23 : every (taylorOK (read b23) yv23) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt23_0 yt23_1 rfl rfl) yt23_2 rfl rfl) yt23_3 rfl rfl) yt23_4 rfl rfl) yt23_5 rfl rfl) yt23_6 rfl rfl) yt23_7 rfl rfl) yt23_8 rfl rfl) yt23_9 rfl rfl) yt23_10 rfl rfl) yt23_11 rfl rfl) yt23_12 rfl rfl) yt23_13 rfl rfl) yt23_14 rfl rfl) yt23_15 rfl rfl)
theorem yc23_0 : block (columnOK true (flip 23) yv23 ws angular23) 0 1 = true := by decide +kernel
theorem yc23_1 : block (columnOK true (flip 23) yv23 ws angular23) 1 1 = true := by decide +kernel
theorem yc23_2 : block (columnOK true (flip 23) yv23 ws angular23) 2 1 = true := by decide +kernel
theorem yc23_3 : block (columnOK true (flip 23) yv23 ws angular23) 3 1 = true := by decide +kernel
theorem yc23_4 : block (columnOK true (flip 23) yv23 ws angular23) 4 1 = true := by decide +kernel
theorem yc23_5 : block (columnOK true (flip 23) yv23 ws angular23) 5 1 = true := by decide +kernel
theorem yc23_6 : block (columnOK true (flip 23) yv23 ws angular23) 6 1 = true := by decide +kernel
theorem yc23_7 : block (columnOK true (flip 23) yv23 ws angular23) 7 1 = true := by decide +kernel
theorem yc23_8 : block (columnOK true (flip 23) yv23 ws angular23) 8 1 = true := by decide +kernel
theorem yc23_9 : block (columnOK true (flip 23) yv23 ws angular23) 9 1 = true := by decide +kernel
theorem yc23_10 : block (columnOK true (flip 23) yv23 ws angular23) 10 1 = true := by decide +kernel
theorem yc23_11 : block (columnOK true (flip 23) yv23 ws angular23) 11 1 = true := by decide +kernel
theorem yc23_12 : block (columnOK true (flip 23) yv23 ws angular23) 12 1 = true := by decide +kernel
theorem yc23_13 : block (columnOK true (flip 23) yv23 ws angular23) 13 1 = true := by decide +kernel
theorem yc23_14 : block (columnOK true (flip 23) yv23 ws angular23) 14 1 = true := by decide +kernel
theorem yc23_15 : block (columnOK true (flip 23) yv23 ws angular23) 15 1 = true := by decide +kernel
theorem yc23_16 : block (columnOK true (flip 23) yv23 ws angular23) 16 1 = true := by decide +kernel
theorem yc23_17 : block (columnOK true (flip 23) yv23 ws angular23) 17 1 = true := by decide +kernel
theorem yc23_18 : block (columnOK true (flip 23) yv23 ws angular23) 18 1 = true := by decide +kernel
theorem yc23_19 : block (columnOK true (flip 23) yv23 ws angular23) 19 1 = true := by decide +kernel
theorem yc23_20 : block (columnOK true (flip 23) yv23 ws angular23) 20 1 = true := by decide +kernel
theorem yc23_21 : block (columnOK true (flip 23) yv23 ws angular23) 21 1 = true := by decide +kernel
theorem yc23_22 : block (columnOK true (flip 23) yv23 ws angular23) 22 1 = true := by decide +kernel
theorem yc23_23 : block (columnOK true (flip 23) yv23 ws angular23) 23 1 = true := by decide +kernel
theorem yc23_24 : block (columnOK true (flip 23) yv23 ws angular23) 24 1 = true := by decide +kernel
theorem yc23_25 : block (columnOK true (flip 23) yv23 ws angular23) 25 1 = true := by decide +kernel
theorem yc23_26 : block (columnOK true (flip 23) yv23 ws angular23) 26 1 = true := by decide +kernel
theorem yc23_27 : block (columnOK true (flip 23) yv23 ws angular23) 27 1 = true := by decide +kernel
theorem yc23_28 : block (columnOK true (flip 23) yv23 ws angular23) 28 1 = true := by decide +kernel
theorem yc23_29 : block (columnOK true (flip 23) yv23 ws angular23) 29 1 = true := by decide +kernel
theorem yc23_30 : block (columnOK true (flip 23) yv23 ws angular23) 30 1 = true := by decide +kernel
theorem yc23_31 : block (columnOK true (flip 23) yv23 ws angular23) 31 1 = true := by decide +kernel
theorem yc23_32 : block (columnOK true (flip 23) yv23 ws angular23) 32 1 = true := by decide +kernel
theorem yc23_33 : block (columnOK true (flip 23) yv23 ws angular23) 33 1 = true := by decide +kernel
theorem yc23_34 : block (columnOK true (flip 23) yv23 ws angular23) 34 1 = true := by decide +kernel
theorem yc23_35 : block (columnOK true (flip 23) yv23 ws angular23) 35 1 = true := by decide +kernel
theorem yc23_36 : block (columnOK true (flip 23) yv23 ws angular23) 36 1 = true := by decide +kernel
theorem yc23_37 : block (columnOK true (flip 23) yv23 ws angular23) 37 1 = true := by decide +kernel
theorem yc23_38 : block (columnOK true (flip 23) yv23 ws angular23) 38 1 = true := by decide +kernel
theorem yc23_39 : block (columnOK true (flip 23) yv23 ws angular23) 39 1 = true := by decide +kernel
theorem yc23_40 : block (columnOK true (flip 23) yv23 ws angular23) 40 1 = true := by decide +kernel
theorem yc23_41 : block (columnOK true (flip 23) yv23 ws angular23) 41 1 = true := by decide +kernel
theorem yc23_42 : block (columnOK true (flip 23) yv23 ws angular23) 42 1 = true := by decide +kernel
theorem yc23_43 : block (columnOK true (flip 23) yv23 ws angular23) 43 1 = true := by decide +kernel
theorem yc23_44 : block (columnOK true (flip 23) yv23 ws angular23) 44 1 = true := by decide +kernel
theorem yc23_45 : block (columnOK true (flip 23) yv23 ws angular23) 45 1 = true := by decide +kernel
theorem yc23_46 : block (columnOK true (flip 23) yv23 ws angular23) 46 1 = true := by decide +kernel
theorem yc23_47 : block (columnOK true (flip 23) yv23 ws angular23) 47 1 = true := by decide +kernel
theorem yc23_48 : block (columnOK true (flip 23) yv23 ws angular23) 48 1 = true := by decide +kernel
theorem yc23_49 : block (columnOK true (flip 23) yv23 ws angular23) 49 1 = true := by decide +kernel
theorem yc23_50 : block (columnOK true (flip 23) yv23 ws angular23) 50 1 = true := by decide +kernel
theorem yc23_51 : block (columnOK true (flip 23) yv23 ws angular23) 51 1 = true := by decide +kernel
theorem yc23_52 : block (columnOK true (flip 23) yv23 ws angular23) 52 1 = true := by decide +kernel
theorem yc23_53 : block (columnOK true (flip 23) yv23 ws angular23) 53 1 = true := by decide +kernel
theorem yc23_54 : block (columnOK true (flip 23) yv23 ws angular23) 54 1 = true := by decide +kernel
theorem yc23_55 : block (columnOK true (flip 23) yv23 ws angular23) 55 1 = true := by decide +kernel
theorem yc23_56 : block (columnOK true (flip 23) yv23 ws angular23) 56 1 = true := by decide +kernel
theorem yc23_57 : block (columnOK true (flip 23) yv23 ws angular23) 57 1 = true := by decide +kernel
theorem yc23_58 : block (columnOK true (flip 23) yv23 ws angular23) 58 1 = true := by decide +kernel
theorem yc23_59 : block (columnOK true (flip 23) yv23 ws angular23) 59 1 = true := by decide +kernel
theorem yc23_60 : block (columnOK true (flip 23) yv23 ws angular23) 60 1 = true := by decide +kernel
theorem yc23 : every (columnOK true (flip 23) yv23 ws angular23) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc23_0 yc23_1 rfl rfl) yc23_2 rfl rfl) yc23_3 rfl rfl) yc23_4 rfl rfl) yc23_5 rfl rfl) yc23_6 rfl rfl) yc23_7 rfl rfl) yc23_8 rfl rfl) yc23_9 rfl rfl) yc23_10 rfl rfl) yc23_11 rfl rfl) yc23_12 rfl rfl) yc23_13 rfl rfl) yc23_14 rfl rfl) yc23_15 rfl rfl) yc23_16 rfl rfl) yc23_17 rfl rfl) yc23_18 rfl rfl) yc23_19 rfl rfl) yc23_20 rfl rfl) yc23_21 rfl rfl) yc23_22 rfl rfl) yc23_23 rfl rfl) yc23_24 rfl rfl) yc23_25 rfl rfl) yc23_26 rfl rfl) yc23_27 rfl rfl) yc23_28 rfl rfl) yc23_29 rfl rfl) yc23_30 rfl rfl) yc23_31 rfl rfl) yc23_32 rfl rfl) yc23_33 rfl rfl) yc23_34 rfl rfl) yc23_35 rfl rfl) yc23_36 rfl rfl) yc23_37 rfl rfl) yc23_38 rfl rfl) yc23_39 rfl rfl) yc23_40 rfl rfl) yc23_41 rfl rfl) yc23_42 rfl rfl) yc23_43 rfl rfl) yc23_44 rfl rfl) yc23_45 rfl rfl) yc23_46 rfl rfl) yc23_47 rfl rfl) yc23_48 rfl rfl) yc23_49 rfl rfl) yc23_50 rfl rfl) yc23_51 rfl rfl) yc23_52 rfl rfl) yc23_53 rfl rfl) yc23_54 rfl rfl) yc23_55 rfl rfl) yc23_56 rfl rfl) yc23_57 rfl rfl) yc23_58 rfl rfl) yc23_59 rfl rfl) yc23_60 rfl rfl)
theorem yl23 : link 1026 true (flip 23) (read b23) yv23 ws angular23 = true :=
  linkFull yt23 yc23 (by decide +kernel)
theorem mid23 : intermediateOK angular23 = true := by decide +kernel
theorem yc120_0 : block (columnOK true (flip 120) yv23 ws angular120) 0 1 = true := by decide +kernel
theorem yc120_1 : block (columnOK true (flip 120) yv23 ws angular120) 1 1 = true := by decide +kernel
theorem yc120_2 : block (columnOK true (flip 120) yv23 ws angular120) 2 1 = true := by decide +kernel
theorem yc120_3 : block (columnOK true (flip 120) yv23 ws angular120) 3 1 = true := by decide +kernel
theorem yc120_4 : block (columnOK true (flip 120) yv23 ws angular120) 4 1 = true := by decide +kernel
theorem yc120_5 : block (columnOK true (flip 120) yv23 ws angular120) 5 1 = true := by decide +kernel
theorem yc120_6 : block (columnOK true (flip 120) yv23 ws angular120) 6 1 = true := by decide +kernel
theorem yc120_7 : block (columnOK true (flip 120) yv23 ws angular120) 7 1 = true := by decide +kernel
theorem yc120_8 : block (columnOK true (flip 120) yv23 ws angular120) 8 1 = true := by decide +kernel
theorem yc120_9 : block (columnOK true (flip 120) yv23 ws angular120) 9 1 = true := by decide +kernel
theorem yc120_10 : block (columnOK true (flip 120) yv23 ws angular120) 10 1 = true := by decide +kernel
theorem yc120_11 : block (columnOK true (flip 120) yv23 ws angular120) 11 1 = true := by decide +kernel
theorem yc120_12 : block (columnOK true (flip 120) yv23 ws angular120) 12 1 = true := by decide +kernel
theorem yc120_13 : block (columnOK true (flip 120) yv23 ws angular120) 13 1 = true := by decide +kernel
theorem yc120_14 : block (columnOK true (flip 120) yv23 ws angular120) 14 1 = true := by decide +kernel
theorem yc120_15 : block (columnOK true (flip 120) yv23 ws angular120) 15 1 = true := by decide +kernel
theorem yc120_16 : block (columnOK true (flip 120) yv23 ws angular120) 16 1 = true := by decide +kernel
theorem yc120_17 : block (columnOK true (flip 120) yv23 ws angular120) 17 1 = true := by decide +kernel
theorem yc120_18 : block (columnOK true (flip 120) yv23 ws angular120) 18 1 = true := by decide +kernel
theorem yc120_19 : block (columnOK true (flip 120) yv23 ws angular120) 19 1 = true := by decide +kernel
theorem yc120_20 : block (columnOK true (flip 120) yv23 ws angular120) 20 1 = true := by decide +kernel
theorem yc120_21 : block (columnOK true (flip 120) yv23 ws angular120) 21 1 = true := by decide +kernel
theorem yc120_22 : block (columnOK true (flip 120) yv23 ws angular120) 22 1 = true := by decide +kernel
theorem yc120_23 : block (columnOK true (flip 120) yv23 ws angular120) 23 1 = true := by decide +kernel
theorem yc120_24 : block (columnOK true (flip 120) yv23 ws angular120) 24 1 = true := by decide +kernel
theorem yc120_25 : block (columnOK true (flip 120) yv23 ws angular120) 25 1 = true := by decide +kernel
theorem yc120_26 : block (columnOK true (flip 120) yv23 ws angular120) 26 1 = true := by decide +kernel
theorem yc120_27 : block (columnOK true (flip 120) yv23 ws angular120) 27 1 = true := by decide +kernel
theorem yc120_28 : block (columnOK true (flip 120) yv23 ws angular120) 28 1 = true := by decide +kernel
theorem yc120_29 : block (columnOK true (flip 120) yv23 ws angular120) 29 1 = true := by decide +kernel
theorem yc120_30 : block (columnOK true (flip 120) yv23 ws angular120) 30 1 = true := by decide +kernel
theorem yc120_31 : block (columnOK true (flip 120) yv23 ws angular120) 31 1 = true := by decide +kernel
theorem yc120_32 : block (columnOK true (flip 120) yv23 ws angular120) 32 1 = true := by decide +kernel
theorem yc120_33 : block (columnOK true (flip 120) yv23 ws angular120) 33 1 = true := by decide +kernel
theorem yc120_34 : block (columnOK true (flip 120) yv23 ws angular120) 34 1 = true := by decide +kernel
theorem yc120_35 : block (columnOK true (flip 120) yv23 ws angular120) 35 1 = true := by decide +kernel
theorem yc120_36 : block (columnOK true (flip 120) yv23 ws angular120) 36 1 = true := by decide +kernel
theorem yc120_37 : block (columnOK true (flip 120) yv23 ws angular120) 37 1 = true := by decide +kernel
theorem yc120_38 : block (columnOK true (flip 120) yv23 ws angular120) 38 1 = true := by decide +kernel
theorem yc120_39 : block (columnOK true (flip 120) yv23 ws angular120) 39 1 = true := by decide +kernel
theorem yc120_40 : block (columnOK true (flip 120) yv23 ws angular120) 40 1 = true := by decide +kernel
theorem yc120_41 : block (columnOK true (flip 120) yv23 ws angular120) 41 1 = true := by decide +kernel
theorem yc120_42 : block (columnOK true (flip 120) yv23 ws angular120) 42 1 = true := by decide +kernel
theorem yc120_43 : block (columnOK true (flip 120) yv23 ws angular120) 43 1 = true := by decide +kernel
theorem yc120_44 : block (columnOK true (flip 120) yv23 ws angular120) 44 1 = true := by decide +kernel
theorem yc120_45 : block (columnOK true (flip 120) yv23 ws angular120) 45 1 = true := by decide +kernel
theorem yc120_46 : block (columnOK true (flip 120) yv23 ws angular120) 46 1 = true := by decide +kernel
theorem yc120_47 : block (columnOK true (flip 120) yv23 ws angular120) 47 1 = true := by decide +kernel
theorem yc120_48 : block (columnOK true (flip 120) yv23 ws angular120) 48 1 = true := by decide +kernel
theorem yc120_49 : block (columnOK true (flip 120) yv23 ws angular120) 49 1 = true := by decide +kernel
theorem yc120_50 : block (columnOK true (flip 120) yv23 ws angular120) 50 1 = true := by decide +kernel
theorem yc120_51 : block (columnOK true (flip 120) yv23 ws angular120) 51 1 = true := by decide +kernel
theorem yc120_52 : block (columnOK true (flip 120) yv23 ws angular120) 52 1 = true := by decide +kernel
theorem yc120_53 : block (columnOK true (flip 120) yv23 ws angular120) 53 1 = true := by decide +kernel
theorem yc120_54 : block (columnOK true (flip 120) yv23 ws angular120) 54 1 = true := by decide +kernel
theorem yc120_55 : block (columnOK true (flip 120) yv23 ws angular120) 55 1 = true := by decide +kernel
theorem yc120_56 : block (columnOK true (flip 120) yv23 ws angular120) 56 1 = true := by decide +kernel
theorem yc120_57 : block (columnOK true (flip 120) yv23 ws angular120) 57 1 = true := by decide +kernel
theorem yc120_58 : block (columnOK true (flip 120) yv23 ws angular120) 58 1 = true := by decide +kernel
theorem yc120_59 : block (columnOK true (flip 120) yv23 ws angular120) 59 1 = true := by decide +kernel
theorem yc120_60 : block (columnOK true (flip 120) yv23 ws angular120) 60 1 = true := by decide +kernel
theorem yc120 : every (columnOK true (flip 120) yv23 ws angular120) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc120_0 yc120_1 rfl rfl) yc120_2 rfl rfl) yc120_3 rfl rfl) yc120_4 rfl rfl) yc120_5 rfl rfl) yc120_6 rfl rfl) yc120_7 rfl rfl) yc120_8 rfl rfl) yc120_9 rfl rfl) yc120_10 rfl rfl) yc120_11 rfl rfl) yc120_12 rfl rfl) yc120_13 rfl rfl) yc120_14 rfl rfl) yc120_15 rfl rfl) yc120_16 rfl rfl) yc120_17 rfl rfl) yc120_18 rfl rfl) yc120_19 rfl rfl) yc120_20 rfl rfl) yc120_21 rfl rfl) yc120_22 rfl rfl) yc120_23 rfl rfl) yc120_24 rfl rfl) yc120_25 rfl rfl) yc120_26 rfl rfl) yc120_27 rfl rfl) yc120_28 rfl rfl) yc120_29 rfl rfl) yc120_30 rfl rfl) yc120_31 rfl rfl) yc120_32 rfl rfl) yc120_33 rfl rfl) yc120_34 rfl rfl) yc120_35 rfl rfl) yc120_36 rfl rfl) yc120_37 rfl rfl) yc120_38 rfl rfl) yc120_39 rfl rfl) yc120_40 rfl rfl) yc120_41 rfl rfl) yc120_42 rfl rfl) yc120_43 rfl rfl) yc120_44 rfl rfl) yc120_45 rfl rfl) yc120_46 rfl rfl) yc120_47 rfl rfl) yc120_48 rfl rfl) yc120_49 rfl rfl) yc120_50 rfl rfl) yc120_51 rfl rfl) yc120_52 rfl rfl) yc120_53 rfl rfl) yc120_54 rfl rfl) yc120_55 rfl rfl) yc120_56 rfl rfl) yc120_57 rfl rfl) yc120_58 rfl rfl) yc120_59 rfl rfl) yc120_60 rfl rfl)
theorem yl120 : link 1026 true (flip 120) (read b23) yv23 ws angular120 = true :=
  linkFull yt23 yc120 (by decide +kernel)
theorem mid120 : intermediateOK angular120 = true := by decide +kernel
