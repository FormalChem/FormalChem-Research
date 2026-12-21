import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a45 : Data := yReal 45
def b45 : Data := yImag 45
theorem yr45_0 : block (angChecks 45 a45 b45) 0 34 = true := angBlock_to_block 45 a45 b45 0 34 (by decide +kernel)
theorem yr45_1 : block (angChecks 45 a45 b45) 34 34 = true := angBlock_to_block 45 a45 b45 34 34 (by decide +kernel)
theorem yr45_2 : block (angChecks 45 a45 b45) 68 34 = true := angBlock_to_block 45 a45 b45 68 34 (by decide +kernel)
theorem yr45_3 : block (angChecks 45 a45 b45) 102 34 = true := angBlock_to_block 45 a45 b45 102 34 (by decide +kernel)
theorem yr45_4 : block (angChecks 45 a45 b45) 136 34 = true := angBlock_to_block 45 a45 b45 136 34 (by decide +kernel)
theorem yr45_5 : block (angChecks 45 a45 b45) 170 34 = true := angBlock_to_block 45 a45 b45 170 34 (by decide +kernel)
theorem yr45_6 : block (angChecks 45 a45 b45) 204 34 = true := angBlock_to_block 45 a45 b45 204 34 (by decide +kernel)
theorem yr45_7 : block (angChecks 45 a45 b45) 238 34 = true := angBlock_to_block 45 a45 b45 238 34 (by decide +kernel)
theorem yr45_8 : block (angChecks 45 a45 b45) 272 34 = true := angBlock_to_block 45 a45 b45 272 34 (by decide +kernel)
theorem yr45_9 : block (angChecks 45 a45 b45) 306 34 = true := angBlock_to_block 45 a45 b45 306 34 (by decide +kernel)
theorem yr45_10 : block (angChecks 45 a45 b45) 340 34 = true := angBlock_to_block 45 a45 b45 340 34 (by decide +kernel)
theorem yr45_11 : block (angChecks 45 a45 b45) 374 34 = true := angBlock_to_block 45 a45 b45 374 34 (by decide +kernel)
theorem yr45_12 : block (angChecks 45 a45 b45) 408 34 = true := angBlock_to_block 45 a45 b45 408 34 (by decide +kernel)
theorem yr45_13 : block (angChecks 45 a45 b45) 442 34 = true := angBlock_to_block 45 a45 b45 442 34 (by decide +kernel)
theorem yr45_14 : block (angChecks 45 a45 b45) 476 34 = true := angBlock_to_block 45 a45 b45 476 34 (by decide +kernel)
theorem yr45_15 : block (angChecks 45 a45 b45) 510 34 = true := angBlock_to_block 45 a45 b45 510 34 (by decide +kernel)
theorem yr45_16 : block (angChecks 45 a45 b45) 544 34 = true := angBlock_to_block 45 a45 b45 544 34 (by decide +kernel)
theorem yr45_17 : block (angChecks 45 a45 b45) 578 34 = true := angBlock_to_block 45 a45 b45 578 34 (by decide +kernel)
theorem yr45_18 : block (angChecks 45 a45 b45) 612 34 = true := angBlock_to_block 45 a45 b45 612 34 (by decide +kernel)
theorem yr45_19 : block (angChecks 45 a45 b45) 646 34 = true := angBlock_to_block 45 a45 b45 646 34 (by decide +kernel)
theorem yr45_20 : block (angChecks 45 a45 b45) 680 34 = true := angBlock_to_block 45 a45 b45 680 34 (by decide +kernel)
theorem yr45_21 : block (angChecks 45 a45 b45) 714 34 = true := angBlock_to_block 45 a45 b45 714 34 (by decide +kernel)
theorem yr45_22 : block (angChecks 45 a45 b45) 748 34 = true := angBlock_to_block 45 a45 b45 748 34 (by decide +kernel)
theorem yr45_23 : block (angChecks 45 a45 b45) 782 34 = true := angBlock_to_block 45 a45 b45 782 34 (by decide +kernel)
theorem yr45_24 : block (angChecks 45 a45 b45) 816 34 = true := angBlock_to_block 45 a45 b45 816 34 (by decide +kernel)
theorem yr45_25 : block (angChecks 45 a45 b45) 850 34 = true := angBlock_to_block 45 a45 b45 850 34 (by decide +kernel)
theorem yr45_26 : block (angChecks 45 a45 b45) 884 34 = true := angBlock_to_block 45 a45 b45 884 34 (by decide +kernel)
theorem yr45_27 : block (angChecks 45 a45 b45) 918 34 = true := angBlock_to_block 45 a45 b45 918 34 (by decide +kernel)
theorem yr45_28 : block (angChecks 45 a45 b45) 952 34 = true := angBlock_to_block 45 a45 b45 952 34 (by decide +kernel)
theorem yr45_29 : block (angChecks 45 a45 b45) 986 34 = true := angBlock_to_block 45 a45 b45 986 34 (by decide +kernel)
theorem yr45_30 : block (angChecks 45 a45 b45) 1020 6 = true := angBlock_to_block 45 a45 b45 1020 6 (by decide +kernel)
theorem yr45 : angularOK (ycell 45) (read a45) (read b45) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr45_0 yr45_1 rfl rfl) yr45_2 rfl rfl) yr45_3 rfl rfl) yr45_4 rfl rfl) yr45_5 rfl rfl) yr45_6 rfl rfl) yr45_7 rfl rfl) yr45_8 rfl rfl) yr45_9 rfl rfl) yr45_10 rfl rfl) yr45_11 rfl rfl) yr45_12 rfl rfl) yr45_13 rfl rfl) yr45_14 rfl rfl) yr45_15 rfl rfl) yr45_16 rfl rfl) yr45_17 rfl rfl) yr45_18 rfl rfl) yr45_19 rfl rfl) yr45_20 rfl rfl) yr45_21 rfl rfl) yr45_22 rfl rfl) yr45_23 rfl rfl) yr45_24 rfl rfl) yr45_25 rfl rfl) yr45_26 rfl rfl) yr45_27 rfl rfl) yr45_28 rfl rfl) yr45_29 rfl rfl) yr45_30 rfl rfl) (by decide +kernel)

def yv45 : PackedRows := yPacked 45
theorem yt45_0 : block (taylorOK (read b45) yv45) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 0 65 (by decide +kernel)
theorem yt45_1 : block (taylorOK (read b45) yv45) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 65 65 (by decide +kernel)
theorem yt45_2 : block (taylorOK (read b45) yv45) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 130 65 (by decide +kernel)
theorem yt45_3 : block (taylorOK (read b45) yv45) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 195 65 (by decide +kernel)
theorem yt45_4 : block (taylorOK (read b45) yv45) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 260 65 (by decide +kernel)
theorem yt45_5 : block (taylorOK (read b45) yv45) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 325 65 (by decide +kernel)
theorem yt45_6 : block (taylorOK (read b45) yv45) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 390 65 (by decide +kernel)
theorem yt45_7 : block (taylorOK (read b45) yv45) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 455 65 (by decide +kernel)
theorem yt45_8 : block (taylorOK (read b45) yv45) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 520 65 (by decide +kernel)
theorem yt45_9 : block (taylorOK (read b45) yv45) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 585 65 (by decide +kernel)
theorem yt45_10 : block (taylorOK (read b45) yv45) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 650 65 (by decide +kernel)
theorem yt45_11 : block (taylorOK (read b45) yv45) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 715 65 (by decide +kernel)
theorem yt45_12 : block (taylorOK (read b45) yv45) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 780 65 (by decide +kernel)
theorem yt45_13 : block (taylorOK (read b45) yv45) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 845 65 (by decide +kernel)
theorem yt45_14 : block (taylorOK (read b45) yv45) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 910 65 (by decide +kernel)
theorem yt45_15 : block (taylorOK (read b45) yv45) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b45 yv45 975 51 (by decide +kernel)
theorem yt45 : every (taylorOK (read b45) yv45) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt45_0 yt45_1 rfl rfl) yt45_2 rfl rfl) yt45_3 rfl rfl) yt45_4 rfl rfl) yt45_5 rfl rfl) yt45_6 rfl rfl) yt45_7 rfl rfl) yt45_8 rfl rfl) yt45_9 rfl rfl) yt45_10 rfl rfl) yt45_11 rfl rfl) yt45_12 rfl rfl) yt45_13 rfl rfl) yt45_14 rfl rfl) yt45_15 rfl rfl)
theorem yc45_0 : block (columnOK true (flip 45) yv45 ws angular45) 0 1 = true := by decide +kernel
theorem yc45_1 : block (columnOK true (flip 45) yv45 ws angular45) 1 1 = true := by decide +kernel
theorem yc45_2 : block (columnOK true (flip 45) yv45 ws angular45) 2 1 = true := by decide +kernel
theorem yc45_3 : block (columnOK true (flip 45) yv45 ws angular45) 3 1 = true := by decide +kernel
theorem yc45_4 : block (columnOK true (flip 45) yv45 ws angular45) 4 1 = true := by decide +kernel
theorem yc45_5 : block (columnOK true (flip 45) yv45 ws angular45) 5 1 = true := by decide +kernel
theorem yc45_6 : block (columnOK true (flip 45) yv45 ws angular45) 6 1 = true := by decide +kernel
theorem yc45_7 : block (columnOK true (flip 45) yv45 ws angular45) 7 1 = true := by decide +kernel
theorem yc45_8 : block (columnOK true (flip 45) yv45 ws angular45) 8 1 = true := by decide +kernel
theorem yc45_9 : block (columnOK true (flip 45) yv45 ws angular45) 9 1 = true := by decide +kernel
theorem yc45_10 : block (columnOK true (flip 45) yv45 ws angular45) 10 1 = true := by decide +kernel
theorem yc45_11 : block (columnOK true (flip 45) yv45 ws angular45) 11 1 = true := by decide +kernel
theorem yc45_12 : block (columnOK true (flip 45) yv45 ws angular45) 12 1 = true := by decide +kernel
theorem yc45_13 : block (columnOK true (flip 45) yv45 ws angular45) 13 1 = true := by decide +kernel
theorem yc45_14 : block (columnOK true (flip 45) yv45 ws angular45) 14 1 = true := by decide +kernel
theorem yc45_15 : block (columnOK true (flip 45) yv45 ws angular45) 15 1 = true := by decide +kernel
theorem yc45_16 : block (columnOK true (flip 45) yv45 ws angular45) 16 1 = true := by decide +kernel
theorem yc45_17 : block (columnOK true (flip 45) yv45 ws angular45) 17 1 = true := by decide +kernel
theorem yc45_18 : block (columnOK true (flip 45) yv45 ws angular45) 18 1 = true := by decide +kernel
theorem yc45_19 : block (columnOK true (flip 45) yv45 ws angular45) 19 1 = true := by decide +kernel
theorem yc45_20 : block (columnOK true (flip 45) yv45 ws angular45) 20 1 = true := by decide +kernel
theorem yc45_21 : block (columnOK true (flip 45) yv45 ws angular45) 21 1 = true := by decide +kernel
theorem yc45_22 : block (columnOK true (flip 45) yv45 ws angular45) 22 1 = true := by decide +kernel
theorem yc45_23 : block (columnOK true (flip 45) yv45 ws angular45) 23 1 = true := by decide +kernel
theorem yc45_24 : block (columnOK true (flip 45) yv45 ws angular45) 24 1 = true := by decide +kernel
theorem yc45_25 : block (columnOK true (flip 45) yv45 ws angular45) 25 1 = true := by decide +kernel
theorem yc45_26 : block (columnOK true (flip 45) yv45 ws angular45) 26 1 = true := by decide +kernel
theorem yc45_27 : block (columnOK true (flip 45) yv45 ws angular45) 27 1 = true := by decide +kernel
theorem yc45_28 : block (columnOK true (flip 45) yv45 ws angular45) 28 1 = true := by decide +kernel
theorem yc45_29 : block (columnOK true (flip 45) yv45 ws angular45) 29 1 = true := by decide +kernel
theorem yc45_30 : block (columnOK true (flip 45) yv45 ws angular45) 30 1 = true := by decide +kernel
theorem yc45_31 : block (columnOK true (flip 45) yv45 ws angular45) 31 1 = true := by decide +kernel
theorem yc45_32 : block (columnOK true (flip 45) yv45 ws angular45) 32 1 = true := by decide +kernel
theorem yc45_33 : block (columnOK true (flip 45) yv45 ws angular45) 33 1 = true := by decide +kernel
theorem yc45_34 : block (columnOK true (flip 45) yv45 ws angular45) 34 1 = true := by decide +kernel
theorem yc45_35 : block (columnOK true (flip 45) yv45 ws angular45) 35 1 = true := by decide +kernel
theorem yc45_36 : block (columnOK true (flip 45) yv45 ws angular45) 36 1 = true := by decide +kernel
theorem yc45_37 : block (columnOK true (flip 45) yv45 ws angular45) 37 1 = true := by decide +kernel
theorem yc45_38 : block (columnOK true (flip 45) yv45 ws angular45) 38 1 = true := by decide +kernel
theorem yc45_39 : block (columnOK true (flip 45) yv45 ws angular45) 39 1 = true := by decide +kernel
theorem yc45_40 : block (columnOK true (flip 45) yv45 ws angular45) 40 1 = true := by decide +kernel
theorem yc45_41 : block (columnOK true (flip 45) yv45 ws angular45) 41 1 = true := by decide +kernel
theorem yc45_42 : block (columnOK true (flip 45) yv45 ws angular45) 42 1 = true := by decide +kernel
theorem yc45_43 : block (columnOK true (flip 45) yv45 ws angular45) 43 1 = true := by decide +kernel
theorem yc45_44 : block (columnOK true (flip 45) yv45 ws angular45) 44 1 = true := by decide +kernel
theorem yc45_45 : block (columnOK true (flip 45) yv45 ws angular45) 45 1 = true := by decide +kernel
theorem yc45_46 : block (columnOK true (flip 45) yv45 ws angular45) 46 1 = true := by decide +kernel
theorem yc45_47 : block (columnOK true (flip 45) yv45 ws angular45) 47 1 = true := by decide +kernel
theorem yc45_48 : block (columnOK true (flip 45) yv45 ws angular45) 48 1 = true := by decide +kernel
theorem yc45_49 : block (columnOK true (flip 45) yv45 ws angular45) 49 1 = true := by decide +kernel
theorem yc45_50 : block (columnOK true (flip 45) yv45 ws angular45) 50 1 = true := by decide +kernel
theorem yc45_51 : block (columnOK true (flip 45) yv45 ws angular45) 51 1 = true := by decide +kernel
theorem yc45_52 : block (columnOK true (flip 45) yv45 ws angular45) 52 1 = true := by decide +kernel
theorem yc45_53 : block (columnOK true (flip 45) yv45 ws angular45) 53 1 = true := by decide +kernel
theorem yc45_54 : block (columnOK true (flip 45) yv45 ws angular45) 54 1 = true := by decide +kernel
theorem yc45_55 : block (columnOK true (flip 45) yv45 ws angular45) 55 1 = true := by decide +kernel
theorem yc45_56 : block (columnOK true (flip 45) yv45 ws angular45) 56 1 = true := by decide +kernel
theorem yc45_57 : block (columnOK true (flip 45) yv45 ws angular45) 57 1 = true := by decide +kernel
theorem yc45_58 : block (columnOK true (flip 45) yv45 ws angular45) 58 1 = true := by decide +kernel
theorem yc45_59 : block (columnOK true (flip 45) yv45 ws angular45) 59 1 = true := by decide +kernel
theorem yc45_60 : block (columnOK true (flip 45) yv45 ws angular45) 60 1 = true := by decide +kernel
theorem yc45 : every (columnOK true (flip 45) yv45 ws angular45) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc45_0 yc45_1 rfl rfl) yc45_2 rfl rfl) yc45_3 rfl rfl) yc45_4 rfl rfl) yc45_5 rfl rfl) yc45_6 rfl rfl) yc45_7 rfl rfl) yc45_8 rfl rfl) yc45_9 rfl rfl) yc45_10 rfl rfl) yc45_11 rfl rfl) yc45_12 rfl rfl) yc45_13 rfl rfl) yc45_14 rfl rfl) yc45_15 rfl rfl) yc45_16 rfl rfl) yc45_17 rfl rfl) yc45_18 rfl rfl) yc45_19 rfl rfl) yc45_20 rfl rfl) yc45_21 rfl rfl) yc45_22 rfl rfl) yc45_23 rfl rfl) yc45_24 rfl rfl) yc45_25 rfl rfl) yc45_26 rfl rfl) yc45_27 rfl rfl) yc45_28 rfl rfl) yc45_29 rfl rfl) yc45_30 rfl rfl) yc45_31 rfl rfl) yc45_32 rfl rfl) yc45_33 rfl rfl) yc45_34 rfl rfl) yc45_35 rfl rfl) yc45_36 rfl rfl) yc45_37 rfl rfl) yc45_38 rfl rfl) yc45_39 rfl rfl) yc45_40 rfl rfl) yc45_41 rfl rfl) yc45_42 rfl rfl) yc45_43 rfl rfl) yc45_44 rfl rfl) yc45_45 rfl rfl) yc45_46 rfl rfl) yc45_47 rfl rfl) yc45_48 rfl rfl) yc45_49 rfl rfl) yc45_50 rfl rfl) yc45_51 rfl rfl) yc45_52 rfl rfl) yc45_53 rfl rfl) yc45_54 rfl rfl) yc45_55 rfl rfl) yc45_56 rfl rfl) yc45_57 rfl rfl) yc45_58 rfl rfl) yc45_59 rfl rfl) yc45_60 rfl rfl)
theorem yl45 : link 1026 true (flip 45) (read b45) yv45 ws angular45 = true :=
  linkFull yt45 yc45 (by decide +kernel)
theorem mid45 : intermediateOK angular45 = true := by decide +kernel
theorem yc142_0 : block (columnOK true (flip 142) yv45 ws angular142) 0 1 = true := by decide +kernel
theorem yc142_1 : block (columnOK true (flip 142) yv45 ws angular142) 1 1 = true := by decide +kernel
theorem yc142_2 : block (columnOK true (flip 142) yv45 ws angular142) 2 1 = true := by decide +kernel
theorem yc142_3 : block (columnOK true (flip 142) yv45 ws angular142) 3 1 = true := by decide +kernel
theorem yc142_4 : block (columnOK true (flip 142) yv45 ws angular142) 4 1 = true := by decide +kernel
theorem yc142_5 : block (columnOK true (flip 142) yv45 ws angular142) 5 1 = true := by decide +kernel
theorem yc142_6 : block (columnOK true (flip 142) yv45 ws angular142) 6 1 = true := by decide +kernel
theorem yc142_7 : block (columnOK true (flip 142) yv45 ws angular142) 7 1 = true := by decide +kernel
theorem yc142_8 : block (columnOK true (flip 142) yv45 ws angular142) 8 1 = true := by decide +kernel
theorem yc142_9 : block (columnOK true (flip 142) yv45 ws angular142) 9 1 = true := by decide +kernel
theorem yc142_10 : block (columnOK true (flip 142) yv45 ws angular142) 10 1 = true := by decide +kernel
theorem yc142_11 : block (columnOK true (flip 142) yv45 ws angular142) 11 1 = true := by decide +kernel
theorem yc142_12 : block (columnOK true (flip 142) yv45 ws angular142) 12 1 = true := by decide +kernel
theorem yc142_13 : block (columnOK true (flip 142) yv45 ws angular142) 13 1 = true := by decide +kernel
theorem yc142_14 : block (columnOK true (flip 142) yv45 ws angular142) 14 1 = true := by decide +kernel
theorem yc142_15 : block (columnOK true (flip 142) yv45 ws angular142) 15 1 = true := by decide +kernel
theorem yc142_16 : block (columnOK true (flip 142) yv45 ws angular142) 16 1 = true := by decide +kernel
theorem yc142_17 : block (columnOK true (flip 142) yv45 ws angular142) 17 1 = true := by decide +kernel
theorem yc142_18 : block (columnOK true (flip 142) yv45 ws angular142) 18 1 = true := by decide +kernel
theorem yc142_19 : block (columnOK true (flip 142) yv45 ws angular142) 19 1 = true := by decide +kernel
theorem yc142_20 : block (columnOK true (flip 142) yv45 ws angular142) 20 1 = true := by decide +kernel
theorem yc142_21 : block (columnOK true (flip 142) yv45 ws angular142) 21 1 = true := by decide +kernel
theorem yc142_22 : block (columnOK true (flip 142) yv45 ws angular142) 22 1 = true := by decide +kernel
theorem yc142_23 : block (columnOK true (flip 142) yv45 ws angular142) 23 1 = true := by decide +kernel
theorem yc142_24 : block (columnOK true (flip 142) yv45 ws angular142) 24 1 = true := by decide +kernel
theorem yc142_25 : block (columnOK true (flip 142) yv45 ws angular142) 25 1 = true := by decide +kernel
theorem yc142_26 : block (columnOK true (flip 142) yv45 ws angular142) 26 1 = true := by decide +kernel
theorem yc142_27 : block (columnOK true (flip 142) yv45 ws angular142) 27 1 = true := by decide +kernel
theorem yc142_28 : block (columnOK true (flip 142) yv45 ws angular142) 28 1 = true := by decide +kernel
theorem yc142_29 : block (columnOK true (flip 142) yv45 ws angular142) 29 1 = true := by decide +kernel
theorem yc142_30 : block (columnOK true (flip 142) yv45 ws angular142) 30 1 = true := by decide +kernel
theorem yc142_31 : block (columnOK true (flip 142) yv45 ws angular142) 31 1 = true := by decide +kernel
theorem yc142_32 : block (columnOK true (flip 142) yv45 ws angular142) 32 1 = true := by decide +kernel
theorem yc142_33 : block (columnOK true (flip 142) yv45 ws angular142) 33 1 = true := by decide +kernel
theorem yc142_34 : block (columnOK true (flip 142) yv45 ws angular142) 34 1 = true := by decide +kernel
theorem yc142_35 : block (columnOK true (flip 142) yv45 ws angular142) 35 1 = true := by decide +kernel
theorem yc142_36 : block (columnOK true (flip 142) yv45 ws angular142) 36 1 = true := by decide +kernel
theorem yc142_37 : block (columnOK true (flip 142) yv45 ws angular142) 37 1 = true := by decide +kernel
theorem yc142_38 : block (columnOK true (flip 142) yv45 ws angular142) 38 1 = true := by decide +kernel
theorem yc142_39 : block (columnOK true (flip 142) yv45 ws angular142) 39 1 = true := by decide +kernel
theorem yc142_40 : block (columnOK true (flip 142) yv45 ws angular142) 40 1 = true := by decide +kernel
theorem yc142_41 : block (columnOK true (flip 142) yv45 ws angular142) 41 1 = true := by decide +kernel
theorem yc142_42 : block (columnOK true (flip 142) yv45 ws angular142) 42 1 = true := by decide +kernel
theorem yc142_43 : block (columnOK true (flip 142) yv45 ws angular142) 43 1 = true := by decide +kernel
theorem yc142_44 : block (columnOK true (flip 142) yv45 ws angular142) 44 1 = true := by decide +kernel
theorem yc142_45 : block (columnOK true (flip 142) yv45 ws angular142) 45 1 = true := by decide +kernel
theorem yc142_46 : block (columnOK true (flip 142) yv45 ws angular142) 46 1 = true := by decide +kernel
theorem yc142_47 : block (columnOK true (flip 142) yv45 ws angular142) 47 1 = true := by decide +kernel
theorem yc142_48 : block (columnOK true (flip 142) yv45 ws angular142) 48 1 = true := by decide +kernel
theorem yc142_49 : block (columnOK true (flip 142) yv45 ws angular142) 49 1 = true := by decide +kernel
theorem yc142_50 : block (columnOK true (flip 142) yv45 ws angular142) 50 1 = true := by decide +kernel
theorem yc142_51 : block (columnOK true (flip 142) yv45 ws angular142) 51 1 = true := by decide +kernel
theorem yc142_52 : block (columnOK true (flip 142) yv45 ws angular142) 52 1 = true := by decide +kernel
theorem yc142_53 : block (columnOK true (flip 142) yv45 ws angular142) 53 1 = true := by decide +kernel
theorem yc142_54 : block (columnOK true (flip 142) yv45 ws angular142) 54 1 = true := by decide +kernel
theorem yc142_55 : block (columnOK true (flip 142) yv45 ws angular142) 55 1 = true := by decide +kernel
theorem yc142_56 : block (columnOK true (flip 142) yv45 ws angular142) 56 1 = true := by decide +kernel
theorem yc142_57 : block (columnOK true (flip 142) yv45 ws angular142) 57 1 = true := by decide +kernel
theorem yc142_58 : block (columnOK true (flip 142) yv45 ws angular142) 58 1 = true := by decide +kernel
theorem yc142_59 : block (columnOK true (flip 142) yv45 ws angular142) 59 1 = true := by decide +kernel
theorem yc142_60 : block (columnOK true (flip 142) yv45 ws angular142) 60 1 = true := by decide +kernel
theorem yc142 : every (columnOK true (flip 142) yv45 ws angular142) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc142_0 yc142_1 rfl rfl) yc142_2 rfl rfl) yc142_3 rfl rfl) yc142_4 rfl rfl) yc142_5 rfl rfl) yc142_6 rfl rfl) yc142_7 rfl rfl) yc142_8 rfl rfl) yc142_9 rfl rfl) yc142_10 rfl rfl) yc142_11 rfl rfl) yc142_12 rfl rfl) yc142_13 rfl rfl) yc142_14 rfl rfl) yc142_15 rfl rfl) yc142_16 rfl rfl) yc142_17 rfl rfl) yc142_18 rfl rfl) yc142_19 rfl rfl) yc142_20 rfl rfl) yc142_21 rfl rfl) yc142_22 rfl rfl) yc142_23 rfl rfl) yc142_24 rfl rfl) yc142_25 rfl rfl) yc142_26 rfl rfl) yc142_27 rfl rfl) yc142_28 rfl rfl) yc142_29 rfl rfl) yc142_30 rfl rfl) yc142_31 rfl rfl) yc142_32 rfl rfl) yc142_33 rfl rfl) yc142_34 rfl rfl) yc142_35 rfl rfl) yc142_36 rfl rfl) yc142_37 rfl rfl) yc142_38 rfl rfl) yc142_39 rfl rfl) yc142_40 rfl rfl) yc142_41 rfl rfl) yc142_42 rfl rfl) yc142_43 rfl rfl) yc142_44 rfl rfl) yc142_45 rfl rfl) yc142_46 rfl rfl) yc142_47 rfl rfl) yc142_48 rfl rfl) yc142_49 rfl rfl) yc142_50 rfl rfl) yc142_51 rfl rfl) yc142_52 rfl rfl) yc142_53 rfl rfl) yc142_54 rfl rfl) yc142_55 rfl rfl) yc142_56 rfl rfl) yc142_57 rfl rfl) yc142_58 rfl rfl) yc142_59 rfl rfl) yc142_60 rfl rfl)
theorem yl142 : link 1026 true (flip 142) (read b45) yv45 ws angular142 = true :=
  linkFull yt45 yc142 (by decide +kernel)
theorem mid142 : intermediateOK angular142 = true := by decide +kernel
