import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a17 : Data := yReal 17
def b17 : Data := yImag 17
theorem yr17_0 : block (angChecks 17 a17 b17) 0 34 = true := angBlock_to_block 17 a17 b17 0 34 (by decide +kernel)
theorem yr17_1 : block (angChecks 17 a17 b17) 34 34 = true := angBlock_to_block 17 a17 b17 34 34 (by decide +kernel)
theorem yr17_2 : block (angChecks 17 a17 b17) 68 34 = true := angBlock_to_block 17 a17 b17 68 34 (by decide +kernel)
theorem yr17_3 : block (angChecks 17 a17 b17) 102 34 = true := angBlock_to_block 17 a17 b17 102 34 (by decide +kernel)
theorem yr17_4 : block (angChecks 17 a17 b17) 136 34 = true := angBlock_to_block 17 a17 b17 136 34 (by decide +kernel)
theorem yr17_5 : block (angChecks 17 a17 b17) 170 34 = true := angBlock_to_block 17 a17 b17 170 34 (by decide +kernel)
theorem yr17_6 : block (angChecks 17 a17 b17) 204 34 = true := angBlock_to_block 17 a17 b17 204 34 (by decide +kernel)
theorem yr17_7 : block (angChecks 17 a17 b17) 238 34 = true := angBlock_to_block 17 a17 b17 238 34 (by decide +kernel)
theorem yr17_8 : block (angChecks 17 a17 b17) 272 34 = true := angBlock_to_block 17 a17 b17 272 34 (by decide +kernel)
theorem yr17_9 : block (angChecks 17 a17 b17) 306 34 = true := angBlock_to_block 17 a17 b17 306 34 (by decide +kernel)
theorem yr17_10 : block (angChecks 17 a17 b17) 340 34 = true := angBlock_to_block 17 a17 b17 340 34 (by decide +kernel)
theorem yr17_11 : block (angChecks 17 a17 b17) 374 34 = true := angBlock_to_block 17 a17 b17 374 34 (by decide +kernel)
theorem yr17_12 : block (angChecks 17 a17 b17) 408 34 = true := angBlock_to_block 17 a17 b17 408 34 (by decide +kernel)
theorem yr17_13 : block (angChecks 17 a17 b17) 442 34 = true := angBlock_to_block 17 a17 b17 442 34 (by decide +kernel)
theorem yr17_14 : block (angChecks 17 a17 b17) 476 34 = true := angBlock_to_block 17 a17 b17 476 34 (by decide +kernel)
theorem yr17_15 : block (angChecks 17 a17 b17) 510 34 = true := angBlock_to_block 17 a17 b17 510 34 (by decide +kernel)
theorem yr17_16 : block (angChecks 17 a17 b17) 544 34 = true := angBlock_to_block 17 a17 b17 544 34 (by decide +kernel)
theorem yr17_17 : block (angChecks 17 a17 b17) 578 34 = true := angBlock_to_block 17 a17 b17 578 34 (by decide +kernel)
theorem yr17_18 : block (angChecks 17 a17 b17) 612 34 = true := angBlock_to_block 17 a17 b17 612 34 (by decide +kernel)
theorem yr17_19 : block (angChecks 17 a17 b17) 646 34 = true := angBlock_to_block 17 a17 b17 646 34 (by decide +kernel)
theorem yr17_20 : block (angChecks 17 a17 b17) 680 34 = true := angBlock_to_block 17 a17 b17 680 34 (by decide +kernel)
theorem yr17_21 : block (angChecks 17 a17 b17) 714 34 = true := angBlock_to_block 17 a17 b17 714 34 (by decide +kernel)
theorem yr17_22 : block (angChecks 17 a17 b17) 748 34 = true := angBlock_to_block 17 a17 b17 748 34 (by decide +kernel)
theorem yr17_23 : block (angChecks 17 a17 b17) 782 34 = true := angBlock_to_block 17 a17 b17 782 34 (by decide +kernel)
theorem yr17_24 : block (angChecks 17 a17 b17) 816 34 = true := angBlock_to_block 17 a17 b17 816 34 (by decide +kernel)
theorem yr17_25 : block (angChecks 17 a17 b17) 850 34 = true := angBlock_to_block 17 a17 b17 850 34 (by decide +kernel)
theorem yr17_26 : block (angChecks 17 a17 b17) 884 34 = true := angBlock_to_block 17 a17 b17 884 34 (by decide +kernel)
theorem yr17_27 : block (angChecks 17 a17 b17) 918 34 = true := angBlock_to_block 17 a17 b17 918 34 (by decide +kernel)
theorem yr17_28 : block (angChecks 17 a17 b17) 952 34 = true := angBlock_to_block 17 a17 b17 952 34 (by decide +kernel)
theorem yr17_29 : block (angChecks 17 a17 b17) 986 34 = true := angBlock_to_block 17 a17 b17 986 34 (by decide +kernel)
theorem yr17_30 : block (angChecks 17 a17 b17) 1020 6 = true := angBlock_to_block 17 a17 b17 1020 6 (by decide +kernel)
theorem yr17 : angularOK (ycell 17) (read a17) (read b17) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr17_0 yr17_1 rfl rfl) yr17_2 rfl rfl) yr17_3 rfl rfl) yr17_4 rfl rfl) yr17_5 rfl rfl) yr17_6 rfl rfl) yr17_7 rfl rfl) yr17_8 rfl rfl) yr17_9 rfl rfl) yr17_10 rfl rfl) yr17_11 rfl rfl) yr17_12 rfl rfl) yr17_13 rfl rfl) yr17_14 rfl rfl) yr17_15 rfl rfl) yr17_16 rfl rfl) yr17_17 rfl rfl) yr17_18 rfl rfl) yr17_19 rfl rfl) yr17_20 rfl rfl) yr17_21 rfl rfl) yr17_22 rfl rfl) yr17_23 rfl rfl) yr17_24 rfl rfl) yr17_25 rfl rfl) yr17_26 rfl rfl) yr17_27 rfl rfl) yr17_28 rfl rfl) yr17_29 rfl rfl) yr17_30 rfl rfl) (by decide +kernel)

def yv17 : PackedRows := yPacked 17
theorem yt17_0 : block (taylorOK (read b17) yv17) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 0 65 (by decide +kernel)
theorem yt17_1 : block (taylorOK (read b17) yv17) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 65 65 (by decide +kernel)
theorem yt17_2 : block (taylorOK (read b17) yv17) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 130 65 (by decide +kernel)
theorem yt17_3 : block (taylorOK (read b17) yv17) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 195 65 (by decide +kernel)
theorem yt17_4 : block (taylorOK (read b17) yv17) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 260 65 (by decide +kernel)
theorem yt17_5 : block (taylorOK (read b17) yv17) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 325 65 (by decide +kernel)
theorem yt17_6 : block (taylorOK (read b17) yv17) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 390 65 (by decide +kernel)
theorem yt17_7 : block (taylorOK (read b17) yv17) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 455 65 (by decide +kernel)
theorem yt17_8 : block (taylorOK (read b17) yv17) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 520 65 (by decide +kernel)
theorem yt17_9 : block (taylorOK (read b17) yv17) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 585 65 (by decide +kernel)
theorem yt17_10 : block (taylorOK (read b17) yv17) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 650 65 (by decide +kernel)
theorem yt17_11 : block (taylorOK (read b17) yv17) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 715 65 (by decide +kernel)
theorem yt17_12 : block (taylorOK (read b17) yv17) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 780 65 (by decide +kernel)
theorem yt17_13 : block (taylorOK (read b17) yv17) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 845 65 (by decide +kernel)
theorem yt17_14 : block (taylorOK (read b17) yv17) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 910 65 (by decide +kernel)
theorem yt17_15 : block (taylorOK (read b17) yv17) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b17 yv17 975 51 (by decide +kernel)
theorem yt17 : every (taylorOK (read b17) yv17) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt17_0 yt17_1 rfl rfl) yt17_2 rfl rfl) yt17_3 rfl rfl) yt17_4 rfl rfl) yt17_5 rfl rfl) yt17_6 rfl rfl) yt17_7 rfl rfl) yt17_8 rfl rfl) yt17_9 rfl rfl) yt17_10 rfl rfl) yt17_11 rfl rfl) yt17_12 rfl rfl) yt17_13 rfl rfl) yt17_14 rfl rfl) yt17_15 rfl rfl)
theorem yc17_0 : block (columnOK true (flip 17) yv17 ws angular17) 0 1 = true := by decide +kernel
theorem yc17_1 : block (columnOK true (flip 17) yv17 ws angular17) 1 1 = true := by decide +kernel
theorem yc17_2 : block (columnOK true (flip 17) yv17 ws angular17) 2 1 = true := by decide +kernel
theorem yc17_3 : block (columnOK true (flip 17) yv17 ws angular17) 3 1 = true := by decide +kernel
theorem yc17_4 : block (columnOK true (flip 17) yv17 ws angular17) 4 1 = true := by decide +kernel
theorem yc17_5 : block (columnOK true (flip 17) yv17 ws angular17) 5 1 = true := by decide +kernel
theorem yc17_6 : block (columnOK true (flip 17) yv17 ws angular17) 6 1 = true := by decide +kernel
theorem yc17_7 : block (columnOK true (flip 17) yv17 ws angular17) 7 1 = true := by decide +kernel
theorem yc17_8 : block (columnOK true (flip 17) yv17 ws angular17) 8 1 = true := by decide +kernel
theorem yc17_9 : block (columnOK true (flip 17) yv17 ws angular17) 9 1 = true := by decide +kernel
theorem yc17_10 : block (columnOK true (flip 17) yv17 ws angular17) 10 1 = true := by decide +kernel
theorem yc17_11 : block (columnOK true (flip 17) yv17 ws angular17) 11 1 = true := by decide +kernel
theorem yc17_12 : block (columnOK true (flip 17) yv17 ws angular17) 12 1 = true := by decide +kernel
theorem yc17_13 : block (columnOK true (flip 17) yv17 ws angular17) 13 1 = true := by decide +kernel
theorem yc17_14 : block (columnOK true (flip 17) yv17 ws angular17) 14 1 = true := by decide +kernel
theorem yc17_15 : block (columnOK true (flip 17) yv17 ws angular17) 15 1 = true := by decide +kernel
theorem yc17_16 : block (columnOK true (flip 17) yv17 ws angular17) 16 1 = true := by decide +kernel
theorem yc17_17 : block (columnOK true (flip 17) yv17 ws angular17) 17 1 = true := by decide +kernel
theorem yc17_18 : block (columnOK true (flip 17) yv17 ws angular17) 18 1 = true := by decide +kernel
theorem yc17_19 : block (columnOK true (flip 17) yv17 ws angular17) 19 1 = true := by decide +kernel
theorem yc17_20 : block (columnOK true (flip 17) yv17 ws angular17) 20 1 = true := by decide +kernel
theorem yc17_21 : block (columnOK true (flip 17) yv17 ws angular17) 21 1 = true := by decide +kernel
theorem yc17_22 : block (columnOK true (flip 17) yv17 ws angular17) 22 1 = true := by decide +kernel
theorem yc17_23 : block (columnOK true (flip 17) yv17 ws angular17) 23 1 = true := by decide +kernel
theorem yc17_24 : block (columnOK true (flip 17) yv17 ws angular17) 24 1 = true := by decide +kernel
theorem yc17_25 : block (columnOK true (flip 17) yv17 ws angular17) 25 1 = true := by decide +kernel
theorem yc17_26 : block (columnOK true (flip 17) yv17 ws angular17) 26 1 = true := by decide +kernel
theorem yc17_27 : block (columnOK true (flip 17) yv17 ws angular17) 27 1 = true := by decide +kernel
theorem yc17_28 : block (columnOK true (flip 17) yv17 ws angular17) 28 1 = true := by decide +kernel
theorem yc17_29 : block (columnOK true (flip 17) yv17 ws angular17) 29 1 = true := by decide +kernel
theorem yc17_30 : block (columnOK true (flip 17) yv17 ws angular17) 30 1 = true := by decide +kernel
theorem yc17_31 : block (columnOK true (flip 17) yv17 ws angular17) 31 1 = true := by decide +kernel
theorem yc17_32 : block (columnOK true (flip 17) yv17 ws angular17) 32 1 = true := by decide +kernel
theorem yc17_33 : block (columnOK true (flip 17) yv17 ws angular17) 33 1 = true := by decide +kernel
theorem yc17_34 : block (columnOK true (flip 17) yv17 ws angular17) 34 1 = true := by decide +kernel
theorem yc17_35 : block (columnOK true (flip 17) yv17 ws angular17) 35 1 = true := by decide +kernel
theorem yc17_36 : block (columnOK true (flip 17) yv17 ws angular17) 36 1 = true := by decide +kernel
theorem yc17_37 : block (columnOK true (flip 17) yv17 ws angular17) 37 1 = true := by decide +kernel
theorem yc17_38 : block (columnOK true (flip 17) yv17 ws angular17) 38 1 = true := by decide +kernel
theorem yc17_39 : block (columnOK true (flip 17) yv17 ws angular17) 39 1 = true := by decide +kernel
theorem yc17_40 : block (columnOK true (flip 17) yv17 ws angular17) 40 1 = true := by decide +kernel
theorem yc17_41 : block (columnOK true (flip 17) yv17 ws angular17) 41 1 = true := by decide +kernel
theorem yc17_42 : block (columnOK true (flip 17) yv17 ws angular17) 42 1 = true := by decide +kernel
theorem yc17_43 : block (columnOK true (flip 17) yv17 ws angular17) 43 1 = true := by decide +kernel
theorem yc17_44 : block (columnOK true (flip 17) yv17 ws angular17) 44 1 = true := by decide +kernel
theorem yc17_45 : block (columnOK true (flip 17) yv17 ws angular17) 45 1 = true := by decide +kernel
theorem yc17_46 : block (columnOK true (flip 17) yv17 ws angular17) 46 1 = true := by decide +kernel
theorem yc17_47 : block (columnOK true (flip 17) yv17 ws angular17) 47 1 = true := by decide +kernel
theorem yc17_48 : block (columnOK true (flip 17) yv17 ws angular17) 48 1 = true := by decide +kernel
theorem yc17_49 : block (columnOK true (flip 17) yv17 ws angular17) 49 1 = true := by decide +kernel
theorem yc17_50 : block (columnOK true (flip 17) yv17 ws angular17) 50 1 = true := by decide +kernel
theorem yc17_51 : block (columnOK true (flip 17) yv17 ws angular17) 51 1 = true := by decide +kernel
theorem yc17_52 : block (columnOK true (flip 17) yv17 ws angular17) 52 1 = true := by decide +kernel
theorem yc17_53 : block (columnOK true (flip 17) yv17 ws angular17) 53 1 = true := by decide +kernel
theorem yc17_54 : block (columnOK true (flip 17) yv17 ws angular17) 54 1 = true := by decide +kernel
theorem yc17_55 : block (columnOK true (flip 17) yv17 ws angular17) 55 1 = true := by decide +kernel
theorem yc17_56 : block (columnOK true (flip 17) yv17 ws angular17) 56 1 = true := by decide +kernel
theorem yc17_57 : block (columnOK true (flip 17) yv17 ws angular17) 57 1 = true := by decide +kernel
theorem yc17_58 : block (columnOK true (flip 17) yv17 ws angular17) 58 1 = true := by decide +kernel
theorem yc17_59 : block (columnOK true (flip 17) yv17 ws angular17) 59 1 = true := by decide +kernel
theorem yc17_60 : block (columnOK true (flip 17) yv17 ws angular17) 60 1 = true := by decide +kernel
theorem yc17 : every (columnOK true (flip 17) yv17 ws angular17) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc17_0 yc17_1 rfl rfl) yc17_2 rfl rfl) yc17_3 rfl rfl) yc17_4 rfl rfl) yc17_5 rfl rfl) yc17_6 rfl rfl) yc17_7 rfl rfl) yc17_8 rfl rfl) yc17_9 rfl rfl) yc17_10 rfl rfl) yc17_11 rfl rfl) yc17_12 rfl rfl) yc17_13 rfl rfl) yc17_14 rfl rfl) yc17_15 rfl rfl) yc17_16 rfl rfl) yc17_17 rfl rfl) yc17_18 rfl rfl) yc17_19 rfl rfl) yc17_20 rfl rfl) yc17_21 rfl rfl) yc17_22 rfl rfl) yc17_23 rfl rfl) yc17_24 rfl rfl) yc17_25 rfl rfl) yc17_26 rfl rfl) yc17_27 rfl rfl) yc17_28 rfl rfl) yc17_29 rfl rfl) yc17_30 rfl rfl) yc17_31 rfl rfl) yc17_32 rfl rfl) yc17_33 rfl rfl) yc17_34 rfl rfl) yc17_35 rfl rfl) yc17_36 rfl rfl) yc17_37 rfl rfl) yc17_38 rfl rfl) yc17_39 rfl rfl) yc17_40 rfl rfl) yc17_41 rfl rfl) yc17_42 rfl rfl) yc17_43 rfl rfl) yc17_44 rfl rfl) yc17_45 rfl rfl) yc17_46 rfl rfl) yc17_47 rfl rfl) yc17_48 rfl rfl) yc17_49 rfl rfl) yc17_50 rfl rfl) yc17_51 rfl rfl) yc17_52 rfl rfl) yc17_53 rfl rfl) yc17_54 rfl rfl) yc17_55 rfl rfl) yc17_56 rfl rfl) yc17_57 rfl rfl) yc17_58 rfl rfl) yc17_59 rfl rfl) yc17_60 rfl rfl)
theorem yl17 : link 1026 true (flip 17) (read b17) yv17 ws angular17 = true :=
  linkFull yt17 yc17 (by decide +kernel)
theorem mid17 : intermediateOK angular17 = true := by decide +kernel
theorem yc114_0 : block (columnOK true (flip 114) yv17 ws angular114) 0 1 = true := by decide +kernel
theorem yc114_1 : block (columnOK true (flip 114) yv17 ws angular114) 1 1 = true := by decide +kernel
theorem yc114_2 : block (columnOK true (flip 114) yv17 ws angular114) 2 1 = true := by decide +kernel
theorem yc114_3 : block (columnOK true (flip 114) yv17 ws angular114) 3 1 = true := by decide +kernel
theorem yc114_4 : block (columnOK true (flip 114) yv17 ws angular114) 4 1 = true := by decide +kernel
theorem yc114_5 : block (columnOK true (flip 114) yv17 ws angular114) 5 1 = true := by decide +kernel
theorem yc114_6 : block (columnOK true (flip 114) yv17 ws angular114) 6 1 = true := by decide +kernel
theorem yc114_7 : block (columnOK true (flip 114) yv17 ws angular114) 7 1 = true := by decide +kernel
theorem yc114_8 : block (columnOK true (flip 114) yv17 ws angular114) 8 1 = true := by decide +kernel
theorem yc114_9 : block (columnOK true (flip 114) yv17 ws angular114) 9 1 = true := by decide +kernel
theorem yc114_10 : block (columnOK true (flip 114) yv17 ws angular114) 10 1 = true := by decide +kernel
theorem yc114_11 : block (columnOK true (flip 114) yv17 ws angular114) 11 1 = true := by decide +kernel
theorem yc114_12 : block (columnOK true (flip 114) yv17 ws angular114) 12 1 = true := by decide +kernel
theorem yc114_13 : block (columnOK true (flip 114) yv17 ws angular114) 13 1 = true := by decide +kernel
theorem yc114_14 : block (columnOK true (flip 114) yv17 ws angular114) 14 1 = true := by decide +kernel
theorem yc114_15 : block (columnOK true (flip 114) yv17 ws angular114) 15 1 = true := by decide +kernel
theorem yc114_16 : block (columnOK true (flip 114) yv17 ws angular114) 16 1 = true := by decide +kernel
theorem yc114_17 : block (columnOK true (flip 114) yv17 ws angular114) 17 1 = true := by decide +kernel
theorem yc114_18 : block (columnOK true (flip 114) yv17 ws angular114) 18 1 = true := by decide +kernel
theorem yc114_19 : block (columnOK true (flip 114) yv17 ws angular114) 19 1 = true := by decide +kernel
theorem yc114_20 : block (columnOK true (flip 114) yv17 ws angular114) 20 1 = true := by decide +kernel
theorem yc114_21 : block (columnOK true (flip 114) yv17 ws angular114) 21 1 = true := by decide +kernel
theorem yc114_22 : block (columnOK true (flip 114) yv17 ws angular114) 22 1 = true := by decide +kernel
theorem yc114_23 : block (columnOK true (flip 114) yv17 ws angular114) 23 1 = true := by decide +kernel
theorem yc114_24 : block (columnOK true (flip 114) yv17 ws angular114) 24 1 = true := by decide +kernel
theorem yc114_25 : block (columnOK true (flip 114) yv17 ws angular114) 25 1 = true := by decide +kernel
theorem yc114_26 : block (columnOK true (flip 114) yv17 ws angular114) 26 1 = true := by decide +kernel
theorem yc114_27 : block (columnOK true (flip 114) yv17 ws angular114) 27 1 = true := by decide +kernel
theorem yc114_28 : block (columnOK true (flip 114) yv17 ws angular114) 28 1 = true := by decide +kernel
theorem yc114_29 : block (columnOK true (flip 114) yv17 ws angular114) 29 1 = true := by decide +kernel
theorem yc114_30 : block (columnOK true (flip 114) yv17 ws angular114) 30 1 = true := by decide +kernel
theorem yc114_31 : block (columnOK true (flip 114) yv17 ws angular114) 31 1 = true := by decide +kernel
theorem yc114_32 : block (columnOK true (flip 114) yv17 ws angular114) 32 1 = true := by decide +kernel
theorem yc114_33 : block (columnOK true (flip 114) yv17 ws angular114) 33 1 = true := by decide +kernel
theorem yc114_34 : block (columnOK true (flip 114) yv17 ws angular114) 34 1 = true := by decide +kernel
theorem yc114_35 : block (columnOK true (flip 114) yv17 ws angular114) 35 1 = true := by decide +kernel
theorem yc114_36 : block (columnOK true (flip 114) yv17 ws angular114) 36 1 = true := by decide +kernel
theorem yc114_37 : block (columnOK true (flip 114) yv17 ws angular114) 37 1 = true := by decide +kernel
theorem yc114_38 : block (columnOK true (flip 114) yv17 ws angular114) 38 1 = true := by decide +kernel
theorem yc114_39 : block (columnOK true (flip 114) yv17 ws angular114) 39 1 = true := by decide +kernel
theorem yc114_40 : block (columnOK true (flip 114) yv17 ws angular114) 40 1 = true := by decide +kernel
theorem yc114_41 : block (columnOK true (flip 114) yv17 ws angular114) 41 1 = true := by decide +kernel
theorem yc114_42 : block (columnOK true (flip 114) yv17 ws angular114) 42 1 = true := by decide +kernel
theorem yc114_43 : block (columnOK true (flip 114) yv17 ws angular114) 43 1 = true := by decide +kernel
theorem yc114_44 : block (columnOK true (flip 114) yv17 ws angular114) 44 1 = true := by decide +kernel
theorem yc114_45 : block (columnOK true (flip 114) yv17 ws angular114) 45 1 = true := by decide +kernel
theorem yc114_46 : block (columnOK true (flip 114) yv17 ws angular114) 46 1 = true := by decide +kernel
theorem yc114_47 : block (columnOK true (flip 114) yv17 ws angular114) 47 1 = true := by decide +kernel
theorem yc114_48 : block (columnOK true (flip 114) yv17 ws angular114) 48 1 = true := by decide +kernel
theorem yc114_49 : block (columnOK true (flip 114) yv17 ws angular114) 49 1 = true := by decide +kernel
theorem yc114_50 : block (columnOK true (flip 114) yv17 ws angular114) 50 1 = true := by decide +kernel
theorem yc114_51 : block (columnOK true (flip 114) yv17 ws angular114) 51 1 = true := by decide +kernel
theorem yc114_52 : block (columnOK true (flip 114) yv17 ws angular114) 52 1 = true := by decide +kernel
theorem yc114_53 : block (columnOK true (flip 114) yv17 ws angular114) 53 1 = true := by decide +kernel
theorem yc114_54 : block (columnOK true (flip 114) yv17 ws angular114) 54 1 = true := by decide +kernel
theorem yc114_55 : block (columnOK true (flip 114) yv17 ws angular114) 55 1 = true := by decide +kernel
theorem yc114_56 : block (columnOK true (flip 114) yv17 ws angular114) 56 1 = true := by decide +kernel
theorem yc114_57 : block (columnOK true (flip 114) yv17 ws angular114) 57 1 = true := by decide +kernel
theorem yc114_58 : block (columnOK true (flip 114) yv17 ws angular114) 58 1 = true := by decide +kernel
theorem yc114_59 : block (columnOK true (flip 114) yv17 ws angular114) 59 1 = true := by decide +kernel
theorem yc114_60 : block (columnOK true (flip 114) yv17 ws angular114) 60 1 = true := by decide +kernel
theorem yc114 : every (columnOK true (flip 114) yv17 ws angular114) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc114_0 yc114_1 rfl rfl) yc114_2 rfl rfl) yc114_3 rfl rfl) yc114_4 rfl rfl) yc114_5 rfl rfl) yc114_6 rfl rfl) yc114_7 rfl rfl) yc114_8 rfl rfl) yc114_9 rfl rfl) yc114_10 rfl rfl) yc114_11 rfl rfl) yc114_12 rfl rfl) yc114_13 rfl rfl) yc114_14 rfl rfl) yc114_15 rfl rfl) yc114_16 rfl rfl) yc114_17 rfl rfl) yc114_18 rfl rfl) yc114_19 rfl rfl) yc114_20 rfl rfl) yc114_21 rfl rfl) yc114_22 rfl rfl) yc114_23 rfl rfl) yc114_24 rfl rfl) yc114_25 rfl rfl) yc114_26 rfl rfl) yc114_27 rfl rfl) yc114_28 rfl rfl) yc114_29 rfl rfl) yc114_30 rfl rfl) yc114_31 rfl rfl) yc114_32 rfl rfl) yc114_33 rfl rfl) yc114_34 rfl rfl) yc114_35 rfl rfl) yc114_36 rfl rfl) yc114_37 rfl rfl) yc114_38 rfl rfl) yc114_39 rfl rfl) yc114_40 rfl rfl) yc114_41 rfl rfl) yc114_42 rfl rfl) yc114_43 rfl rfl) yc114_44 rfl rfl) yc114_45 rfl rfl) yc114_46 rfl rfl) yc114_47 rfl rfl) yc114_48 rfl rfl) yc114_49 rfl rfl) yc114_50 rfl rfl) yc114_51 rfl rfl) yc114_52 rfl rfl) yc114_53 rfl rfl) yc114_54 rfl rfl) yc114_55 rfl rfl) yc114_56 rfl rfl) yc114_57 rfl rfl) yc114_58 rfl rfl) yc114_59 rfl rfl) yc114_60 rfl rfl)
theorem yl114 : link 1026 true (flip 114) (read b17) yv17 ws angular114 = true :=
  linkFull yt17 yc114 (by decide +kernel)
theorem mid114 : intermediateOK angular114 = true := by decide +kernel
