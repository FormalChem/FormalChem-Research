import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a40 : Data := yReal 40
def b40 : Data := yImag 40
theorem yr40_0 : block (angChecks 40 a40 b40) 0 34 = true := angBlock_to_block 40 a40 b40 0 34 (by decide +kernel)
theorem yr40_1 : block (angChecks 40 a40 b40) 34 34 = true := angBlock_to_block 40 a40 b40 34 34 (by decide +kernel)
theorem yr40_2 : block (angChecks 40 a40 b40) 68 34 = true := angBlock_to_block 40 a40 b40 68 34 (by decide +kernel)
theorem yr40_3 : block (angChecks 40 a40 b40) 102 34 = true := angBlock_to_block 40 a40 b40 102 34 (by decide +kernel)
theorem yr40_4 : block (angChecks 40 a40 b40) 136 34 = true := angBlock_to_block 40 a40 b40 136 34 (by decide +kernel)
theorem yr40_5 : block (angChecks 40 a40 b40) 170 34 = true := angBlock_to_block 40 a40 b40 170 34 (by decide +kernel)
theorem yr40_6 : block (angChecks 40 a40 b40) 204 34 = true := angBlock_to_block 40 a40 b40 204 34 (by decide +kernel)
theorem yr40_7 : block (angChecks 40 a40 b40) 238 34 = true := angBlock_to_block 40 a40 b40 238 34 (by decide +kernel)
theorem yr40_8 : block (angChecks 40 a40 b40) 272 34 = true := angBlock_to_block 40 a40 b40 272 34 (by decide +kernel)
theorem yr40_9 : block (angChecks 40 a40 b40) 306 34 = true := angBlock_to_block 40 a40 b40 306 34 (by decide +kernel)
theorem yr40_10 : block (angChecks 40 a40 b40) 340 34 = true := angBlock_to_block 40 a40 b40 340 34 (by decide +kernel)
theorem yr40_11 : block (angChecks 40 a40 b40) 374 34 = true := angBlock_to_block 40 a40 b40 374 34 (by decide +kernel)
theorem yr40_12 : block (angChecks 40 a40 b40) 408 34 = true := angBlock_to_block 40 a40 b40 408 34 (by decide +kernel)
theorem yr40_13 : block (angChecks 40 a40 b40) 442 34 = true := angBlock_to_block 40 a40 b40 442 34 (by decide +kernel)
theorem yr40_14 : block (angChecks 40 a40 b40) 476 34 = true := angBlock_to_block 40 a40 b40 476 34 (by decide +kernel)
theorem yr40_15 : block (angChecks 40 a40 b40) 510 34 = true := angBlock_to_block 40 a40 b40 510 34 (by decide +kernel)
theorem yr40_16 : block (angChecks 40 a40 b40) 544 34 = true := angBlock_to_block 40 a40 b40 544 34 (by decide +kernel)
theorem yr40_17 : block (angChecks 40 a40 b40) 578 34 = true := angBlock_to_block 40 a40 b40 578 34 (by decide +kernel)
theorem yr40_18 : block (angChecks 40 a40 b40) 612 34 = true := angBlock_to_block 40 a40 b40 612 34 (by decide +kernel)
theorem yr40_19 : block (angChecks 40 a40 b40) 646 34 = true := angBlock_to_block 40 a40 b40 646 34 (by decide +kernel)
theorem yr40_20 : block (angChecks 40 a40 b40) 680 34 = true := angBlock_to_block 40 a40 b40 680 34 (by decide +kernel)
theorem yr40_21 : block (angChecks 40 a40 b40) 714 34 = true := angBlock_to_block 40 a40 b40 714 34 (by decide +kernel)
theorem yr40_22 : block (angChecks 40 a40 b40) 748 34 = true := angBlock_to_block 40 a40 b40 748 34 (by decide +kernel)
theorem yr40_23 : block (angChecks 40 a40 b40) 782 34 = true := angBlock_to_block 40 a40 b40 782 34 (by decide +kernel)
theorem yr40_24 : block (angChecks 40 a40 b40) 816 34 = true := angBlock_to_block 40 a40 b40 816 34 (by decide +kernel)
theorem yr40_25 : block (angChecks 40 a40 b40) 850 34 = true := angBlock_to_block 40 a40 b40 850 34 (by decide +kernel)
theorem yr40_26 : block (angChecks 40 a40 b40) 884 34 = true := angBlock_to_block 40 a40 b40 884 34 (by decide +kernel)
theorem yr40_27 : block (angChecks 40 a40 b40) 918 34 = true := angBlock_to_block 40 a40 b40 918 34 (by decide +kernel)
theorem yr40_28 : block (angChecks 40 a40 b40) 952 34 = true := angBlock_to_block 40 a40 b40 952 34 (by decide +kernel)
theorem yr40_29 : block (angChecks 40 a40 b40) 986 34 = true := angBlock_to_block 40 a40 b40 986 34 (by decide +kernel)
theorem yr40_30 : block (angChecks 40 a40 b40) 1020 6 = true := angBlock_to_block 40 a40 b40 1020 6 (by decide +kernel)
theorem yr40 : angularOK (ycell 40) (read a40) (read b40) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr40_0 yr40_1 rfl rfl) yr40_2 rfl rfl) yr40_3 rfl rfl) yr40_4 rfl rfl) yr40_5 rfl rfl) yr40_6 rfl rfl) yr40_7 rfl rfl) yr40_8 rfl rfl) yr40_9 rfl rfl) yr40_10 rfl rfl) yr40_11 rfl rfl) yr40_12 rfl rfl) yr40_13 rfl rfl) yr40_14 rfl rfl) yr40_15 rfl rfl) yr40_16 rfl rfl) yr40_17 rfl rfl) yr40_18 rfl rfl) yr40_19 rfl rfl) yr40_20 rfl rfl) yr40_21 rfl rfl) yr40_22 rfl rfl) yr40_23 rfl rfl) yr40_24 rfl rfl) yr40_25 rfl rfl) yr40_26 rfl rfl) yr40_27 rfl rfl) yr40_28 rfl rfl) yr40_29 rfl rfl) yr40_30 rfl rfl) (by decide +kernel)

def yv40 : PackedRows := yPacked 40
theorem yt40_0 : block (taylorOK (read b40) yv40) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 0 65 (by decide +kernel)
theorem yt40_1 : block (taylorOK (read b40) yv40) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 65 65 (by decide +kernel)
theorem yt40_2 : block (taylorOK (read b40) yv40) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 130 65 (by decide +kernel)
theorem yt40_3 : block (taylorOK (read b40) yv40) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 195 65 (by decide +kernel)
theorem yt40_4 : block (taylorOK (read b40) yv40) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 260 65 (by decide +kernel)
theorem yt40_5 : block (taylorOK (read b40) yv40) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 325 65 (by decide +kernel)
theorem yt40_6 : block (taylorOK (read b40) yv40) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 390 65 (by decide +kernel)
theorem yt40_7 : block (taylorOK (read b40) yv40) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 455 65 (by decide +kernel)
theorem yt40_8 : block (taylorOK (read b40) yv40) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 520 65 (by decide +kernel)
theorem yt40_9 : block (taylorOK (read b40) yv40) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 585 65 (by decide +kernel)
theorem yt40_10 : block (taylorOK (read b40) yv40) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 650 65 (by decide +kernel)
theorem yt40_11 : block (taylorOK (read b40) yv40) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 715 65 (by decide +kernel)
theorem yt40_12 : block (taylorOK (read b40) yv40) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 780 65 (by decide +kernel)
theorem yt40_13 : block (taylorOK (read b40) yv40) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 845 65 (by decide +kernel)
theorem yt40_14 : block (taylorOK (read b40) yv40) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 910 65 (by decide +kernel)
theorem yt40_15 : block (taylorOK (read b40) yv40) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b40 yv40 975 51 (by decide +kernel)
theorem yt40 : every (taylorOK (read b40) yv40) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt40_0 yt40_1 rfl rfl) yt40_2 rfl rfl) yt40_3 rfl rfl) yt40_4 rfl rfl) yt40_5 rfl rfl) yt40_6 rfl rfl) yt40_7 rfl rfl) yt40_8 rfl rfl) yt40_9 rfl rfl) yt40_10 rfl rfl) yt40_11 rfl rfl) yt40_12 rfl rfl) yt40_13 rfl rfl) yt40_14 rfl rfl) yt40_15 rfl rfl)
theorem yc40_0 : block (columnOK true (flip 40) yv40 ws angular40) 0 1 = true := by decide +kernel
theorem yc40_1 : block (columnOK true (flip 40) yv40 ws angular40) 1 1 = true := by decide +kernel
theorem yc40_2 : block (columnOK true (flip 40) yv40 ws angular40) 2 1 = true := by decide +kernel
theorem yc40_3 : block (columnOK true (flip 40) yv40 ws angular40) 3 1 = true := by decide +kernel
theorem yc40_4 : block (columnOK true (flip 40) yv40 ws angular40) 4 1 = true := by decide +kernel
theorem yc40_5 : block (columnOK true (flip 40) yv40 ws angular40) 5 1 = true := by decide +kernel
theorem yc40_6 : block (columnOK true (flip 40) yv40 ws angular40) 6 1 = true := by decide +kernel
theorem yc40_7 : block (columnOK true (flip 40) yv40 ws angular40) 7 1 = true := by decide +kernel
theorem yc40_8 : block (columnOK true (flip 40) yv40 ws angular40) 8 1 = true := by decide +kernel
theorem yc40_9 : block (columnOK true (flip 40) yv40 ws angular40) 9 1 = true := by decide +kernel
theorem yc40_10 : block (columnOK true (flip 40) yv40 ws angular40) 10 1 = true := by decide +kernel
theorem yc40_11 : block (columnOK true (flip 40) yv40 ws angular40) 11 1 = true := by decide +kernel
theorem yc40_12 : block (columnOK true (flip 40) yv40 ws angular40) 12 1 = true := by decide +kernel
theorem yc40_13 : block (columnOK true (flip 40) yv40 ws angular40) 13 1 = true := by decide +kernel
theorem yc40_14 : block (columnOK true (flip 40) yv40 ws angular40) 14 1 = true := by decide +kernel
theorem yc40_15 : block (columnOK true (flip 40) yv40 ws angular40) 15 1 = true := by decide +kernel
theorem yc40_16 : block (columnOK true (flip 40) yv40 ws angular40) 16 1 = true := by decide +kernel
theorem yc40_17 : block (columnOK true (flip 40) yv40 ws angular40) 17 1 = true := by decide +kernel
theorem yc40_18 : block (columnOK true (flip 40) yv40 ws angular40) 18 1 = true := by decide +kernel
theorem yc40_19 : block (columnOK true (flip 40) yv40 ws angular40) 19 1 = true := by decide +kernel
theorem yc40_20 : block (columnOK true (flip 40) yv40 ws angular40) 20 1 = true := by decide +kernel
theorem yc40_21 : block (columnOK true (flip 40) yv40 ws angular40) 21 1 = true := by decide +kernel
theorem yc40_22 : block (columnOK true (flip 40) yv40 ws angular40) 22 1 = true := by decide +kernel
theorem yc40_23 : block (columnOK true (flip 40) yv40 ws angular40) 23 1 = true := by decide +kernel
theorem yc40_24 : block (columnOK true (flip 40) yv40 ws angular40) 24 1 = true := by decide +kernel
theorem yc40_25 : block (columnOK true (flip 40) yv40 ws angular40) 25 1 = true := by decide +kernel
theorem yc40_26 : block (columnOK true (flip 40) yv40 ws angular40) 26 1 = true := by decide +kernel
theorem yc40_27 : block (columnOK true (flip 40) yv40 ws angular40) 27 1 = true := by decide +kernel
theorem yc40_28 : block (columnOK true (flip 40) yv40 ws angular40) 28 1 = true := by decide +kernel
theorem yc40_29 : block (columnOK true (flip 40) yv40 ws angular40) 29 1 = true := by decide +kernel
theorem yc40_30 : block (columnOK true (flip 40) yv40 ws angular40) 30 1 = true := by decide +kernel
theorem yc40_31 : block (columnOK true (flip 40) yv40 ws angular40) 31 1 = true := by decide +kernel
theorem yc40_32 : block (columnOK true (flip 40) yv40 ws angular40) 32 1 = true := by decide +kernel
theorem yc40_33 : block (columnOK true (flip 40) yv40 ws angular40) 33 1 = true := by decide +kernel
theorem yc40_34 : block (columnOK true (flip 40) yv40 ws angular40) 34 1 = true := by decide +kernel
theorem yc40_35 : block (columnOK true (flip 40) yv40 ws angular40) 35 1 = true := by decide +kernel
theorem yc40_36 : block (columnOK true (flip 40) yv40 ws angular40) 36 1 = true := by decide +kernel
theorem yc40_37 : block (columnOK true (flip 40) yv40 ws angular40) 37 1 = true := by decide +kernel
theorem yc40_38 : block (columnOK true (flip 40) yv40 ws angular40) 38 1 = true := by decide +kernel
theorem yc40_39 : block (columnOK true (flip 40) yv40 ws angular40) 39 1 = true := by decide +kernel
theorem yc40_40 : block (columnOK true (flip 40) yv40 ws angular40) 40 1 = true := by decide +kernel
theorem yc40_41 : block (columnOK true (flip 40) yv40 ws angular40) 41 1 = true := by decide +kernel
theorem yc40_42 : block (columnOK true (flip 40) yv40 ws angular40) 42 1 = true := by decide +kernel
theorem yc40_43 : block (columnOK true (flip 40) yv40 ws angular40) 43 1 = true := by decide +kernel
theorem yc40_44 : block (columnOK true (flip 40) yv40 ws angular40) 44 1 = true := by decide +kernel
theorem yc40_45 : block (columnOK true (flip 40) yv40 ws angular40) 45 1 = true := by decide +kernel
theorem yc40_46 : block (columnOK true (flip 40) yv40 ws angular40) 46 1 = true := by decide +kernel
theorem yc40_47 : block (columnOK true (flip 40) yv40 ws angular40) 47 1 = true := by decide +kernel
theorem yc40_48 : block (columnOK true (flip 40) yv40 ws angular40) 48 1 = true := by decide +kernel
theorem yc40_49 : block (columnOK true (flip 40) yv40 ws angular40) 49 1 = true := by decide +kernel
theorem yc40_50 : block (columnOK true (flip 40) yv40 ws angular40) 50 1 = true := by decide +kernel
theorem yc40_51 : block (columnOK true (flip 40) yv40 ws angular40) 51 1 = true := by decide +kernel
theorem yc40_52 : block (columnOK true (flip 40) yv40 ws angular40) 52 1 = true := by decide +kernel
theorem yc40_53 : block (columnOK true (flip 40) yv40 ws angular40) 53 1 = true := by decide +kernel
theorem yc40_54 : block (columnOK true (flip 40) yv40 ws angular40) 54 1 = true := by decide +kernel
theorem yc40_55 : block (columnOK true (flip 40) yv40 ws angular40) 55 1 = true := by decide +kernel
theorem yc40_56 : block (columnOK true (flip 40) yv40 ws angular40) 56 1 = true := by decide +kernel
theorem yc40_57 : block (columnOK true (flip 40) yv40 ws angular40) 57 1 = true := by decide +kernel
theorem yc40_58 : block (columnOK true (flip 40) yv40 ws angular40) 58 1 = true := by decide +kernel
theorem yc40_59 : block (columnOK true (flip 40) yv40 ws angular40) 59 1 = true := by decide +kernel
theorem yc40_60 : block (columnOK true (flip 40) yv40 ws angular40) 60 1 = true := by decide +kernel
theorem yc40 : every (columnOK true (flip 40) yv40 ws angular40) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc40_0 yc40_1 rfl rfl) yc40_2 rfl rfl) yc40_3 rfl rfl) yc40_4 rfl rfl) yc40_5 rfl rfl) yc40_6 rfl rfl) yc40_7 rfl rfl) yc40_8 rfl rfl) yc40_9 rfl rfl) yc40_10 rfl rfl) yc40_11 rfl rfl) yc40_12 rfl rfl) yc40_13 rfl rfl) yc40_14 rfl rfl) yc40_15 rfl rfl) yc40_16 rfl rfl) yc40_17 rfl rfl) yc40_18 rfl rfl) yc40_19 rfl rfl) yc40_20 rfl rfl) yc40_21 rfl rfl) yc40_22 rfl rfl) yc40_23 rfl rfl) yc40_24 rfl rfl) yc40_25 rfl rfl) yc40_26 rfl rfl) yc40_27 rfl rfl) yc40_28 rfl rfl) yc40_29 rfl rfl) yc40_30 rfl rfl) yc40_31 rfl rfl) yc40_32 rfl rfl) yc40_33 rfl rfl) yc40_34 rfl rfl) yc40_35 rfl rfl) yc40_36 rfl rfl) yc40_37 rfl rfl) yc40_38 rfl rfl) yc40_39 rfl rfl) yc40_40 rfl rfl) yc40_41 rfl rfl) yc40_42 rfl rfl) yc40_43 rfl rfl) yc40_44 rfl rfl) yc40_45 rfl rfl) yc40_46 rfl rfl) yc40_47 rfl rfl) yc40_48 rfl rfl) yc40_49 rfl rfl) yc40_50 rfl rfl) yc40_51 rfl rfl) yc40_52 rfl rfl) yc40_53 rfl rfl) yc40_54 rfl rfl) yc40_55 rfl rfl) yc40_56 rfl rfl) yc40_57 rfl rfl) yc40_58 rfl rfl) yc40_59 rfl rfl) yc40_60 rfl rfl)
theorem yl40 : link 1026 true (flip 40) (read b40) yv40 ws angular40 = true :=
  linkFull yt40 yc40 (by decide +kernel)
theorem mid40 : intermediateOK angular40 = true := by decide +kernel
theorem yc137_0 : block (columnOK true (flip 137) yv40 ws angular137) 0 1 = true := by decide +kernel
theorem yc137_1 : block (columnOK true (flip 137) yv40 ws angular137) 1 1 = true := by decide +kernel
theorem yc137_2 : block (columnOK true (flip 137) yv40 ws angular137) 2 1 = true := by decide +kernel
theorem yc137_3 : block (columnOK true (flip 137) yv40 ws angular137) 3 1 = true := by decide +kernel
theorem yc137_4 : block (columnOK true (flip 137) yv40 ws angular137) 4 1 = true := by decide +kernel
theorem yc137_5 : block (columnOK true (flip 137) yv40 ws angular137) 5 1 = true := by decide +kernel
theorem yc137_6 : block (columnOK true (flip 137) yv40 ws angular137) 6 1 = true := by decide +kernel
theorem yc137_7 : block (columnOK true (flip 137) yv40 ws angular137) 7 1 = true := by decide +kernel
theorem yc137_8 : block (columnOK true (flip 137) yv40 ws angular137) 8 1 = true := by decide +kernel
theorem yc137_9 : block (columnOK true (flip 137) yv40 ws angular137) 9 1 = true := by decide +kernel
theorem yc137_10 : block (columnOK true (flip 137) yv40 ws angular137) 10 1 = true := by decide +kernel
theorem yc137_11 : block (columnOK true (flip 137) yv40 ws angular137) 11 1 = true := by decide +kernel
theorem yc137_12 : block (columnOK true (flip 137) yv40 ws angular137) 12 1 = true := by decide +kernel
theorem yc137_13 : block (columnOK true (flip 137) yv40 ws angular137) 13 1 = true := by decide +kernel
theorem yc137_14 : block (columnOK true (flip 137) yv40 ws angular137) 14 1 = true := by decide +kernel
theorem yc137_15 : block (columnOK true (flip 137) yv40 ws angular137) 15 1 = true := by decide +kernel
theorem yc137_16 : block (columnOK true (flip 137) yv40 ws angular137) 16 1 = true := by decide +kernel
theorem yc137_17 : block (columnOK true (flip 137) yv40 ws angular137) 17 1 = true := by decide +kernel
theorem yc137_18 : block (columnOK true (flip 137) yv40 ws angular137) 18 1 = true := by decide +kernel
theorem yc137_19 : block (columnOK true (flip 137) yv40 ws angular137) 19 1 = true := by decide +kernel
theorem yc137_20 : block (columnOK true (flip 137) yv40 ws angular137) 20 1 = true := by decide +kernel
theorem yc137_21 : block (columnOK true (flip 137) yv40 ws angular137) 21 1 = true := by decide +kernel
theorem yc137_22 : block (columnOK true (flip 137) yv40 ws angular137) 22 1 = true := by decide +kernel
theorem yc137_23 : block (columnOK true (flip 137) yv40 ws angular137) 23 1 = true := by decide +kernel
theorem yc137_24 : block (columnOK true (flip 137) yv40 ws angular137) 24 1 = true := by decide +kernel
theorem yc137_25 : block (columnOK true (flip 137) yv40 ws angular137) 25 1 = true := by decide +kernel
theorem yc137_26 : block (columnOK true (flip 137) yv40 ws angular137) 26 1 = true := by decide +kernel
theorem yc137_27 : block (columnOK true (flip 137) yv40 ws angular137) 27 1 = true := by decide +kernel
theorem yc137_28 : block (columnOK true (flip 137) yv40 ws angular137) 28 1 = true := by decide +kernel
theorem yc137_29 : block (columnOK true (flip 137) yv40 ws angular137) 29 1 = true := by decide +kernel
theorem yc137_30 : block (columnOK true (flip 137) yv40 ws angular137) 30 1 = true := by decide +kernel
theorem yc137_31 : block (columnOK true (flip 137) yv40 ws angular137) 31 1 = true := by decide +kernel
theorem yc137_32 : block (columnOK true (flip 137) yv40 ws angular137) 32 1 = true := by decide +kernel
theorem yc137_33 : block (columnOK true (flip 137) yv40 ws angular137) 33 1 = true := by decide +kernel
theorem yc137_34 : block (columnOK true (flip 137) yv40 ws angular137) 34 1 = true := by decide +kernel
theorem yc137_35 : block (columnOK true (flip 137) yv40 ws angular137) 35 1 = true := by decide +kernel
theorem yc137_36 : block (columnOK true (flip 137) yv40 ws angular137) 36 1 = true := by decide +kernel
theorem yc137_37 : block (columnOK true (flip 137) yv40 ws angular137) 37 1 = true := by decide +kernel
theorem yc137_38 : block (columnOK true (flip 137) yv40 ws angular137) 38 1 = true := by decide +kernel
theorem yc137_39 : block (columnOK true (flip 137) yv40 ws angular137) 39 1 = true := by decide +kernel
theorem yc137_40 : block (columnOK true (flip 137) yv40 ws angular137) 40 1 = true := by decide +kernel
theorem yc137_41 : block (columnOK true (flip 137) yv40 ws angular137) 41 1 = true := by decide +kernel
theorem yc137_42 : block (columnOK true (flip 137) yv40 ws angular137) 42 1 = true := by decide +kernel
theorem yc137_43 : block (columnOK true (flip 137) yv40 ws angular137) 43 1 = true := by decide +kernel
theorem yc137_44 : block (columnOK true (flip 137) yv40 ws angular137) 44 1 = true := by decide +kernel
theorem yc137_45 : block (columnOK true (flip 137) yv40 ws angular137) 45 1 = true := by decide +kernel
theorem yc137_46 : block (columnOK true (flip 137) yv40 ws angular137) 46 1 = true := by decide +kernel
theorem yc137_47 : block (columnOK true (flip 137) yv40 ws angular137) 47 1 = true := by decide +kernel
theorem yc137_48 : block (columnOK true (flip 137) yv40 ws angular137) 48 1 = true := by decide +kernel
theorem yc137_49 : block (columnOK true (flip 137) yv40 ws angular137) 49 1 = true := by decide +kernel
theorem yc137_50 : block (columnOK true (flip 137) yv40 ws angular137) 50 1 = true := by decide +kernel
theorem yc137_51 : block (columnOK true (flip 137) yv40 ws angular137) 51 1 = true := by decide +kernel
theorem yc137_52 : block (columnOK true (flip 137) yv40 ws angular137) 52 1 = true := by decide +kernel
theorem yc137_53 : block (columnOK true (flip 137) yv40 ws angular137) 53 1 = true := by decide +kernel
theorem yc137_54 : block (columnOK true (flip 137) yv40 ws angular137) 54 1 = true := by decide +kernel
theorem yc137_55 : block (columnOK true (flip 137) yv40 ws angular137) 55 1 = true := by decide +kernel
theorem yc137_56 : block (columnOK true (flip 137) yv40 ws angular137) 56 1 = true := by decide +kernel
theorem yc137_57 : block (columnOK true (flip 137) yv40 ws angular137) 57 1 = true := by decide +kernel
theorem yc137_58 : block (columnOK true (flip 137) yv40 ws angular137) 58 1 = true := by decide +kernel
theorem yc137_59 : block (columnOK true (flip 137) yv40 ws angular137) 59 1 = true := by decide +kernel
theorem yc137_60 : block (columnOK true (flip 137) yv40 ws angular137) 60 1 = true := by decide +kernel
theorem yc137 : every (columnOK true (flip 137) yv40 ws angular137) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc137_0 yc137_1 rfl rfl) yc137_2 rfl rfl) yc137_3 rfl rfl) yc137_4 rfl rfl) yc137_5 rfl rfl) yc137_6 rfl rfl) yc137_7 rfl rfl) yc137_8 rfl rfl) yc137_9 rfl rfl) yc137_10 rfl rfl) yc137_11 rfl rfl) yc137_12 rfl rfl) yc137_13 rfl rfl) yc137_14 rfl rfl) yc137_15 rfl rfl) yc137_16 rfl rfl) yc137_17 rfl rfl) yc137_18 rfl rfl) yc137_19 rfl rfl) yc137_20 rfl rfl) yc137_21 rfl rfl) yc137_22 rfl rfl) yc137_23 rfl rfl) yc137_24 rfl rfl) yc137_25 rfl rfl) yc137_26 rfl rfl) yc137_27 rfl rfl) yc137_28 rfl rfl) yc137_29 rfl rfl) yc137_30 rfl rfl) yc137_31 rfl rfl) yc137_32 rfl rfl) yc137_33 rfl rfl) yc137_34 rfl rfl) yc137_35 rfl rfl) yc137_36 rfl rfl) yc137_37 rfl rfl) yc137_38 rfl rfl) yc137_39 rfl rfl) yc137_40 rfl rfl) yc137_41 rfl rfl) yc137_42 rfl rfl) yc137_43 rfl rfl) yc137_44 rfl rfl) yc137_45 rfl rfl) yc137_46 rfl rfl) yc137_47 rfl rfl) yc137_48 rfl rfl) yc137_49 rfl rfl) yc137_50 rfl rfl) yc137_51 rfl rfl) yc137_52 rfl rfl) yc137_53 rfl rfl) yc137_54 rfl rfl) yc137_55 rfl rfl) yc137_56 rfl rfl) yc137_57 rfl rfl) yc137_58 rfl rfl) yc137_59 rfl rfl) yc137_60 rfl rfl)
theorem yl137 : link 1026 true (flip 137) (read b40) yv40 ws angular137 = true :=
  linkFull yt40 yc137 (by decide +kernel)
theorem mid137 : intermediateOK angular137 = true := by decide +kernel
