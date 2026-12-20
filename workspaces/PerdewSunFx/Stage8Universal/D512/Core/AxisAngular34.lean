import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a34 : Data := yReal 34
def b34 : Data := yImag 34
theorem yr34_0 : block (angChecks 34 a34 b34) 0 34 = true := angBlock_to_block 34 a34 b34 0 34 (by decide +kernel)
theorem yr34_1 : block (angChecks 34 a34 b34) 34 34 = true := angBlock_to_block 34 a34 b34 34 34 (by decide +kernel)
theorem yr34_2 : block (angChecks 34 a34 b34) 68 34 = true := angBlock_to_block 34 a34 b34 68 34 (by decide +kernel)
theorem yr34_3 : block (angChecks 34 a34 b34) 102 34 = true := angBlock_to_block 34 a34 b34 102 34 (by decide +kernel)
theorem yr34_4 : block (angChecks 34 a34 b34) 136 34 = true := angBlock_to_block 34 a34 b34 136 34 (by decide +kernel)
theorem yr34_5 : block (angChecks 34 a34 b34) 170 34 = true := angBlock_to_block 34 a34 b34 170 34 (by decide +kernel)
theorem yr34_6 : block (angChecks 34 a34 b34) 204 34 = true := angBlock_to_block 34 a34 b34 204 34 (by decide +kernel)
theorem yr34_7 : block (angChecks 34 a34 b34) 238 34 = true := angBlock_to_block 34 a34 b34 238 34 (by decide +kernel)
theorem yr34_8 : block (angChecks 34 a34 b34) 272 34 = true := angBlock_to_block 34 a34 b34 272 34 (by decide +kernel)
theorem yr34_9 : block (angChecks 34 a34 b34) 306 34 = true := angBlock_to_block 34 a34 b34 306 34 (by decide +kernel)
theorem yr34_10 : block (angChecks 34 a34 b34) 340 34 = true := angBlock_to_block 34 a34 b34 340 34 (by decide +kernel)
theorem yr34_11 : block (angChecks 34 a34 b34) 374 34 = true := angBlock_to_block 34 a34 b34 374 34 (by decide +kernel)
theorem yr34_12 : block (angChecks 34 a34 b34) 408 34 = true := angBlock_to_block 34 a34 b34 408 34 (by decide +kernel)
theorem yr34_13 : block (angChecks 34 a34 b34) 442 34 = true := angBlock_to_block 34 a34 b34 442 34 (by decide +kernel)
theorem yr34_14 : block (angChecks 34 a34 b34) 476 34 = true := angBlock_to_block 34 a34 b34 476 34 (by decide +kernel)
theorem yr34_15 : block (angChecks 34 a34 b34) 510 34 = true := angBlock_to_block 34 a34 b34 510 34 (by decide +kernel)
theorem yr34_16 : block (angChecks 34 a34 b34) 544 34 = true := angBlock_to_block 34 a34 b34 544 34 (by decide +kernel)
theorem yr34_17 : block (angChecks 34 a34 b34) 578 34 = true := angBlock_to_block 34 a34 b34 578 34 (by decide +kernel)
theorem yr34_18 : block (angChecks 34 a34 b34) 612 34 = true := angBlock_to_block 34 a34 b34 612 34 (by decide +kernel)
theorem yr34_19 : block (angChecks 34 a34 b34) 646 34 = true := angBlock_to_block 34 a34 b34 646 34 (by decide +kernel)
theorem yr34_20 : block (angChecks 34 a34 b34) 680 34 = true := angBlock_to_block 34 a34 b34 680 34 (by decide +kernel)
theorem yr34_21 : block (angChecks 34 a34 b34) 714 34 = true := angBlock_to_block 34 a34 b34 714 34 (by decide +kernel)
theorem yr34_22 : block (angChecks 34 a34 b34) 748 34 = true := angBlock_to_block 34 a34 b34 748 34 (by decide +kernel)
theorem yr34_23 : block (angChecks 34 a34 b34) 782 34 = true := angBlock_to_block 34 a34 b34 782 34 (by decide +kernel)
theorem yr34_24 : block (angChecks 34 a34 b34) 816 34 = true := angBlock_to_block 34 a34 b34 816 34 (by decide +kernel)
theorem yr34_25 : block (angChecks 34 a34 b34) 850 34 = true := angBlock_to_block 34 a34 b34 850 34 (by decide +kernel)
theorem yr34_26 : block (angChecks 34 a34 b34) 884 34 = true := angBlock_to_block 34 a34 b34 884 34 (by decide +kernel)
theorem yr34_27 : block (angChecks 34 a34 b34) 918 34 = true := angBlock_to_block 34 a34 b34 918 34 (by decide +kernel)
theorem yr34_28 : block (angChecks 34 a34 b34) 952 34 = true := angBlock_to_block 34 a34 b34 952 34 (by decide +kernel)
theorem yr34_29 : block (angChecks 34 a34 b34) 986 34 = true := angBlock_to_block 34 a34 b34 986 34 (by decide +kernel)
theorem yr34_30 : block (angChecks 34 a34 b34) 1020 6 = true := angBlock_to_block 34 a34 b34 1020 6 (by decide +kernel)
theorem yr34 : angularOK (ycell 34) (read a34) (read b34) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr34_0 yr34_1 rfl rfl) yr34_2 rfl rfl) yr34_3 rfl rfl) yr34_4 rfl rfl) yr34_5 rfl rfl) yr34_6 rfl rfl) yr34_7 rfl rfl) yr34_8 rfl rfl) yr34_9 rfl rfl) yr34_10 rfl rfl) yr34_11 rfl rfl) yr34_12 rfl rfl) yr34_13 rfl rfl) yr34_14 rfl rfl) yr34_15 rfl rfl) yr34_16 rfl rfl) yr34_17 rfl rfl) yr34_18 rfl rfl) yr34_19 rfl rfl) yr34_20 rfl rfl) yr34_21 rfl rfl) yr34_22 rfl rfl) yr34_23 rfl rfl) yr34_24 rfl rfl) yr34_25 rfl rfl) yr34_26 rfl rfl) yr34_27 rfl rfl) yr34_28 rfl rfl) yr34_29 rfl rfl) yr34_30 rfl rfl) (by decide +kernel)

def yv34 : PackedRows := yPacked 34
theorem yt34_0 : block (taylorOK (read b34) yv34) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 0 65 (by decide +kernel)
theorem yt34_1 : block (taylorOK (read b34) yv34) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 65 65 (by decide +kernel)
theorem yt34_2 : block (taylorOK (read b34) yv34) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 130 65 (by decide +kernel)
theorem yt34_3 : block (taylorOK (read b34) yv34) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 195 65 (by decide +kernel)
theorem yt34_4 : block (taylorOK (read b34) yv34) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 260 65 (by decide +kernel)
theorem yt34_5 : block (taylorOK (read b34) yv34) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 325 65 (by decide +kernel)
theorem yt34_6 : block (taylorOK (read b34) yv34) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 390 65 (by decide +kernel)
theorem yt34_7 : block (taylorOK (read b34) yv34) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 455 65 (by decide +kernel)
theorem yt34_8 : block (taylorOK (read b34) yv34) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 520 65 (by decide +kernel)
theorem yt34_9 : block (taylorOK (read b34) yv34) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 585 65 (by decide +kernel)
theorem yt34_10 : block (taylorOK (read b34) yv34) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 650 65 (by decide +kernel)
theorem yt34_11 : block (taylorOK (read b34) yv34) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 715 65 (by decide +kernel)
theorem yt34_12 : block (taylorOK (read b34) yv34) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 780 65 (by decide +kernel)
theorem yt34_13 : block (taylorOK (read b34) yv34) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 845 65 (by decide +kernel)
theorem yt34_14 : block (taylorOK (read b34) yv34) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 910 65 (by decide +kernel)
theorem yt34_15 : block (taylorOK (read b34) yv34) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b34 yv34 975 51 (by decide +kernel)
theorem yt34 : every (taylorOK (read b34) yv34) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt34_0 yt34_1 rfl rfl) yt34_2 rfl rfl) yt34_3 rfl rfl) yt34_4 rfl rfl) yt34_5 rfl rfl) yt34_6 rfl rfl) yt34_7 rfl rfl) yt34_8 rfl rfl) yt34_9 rfl rfl) yt34_10 rfl rfl) yt34_11 rfl rfl) yt34_12 rfl rfl) yt34_13 rfl rfl) yt34_14 rfl rfl) yt34_15 rfl rfl)
theorem yc34_0 : block (columnOK true (flip 34) yv34 ws angular34) 0 1 = true := by decide +kernel
theorem yc34_1 : block (columnOK true (flip 34) yv34 ws angular34) 1 1 = true := by decide +kernel
theorem yc34_2 : block (columnOK true (flip 34) yv34 ws angular34) 2 1 = true := by decide +kernel
theorem yc34_3 : block (columnOK true (flip 34) yv34 ws angular34) 3 1 = true := by decide +kernel
theorem yc34_4 : block (columnOK true (flip 34) yv34 ws angular34) 4 1 = true := by decide +kernel
theorem yc34_5 : block (columnOK true (flip 34) yv34 ws angular34) 5 1 = true := by decide +kernel
theorem yc34_6 : block (columnOK true (flip 34) yv34 ws angular34) 6 1 = true := by decide +kernel
theorem yc34_7 : block (columnOK true (flip 34) yv34 ws angular34) 7 1 = true := by decide +kernel
theorem yc34_8 : block (columnOK true (flip 34) yv34 ws angular34) 8 1 = true := by decide +kernel
theorem yc34_9 : block (columnOK true (flip 34) yv34 ws angular34) 9 1 = true := by decide +kernel
theorem yc34_10 : block (columnOK true (flip 34) yv34 ws angular34) 10 1 = true := by decide +kernel
theorem yc34_11 : block (columnOK true (flip 34) yv34 ws angular34) 11 1 = true := by decide +kernel
theorem yc34_12 : block (columnOK true (flip 34) yv34 ws angular34) 12 1 = true := by decide +kernel
theorem yc34_13 : block (columnOK true (flip 34) yv34 ws angular34) 13 1 = true := by decide +kernel
theorem yc34_14 : block (columnOK true (flip 34) yv34 ws angular34) 14 1 = true := by decide +kernel
theorem yc34_15 : block (columnOK true (flip 34) yv34 ws angular34) 15 1 = true := by decide +kernel
theorem yc34_16 : block (columnOK true (flip 34) yv34 ws angular34) 16 1 = true := by decide +kernel
theorem yc34_17 : block (columnOK true (flip 34) yv34 ws angular34) 17 1 = true := by decide +kernel
theorem yc34_18 : block (columnOK true (flip 34) yv34 ws angular34) 18 1 = true := by decide +kernel
theorem yc34_19 : block (columnOK true (flip 34) yv34 ws angular34) 19 1 = true := by decide +kernel
theorem yc34_20 : block (columnOK true (flip 34) yv34 ws angular34) 20 1 = true := by decide +kernel
theorem yc34_21 : block (columnOK true (flip 34) yv34 ws angular34) 21 1 = true := by decide +kernel
theorem yc34_22 : block (columnOK true (flip 34) yv34 ws angular34) 22 1 = true := by decide +kernel
theorem yc34_23 : block (columnOK true (flip 34) yv34 ws angular34) 23 1 = true := by decide +kernel
theorem yc34_24 : block (columnOK true (flip 34) yv34 ws angular34) 24 1 = true := by decide +kernel
theorem yc34_25 : block (columnOK true (flip 34) yv34 ws angular34) 25 1 = true := by decide +kernel
theorem yc34_26 : block (columnOK true (flip 34) yv34 ws angular34) 26 1 = true := by decide +kernel
theorem yc34_27 : block (columnOK true (flip 34) yv34 ws angular34) 27 1 = true := by decide +kernel
theorem yc34_28 : block (columnOK true (flip 34) yv34 ws angular34) 28 1 = true := by decide +kernel
theorem yc34_29 : block (columnOK true (flip 34) yv34 ws angular34) 29 1 = true := by decide +kernel
theorem yc34_30 : block (columnOK true (flip 34) yv34 ws angular34) 30 1 = true := by decide +kernel
theorem yc34_31 : block (columnOK true (flip 34) yv34 ws angular34) 31 1 = true := by decide +kernel
theorem yc34_32 : block (columnOK true (flip 34) yv34 ws angular34) 32 1 = true := by decide +kernel
theorem yc34_33 : block (columnOK true (flip 34) yv34 ws angular34) 33 1 = true := by decide +kernel
theorem yc34_34 : block (columnOK true (flip 34) yv34 ws angular34) 34 1 = true := by decide +kernel
theorem yc34_35 : block (columnOK true (flip 34) yv34 ws angular34) 35 1 = true := by decide +kernel
theorem yc34_36 : block (columnOK true (flip 34) yv34 ws angular34) 36 1 = true := by decide +kernel
theorem yc34_37 : block (columnOK true (flip 34) yv34 ws angular34) 37 1 = true := by decide +kernel
theorem yc34_38 : block (columnOK true (flip 34) yv34 ws angular34) 38 1 = true := by decide +kernel
theorem yc34_39 : block (columnOK true (flip 34) yv34 ws angular34) 39 1 = true := by decide +kernel
theorem yc34_40 : block (columnOK true (flip 34) yv34 ws angular34) 40 1 = true := by decide +kernel
theorem yc34_41 : block (columnOK true (flip 34) yv34 ws angular34) 41 1 = true := by decide +kernel
theorem yc34_42 : block (columnOK true (flip 34) yv34 ws angular34) 42 1 = true := by decide +kernel
theorem yc34_43 : block (columnOK true (flip 34) yv34 ws angular34) 43 1 = true := by decide +kernel
theorem yc34_44 : block (columnOK true (flip 34) yv34 ws angular34) 44 1 = true := by decide +kernel
theorem yc34_45 : block (columnOK true (flip 34) yv34 ws angular34) 45 1 = true := by decide +kernel
theorem yc34_46 : block (columnOK true (flip 34) yv34 ws angular34) 46 1 = true := by decide +kernel
theorem yc34_47 : block (columnOK true (flip 34) yv34 ws angular34) 47 1 = true := by decide +kernel
theorem yc34_48 : block (columnOK true (flip 34) yv34 ws angular34) 48 1 = true := by decide +kernel
theorem yc34_49 : block (columnOK true (flip 34) yv34 ws angular34) 49 1 = true := by decide +kernel
theorem yc34_50 : block (columnOK true (flip 34) yv34 ws angular34) 50 1 = true := by decide +kernel
theorem yc34_51 : block (columnOK true (flip 34) yv34 ws angular34) 51 1 = true := by decide +kernel
theorem yc34_52 : block (columnOK true (flip 34) yv34 ws angular34) 52 1 = true := by decide +kernel
theorem yc34_53 : block (columnOK true (flip 34) yv34 ws angular34) 53 1 = true := by decide +kernel
theorem yc34_54 : block (columnOK true (flip 34) yv34 ws angular34) 54 1 = true := by decide +kernel
theorem yc34_55 : block (columnOK true (flip 34) yv34 ws angular34) 55 1 = true := by decide +kernel
theorem yc34_56 : block (columnOK true (flip 34) yv34 ws angular34) 56 1 = true := by decide +kernel
theorem yc34_57 : block (columnOK true (flip 34) yv34 ws angular34) 57 1 = true := by decide +kernel
theorem yc34_58 : block (columnOK true (flip 34) yv34 ws angular34) 58 1 = true := by decide +kernel
theorem yc34_59 : block (columnOK true (flip 34) yv34 ws angular34) 59 1 = true := by decide +kernel
theorem yc34_60 : block (columnOK true (flip 34) yv34 ws angular34) 60 1 = true := by decide +kernel
theorem yc34 : every (columnOK true (flip 34) yv34 ws angular34) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc34_0 yc34_1 rfl rfl) yc34_2 rfl rfl) yc34_3 rfl rfl) yc34_4 rfl rfl) yc34_5 rfl rfl) yc34_6 rfl rfl) yc34_7 rfl rfl) yc34_8 rfl rfl) yc34_9 rfl rfl) yc34_10 rfl rfl) yc34_11 rfl rfl) yc34_12 rfl rfl) yc34_13 rfl rfl) yc34_14 rfl rfl) yc34_15 rfl rfl) yc34_16 rfl rfl) yc34_17 rfl rfl) yc34_18 rfl rfl) yc34_19 rfl rfl) yc34_20 rfl rfl) yc34_21 rfl rfl) yc34_22 rfl rfl) yc34_23 rfl rfl) yc34_24 rfl rfl) yc34_25 rfl rfl) yc34_26 rfl rfl) yc34_27 rfl rfl) yc34_28 rfl rfl) yc34_29 rfl rfl) yc34_30 rfl rfl) yc34_31 rfl rfl) yc34_32 rfl rfl) yc34_33 rfl rfl) yc34_34 rfl rfl) yc34_35 rfl rfl) yc34_36 rfl rfl) yc34_37 rfl rfl) yc34_38 rfl rfl) yc34_39 rfl rfl) yc34_40 rfl rfl) yc34_41 rfl rfl) yc34_42 rfl rfl) yc34_43 rfl rfl) yc34_44 rfl rfl) yc34_45 rfl rfl) yc34_46 rfl rfl) yc34_47 rfl rfl) yc34_48 rfl rfl) yc34_49 rfl rfl) yc34_50 rfl rfl) yc34_51 rfl rfl) yc34_52 rfl rfl) yc34_53 rfl rfl) yc34_54 rfl rfl) yc34_55 rfl rfl) yc34_56 rfl rfl) yc34_57 rfl rfl) yc34_58 rfl rfl) yc34_59 rfl rfl) yc34_60 rfl rfl)
theorem yl34 : link 1026 true (flip 34) (read b34) yv34 ws angular34 = true :=
  linkFull yt34 yc34 (by decide +kernel)
theorem mid34 : intermediateOK angular34 = true := by decide +kernel
theorem yc131_0 : block (columnOK true (flip 131) yv34 ws angular131) 0 1 = true := by decide +kernel
theorem yc131_1 : block (columnOK true (flip 131) yv34 ws angular131) 1 1 = true := by decide +kernel
theorem yc131_2 : block (columnOK true (flip 131) yv34 ws angular131) 2 1 = true := by decide +kernel
theorem yc131_3 : block (columnOK true (flip 131) yv34 ws angular131) 3 1 = true := by decide +kernel
theorem yc131_4 : block (columnOK true (flip 131) yv34 ws angular131) 4 1 = true := by decide +kernel
theorem yc131_5 : block (columnOK true (flip 131) yv34 ws angular131) 5 1 = true := by decide +kernel
theorem yc131_6 : block (columnOK true (flip 131) yv34 ws angular131) 6 1 = true := by decide +kernel
theorem yc131_7 : block (columnOK true (flip 131) yv34 ws angular131) 7 1 = true := by decide +kernel
theorem yc131_8 : block (columnOK true (flip 131) yv34 ws angular131) 8 1 = true := by decide +kernel
theorem yc131_9 : block (columnOK true (flip 131) yv34 ws angular131) 9 1 = true := by decide +kernel
theorem yc131_10 : block (columnOK true (flip 131) yv34 ws angular131) 10 1 = true := by decide +kernel
theorem yc131_11 : block (columnOK true (flip 131) yv34 ws angular131) 11 1 = true := by decide +kernel
theorem yc131_12 : block (columnOK true (flip 131) yv34 ws angular131) 12 1 = true := by decide +kernel
theorem yc131_13 : block (columnOK true (flip 131) yv34 ws angular131) 13 1 = true := by decide +kernel
theorem yc131_14 : block (columnOK true (flip 131) yv34 ws angular131) 14 1 = true := by decide +kernel
theorem yc131_15 : block (columnOK true (flip 131) yv34 ws angular131) 15 1 = true := by decide +kernel
theorem yc131_16 : block (columnOK true (flip 131) yv34 ws angular131) 16 1 = true := by decide +kernel
theorem yc131_17 : block (columnOK true (flip 131) yv34 ws angular131) 17 1 = true := by decide +kernel
theorem yc131_18 : block (columnOK true (flip 131) yv34 ws angular131) 18 1 = true := by decide +kernel
theorem yc131_19 : block (columnOK true (flip 131) yv34 ws angular131) 19 1 = true := by decide +kernel
theorem yc131_20 : block (columnOK true (flip 131) yv34 ws angular131) 20 1 = true := by decide +kernel
theorem yc131_21 : block (columnOK true (flip 131) yv34 ws angular131) 21 1 = true := by decide +kernel
theorem yc131_22 : block (columnOK true (flip 131) yv34 ws angular131) 22 1 = true := by decide +kernel
theorem yc131_23 : block (columnOK true (flip 131) yv34 ws angular131) 23 1 = true := by decide +kernel
theorem yc131_24 : block (columnOK true (flip 131) yv34 ws angular131) 24 1 = true := by decide +kernel
theorem yc131_25 : block (columnOK true (flip 131) yv34 ws angular131) 25 1 = true := by decide +kernel
theorem yc131_26 : block (columnOK true (flip 131) yv34 ws angular131) 26 1 = true := by decide +kernel
theorem yc131_27 : block (columnOK true (flip 131) yv34 ws angular131) 27 1 = true := by decide +kernel
theorem yc131_28 : block (columnOK true (flip 131) yv34 ws angular131) 28 1 = true := by decide +kernel
theorem yc131_29 : block (columnOK true (flip 131) yv34 ws angular131) 29 1 = true := by decide +kernel
theorem yc131_30 : block (columnOK true (flip 131) yv34 ws angular131) 30 1 = true := by decide +kernel
theorem yc131_31 : block (columnOK true (flip 131) yv34 ws angular131) 31 1 = true := by decide +kernel
theorem yc131_32 : block (columnOK true (flip 131) yv34 ws angular131) 32 1 = true := by decide +kernel
theorem yc131_33 : block (columnOK true (flip 131) yv34 ws angular131) 33 1 = true := by decide +kernel
theorem yc131_34 : block (columnOK true (flip 131) yv34 ws angular131) 34 1 = true := by decide +kernel
theorem yc131_35 : block (columnOK true (flip 131) yv34 ws angular131) 35 1 = true := by decide +kernel
theorem yc131_36 : block (columnOK true (flip 131) yv34 ws angular131) 36 1 = true := by decide +kernel
theorem yc131_37 : block (columnOK true (flip 131) yv34 ws angular131) 37 1 = true := by decide +kernel
theorem yc131_38 : block (columnOK true (flip 131) yv34 ws angular131) 38 1 = true := by decide +kernel
theorem yc131_39 : block (columnOK true (flip 131) yv34 ws angular131) 39 1 = true := by decide +kernel
theorem yc131_40 : block (columnOK true (flip 131) yv34 ws angular131) 40 1 = true := by decide +kernel
theorem yc131_41 : block (columnOK true (flip 131) yv34 ws angular131) 41 1 = true := by decide +kernel
theorem yc131_42 : block (columnOK true (flip 131) yv34 ws angular131) 42 1 = true := by decide +kernel
theorem yc131_43 : block (columnOK true (flip 131) yv34 ws angular131) 43 1 = true := by decide +kernel
theorem yc131_44 : block (columnOK true (flip 131) yv34 ws angular131) 44 1 = true := by decide +kernel
theorem yc131_45 : block (columnOK true (flip 131) yv34 ws angular131) 45 1 = true := by decide +kernel
theorem yc131_46 : block (columnOK true (flip 131) yv34 ws angular131) 46 1 = true := by decide +kernel
theorem yc131_47 : block (columnOK true (flip 131) yv34 ws angular131) 47 1 = true := by decide +kernel
theorem yc131_48 : block (columnOK true (flip 131) yv34 ws angular131) 48 1 = true := by decide +kernel
theorem yc131_49 : block (columnOK true (flip 131) yv34 ws angular131) 49 1 = true := by decide +kernel
theorem yc131_50 : block (columnOK true (flip 131) yv34 ws angular131) 50 1 = true := by decide +kernel
theorem yc131_51 : block (columnOK true (flip 131) yv34 ws angular131) 51 1 = true := by decide +kernel
theorem yc131_52 : block (columnOK true (flip 131) yv34 ws angular131) 52 1 = true := by decide +kernel
theorem yc131_53 : block (columnOK true (flip 131) yv34 ws angular131) 53 1 = true := by decide +kernel
theorem yc131_54 : block (columnOK true (flip 131) yv34 ws angular131) 54 1 = true := by decide +kernel
theorem yc131_55 : block (columnOK true (flip 131) yv34 ws angular131) 55 1 = true := by decide +kernel
theorem yc131_56 : block (columnOK true (flip 131) yv34 ws angular131) 56 1 = true := by decide +kernel
theorem yc131_57 : block (columnOK true (flip 131) yv34 ws angular131) 57 1 = true := by decide +kernel
theorem yc131_58 : block (columnOK true (flip 131) yv34 ws angular131) 58 1 = true := by decide +kernel
theorem yc131_59 : block (columnOK true (flip 131) yv34 ws angular131) 59 1 = true := by decide +kernel
theorem yc131_60 : block (columnOK true (flip 131) yv34 ws angular131) 60 1 = true := by decide +kernel
theorem yc131 : every (columnOK true (flip 131) yv34 ws angular131) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc131_0 yc131_1 rfl rfl) yc131_2 rfl rfl) yc131_3 rfl rfl) yc131_4 rfl rfl) yc131_5 rfl rfl) yc131_6 rfl rfl) yc131_7 rfl rfl) yc131_8 rfl rfl) yc131_9 rfl rfl) yc131_10 rfl rfl) yc131_11 rfl rfl) yc131_12 rfl rfl) yc131_13 rfl rfl) yc131_14 rfl rfl) yc131_15 rfl rfl) yc131_16 rfl rfl) yc131_17 rfl rfl) yc131_18 rfl rfl) yc131_19 rfl rfl) yc131_20 rfl rfl) yc131_21 rfl rfl) yc131_22 rfl rfl) yc131_23 rfl rfl) yc131_24 rfl rfl) yc131_25 rfl rfl) yc131_26 rfl rfl) yc131_27 rfl rfl) yc131_28 rfl rfl) yc131_29 rfl rfl) yc131_30 rfl rfl) yc131_31 rfl rfl) yc131_32 rfl rfl) yc131_33 rfl rfl) yc131_34 rfl rfl) yc131_35 rfl rfl) yc131_36 rfl rfl) yc131_37 rfl rfl) yc131_38 rfl rfl) yc131_39 rfl rfl) yc131_40 rfl rfl) yc131_41 rfl rfl) yc131_42 rfl rfl) yc131_43 rfl rfl) yc131_44 rfl rfl) yc131_45 rfl rfl) yc131_46 rfl rfl) yc131_47 rfl rfl) yc131_48 rfl rfl) yc131_49 rfl rfl) yc131_50 rfl rfl) yc131_51 rfl rfl) yc131_52 rfl rfl) yc131_53 rfl rfl) yc131_54 rfl rfl) yc131_55 rfl rfl) yc131_56 rfl rfl) yc131_57 rfl rfl) yc131_58 rfl rfl) yc131_59 rfl rfl) yc131_60 rfl rfl)
theorem yl131 : link 1026 true (flip 131) (read b34) yv34 ws angular131 = true :=
  linkFull yt34 yc131 (by decide +kernel)
theorem mid131 : intermediateOK angular131 = true := by decide +kernel
