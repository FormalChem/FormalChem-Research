import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a4 : Data := yReal 4
def b4 : Data := yImag 4
theorem yr4_0 : block (angChecks 4 a4 b4) 0 34 = true := angBlock_to_block 4 a4 b4 0 34 (by decide +kernel)
theorem yr4_1 : block (angChecks 4 a4 b4) 34 34 = true := angBlock_to_block 4 a4 b4 34 34 (by decide +kernel)
theorem yr4_2 : block (angChecks 4 a4 b4) 68 34 = true := angBlock_to_block 4 a4 b4 68 34 (by decide +kernel)
theorem yr4_3 : block (angChecks 4 a4 b4) 102 34 = true := angBlock_to_block 4 a4 b4 102 34 (by decide +kernel)
theorem yr4_4 : block (angChecks 4 a4 b4) 136 34 = true := angBlock_to_block 4 a4 b4 136 34 (by decide +kernel)
theorem yr4_5 : block (angChecks 4 a4 b4) 170 34 = true := angBlock_to_block 4 a4 b4 170 34 (by decide +kernel)
theorem yr4_6 : block (angChecks 4 a4 b4) 204 34 = true := angBlock_to_block 4 a4 b4 204 34 (by decide +kernel)
theorem yr4_7 : block (angChecks 4 a4 b4) 238 34 = true := angBlock_to_block 4 a4 b4 238 34 (by decide +kernel)
theorem yr4_8 : block (angChecks 4 a4 b4) 272 34 = true := angBlock_to_block 4 a4 b4 272 34 (by decide +kernel)
theorem yr4_9 : block (angChecks 4 a4 b4) 306 34 = true := angBlock_to_block 4 a4 b4 306 34 (by decide +kernel)
theorem yr4_10 : block (angChecks 4 a4 b4) 340 34 = true := angBlock_to_block 4 a4 b4 340 34 (by decide +kernel)
theorem yr4_11 : block (angChecks 4 a4 b4) 374 34 = true := angBlock_to_block 4 a4 b4 374 34 (by decide +kernel)
theorem yr4_12 : block (angChecks 4 a4 b4) 408 34 = true := angBlock_to_block 4 a4 b4 408 34 (by decide +kernel)
theorem yr4_13 : block (angChecks 4 a4 b4) 442 34 = true := angBlock_to_block 4 a4 b4 442 34 (by decide +kernel)
theorem yr4_14 : block (angChecks 4 a4 b4) 476 34 = true := angBlock_to_block 4 a4 b4 476 34 (by decide +kernel)
theorem yr4_15 : block (angChecks 4 a4 b4) 510 34 = true := angBlock_to_block 4 a4 b4 510 34 (by decide +kernel)
theorem yr4_16 : block (angChecks 4 a4 b4) 544 34 = true := angBlock_to_block 4 a4 b4 544 34 (by decide +kernel)
theorem yr4_17 : block (angChecks 4 a4 b4) 578 34 = true := angBlock_to_block 4 a4 b4 578 34 (by decide +kernel)
theorem yr4_18 : block (angChecks 4 a4 b4) 612 34 = true := angBlock_to_block 4 a4 b4 612 34 (by decide +kernel)
theorem yr4_19 : block (angChecks 4 a4 b4) 646 34 = true := angBlock_to_block 4 a4 b4 646 34 (by decide +kernel)
theorem yr4_20 : block (angChecks 4 a4 b4) 680 34 = true := angBlock_to_block 4 a4 b4 680 34 (by decide +kernel)
theorem yr4_21 : block (angChecks 4 a4 b4) 714 34 = true := angBlock_to_block 4 a4 b4 714 34 (by decide +kernel)
theorem yr4_22 : block (angChecks 4 a4 b4) 748 34 = true := angBlock_to_block 4 a4 b4 748 34 (by decide +kernel)
theorem yr4_23 : block (angChecks 4 a4 b4) 782 34 = true := angBlock_to_block 4 a4 b4 782 34 (by decide +kernel)
theorem yr4_24 : block (angChecks 4 a4 b4) 816 34 = true := angBlock_to_block 4 a4 b4 816 34 (by decide +kernel)
theorem yr4_25 : block (angChecks 4 a4 b4) 850 34 = true := angBlock_to_block 4 a4 b4 850 34 (by decide +kernel)
theorem yr4_26 : block (angChecks 4 a4 b4) 884 34 = true := angBlock_to_block 4 a4 b4 884 34 (by decide +kernel)
theorem yr4_27 : block (angChecks 4 a4 b4) 918 34 = true := angBlock_to_block 4 a4 b4 918 34 (by decide +kernel)
theorem yr4_28 : block (angChecks 4 a4 b4) 952 34 = true := angBlock_to_block 4 a4 b4 952 34 (by decide +kernel)
theorem yr4_29 : block (angChecks 4 a4 b4) 986 34 = true := angBlock_to_block 4 a4 b4 986 34 (by decide +kernel)
theorem yr4_30 : block (angChecks 4 a4 b4) 1020 6 = true := angBlock_to_block 4 a4 b4 1020 6 (by decide +kernel)
theorem yr4 : angularOK (ycell 4) (read a4) (read b4) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr4_0 yr4_1 rfl rfl) yr4_2 rfl rfl) yr4_3 rfl rfl) yr4_4 rfl rfl) yr4_5 rfl rfl) yr4_6 rfl rfl) yr4_7 rfl rfl) yr4_8 rfl rfl) yr4_9 rfl rfl) yr4_10 rfl rfl) yr4_11 rfl rfl) yr4_12 rfl rfl) yr4_13 rfl rfl) yr4_14 rfl rfl) yr4_15 rfl rfl) yr4_16 rfl rfl) yr4_17 rfl rfl) yr4_18 rfl rfl) yr4_19 rfl rfl) yr4_20 rfl rfl) yr4_21 rfl rfl) yr4_22 rfl rfl) yr4_23 rfl rfl) yr4_24 rfl rfl) yr4_25 rfl rfl) yr4_26 rfl rfl) yr4_27 rfl rfl) yr4_28 rfl rfl) yr4_29 rfl rfl) yr4_30 rfl rfl) (by decide +kernel)

def yv4 : PackedRows := yPacked 4
theorem yt4_0 : block (taylorOK (read b4) yv4) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 0 65 (by decide +kernel)
theorem yt4_1 : block (taylorOK (read b4) yv4) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 65 65 (by decide +kernel)
theorem yt4_2 : block (taylorOK (read b4) yv4) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 130 65 (by decide +kernel)
theorem yt4_3 : block (taylorOK (read b4) yv4) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 195 65 (by decide +kernel)
theorem yt4_4 : block (taylorOK (read b4) yv4) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 260 65 (by decide +kernel)
theorem yt4_5 : block (taylorOK (read b4) yv4) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 325 65 (by decide +kernel)
theorem yt4_6 : block (taylorOK (read b4) yv4) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 390 65 (by decide +kernel)
theorem yt4_7 : block (taylorOK (read b4) yv4) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 455 65 (by decide +kernel)
theorem yt4_8 : block (taylorOK (read b4) yv4) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 520 65 (by decide +kernel)
theorem yt4_9 : block (taylorOK (read b4) yv4) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 585 65 (by decide +kernel)
theorem yt4_10 : block (taylorOK (read b4) yv4) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 650 65 (by decide +kernel)
theorem yt4_11 : block (taylorOK (read b4) yv4) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 715 65 (by decide +kernel)
theorem yt4_12 : block (taylorOK (read b4) yv4) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 780 65 (by decide +kernel)
theorem yt4_13 : block (taylorOK (read b4) yv4) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 845 65 (by decide +kernel)
theorem yt4_14 : block (taylorOK (read b4) yv4) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 910 65 (by decide +kernel)
theorem yt4_15 : block (taylorOK (read b4) yv4) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b4 yv4 975 51 (by decide +kernel)
theorem yt4 : every (taylorOK (read b4) yv4) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt4_0 yt4_1 rfl rfl) yt4_2 rfl rfl) yt4_3 rfl rfl) yt4_4 rfl rfl) yt4_5 rfl rfl) yt4_6 rfl rfl) yt4_7 rfl rfl) yt4_8 rfl rfl) yt4_9 rfl rfl) yt4_10 rfl rfl) yt4_11 rfl rfl) yt4_12 rfl rfl) yt4_13 rfl rfl) yt4_14 rfl rfl) yt4_15 rfl rfl)
theorem yc4_0 : block (columnOK true (flip 4) yv4 ws angular4) 0 1 = true := by decide +kernel
theorem yc4_1 : block (columnOK true (flip 4) yv4 ws angular4) 1 1 = true := by decide +kernel
theorem yc4_2 : block (columnOK true (flip 4) yv4 ws angular4) 2 1 = true := by decide +kernel
theorem yc4_3 : block (columnOK true (flip 4) yv4 ws angular4) 3 1 = true := by decide +kernel
theorem yc4_4 : block (columnOK true (flip 4) yv4 ws angular4) 4 1 = true := by decide +kernel
theorem yc4_5 : block (columnOK true (flip 4) yv4 ws angular4) 5 1 = true := by decide +kernel
theorem yc4_6 : block (columnOK true (flip 4) yv4 ws angular4) 6 1 = true := by decide +kernel
theorem yc4_7 : block (columnOK true (flip 4) yv4 ws angular4) 7 1 = true := by decide +kernel
theorem yc4_8 : block (columnOK true (flip 4) yv4 ws angular4) 8 1 = true := by decide +kernel
theorem yc4_9 : block (columnOK true (flip 4) yv4 ws angular4) 9 1 = true := by decide +kernel
theorem yc4_10 : block (columnOK true (flip 4) yv4 ws angular4) 10 1 = true := by decide +kernel
theorem yc4_11 : block (columnOK true (flip 4) yv4 ws angular4) 11 1 = true := by decide +kernel
theorem yc4_12 : block (columnOK true (flip 4) yv4 ws angular4) 12 1 = true := by decide +kernel
theorem yc4_13 : block (columnOK true (flip 4) yv4 ws angular4) 13 1 = true := by decide +kernel
theorem yc4_14 : block (columnOK true (flip 4) yv4 ws angular4) 14 1 = true := by decide +kernel
theorem yc4_15 : block (columnOK true (flip 4) yv4 ws angular4) 15 1 = true := by decide +kernel
theorem yc4_16 : block (columnOK true (flip 4) yv4 ws angular4) 16 1 = true := by decide +kernel
theorem yc4_17 : block (columnOK true (flip 4) yv4 ws angular4) 17 1 = true := by decide +kernel
theorem yc4_18 : block (columnOK true (flip 4) yv4 ws angular4) 18 1 = true := by decide +kernel
theorem yc4_19 : block (columnOK true (flip 4) yv4 ws angular4) 19 1 = true := by decide +kernel
theorem yc4_20 : block (columnOK true (flip 4) yv4 ws angular4) 20 1 = true := by decide +kernel
theorem yc4_21 : block (columnOK true (flip 4) yv4 ws angular4) 21 1 = true := by decide +kernel
theorem yc4_22 : block (columnOK true (flip 4) yv4 ws angular4) 22 1 = true := by decide +kernel
theorem yc4_23 : block (columnOK true (flip 4) yv4 ws angular4) 23 1 = true := by decide +kernel
theorem yc4_24 : block (columnOK true (flip 4) yv4 ws angular4) 24 1 = true := by decide +kernel
theorem yc4_25 : block (columnOK true (flip 4) yv4 ws angular4) 25 1 = true := by decide +kernel
theorem yc4_26 : block (columnOK true (flip 4) yv4 ws angular4) 26 1 = true := by decide +kernel
theorem yc4_27 : block (columnOK true (flip 4) yv4 ws angular4) 27 1 = true := by decide +kernel
theorem yc4_28 : block (columnOK true (flip 4) yv4 ws angular4) 28 1 = true := by decide +kernel
theorem yc4_29 : block (columnOK true (flip 4) yv4 ws angular4) 29 1 = true := by decide +kernel
theorem yc4_30 : block (columnOK true (flip 4) yv4 ws angular4) 30 1 = true := by decide +kernel
theorem yc4_31 : block (columnOK true (flip 4) yv4 ws angular4) 31 1 = true := by decide +kernel
theorem yc4_32 : block (columnOK true (flip 4) yv4 ws angular4) 32 1 = true := by decide +kernel
theorem yc4_33 : block (columnOK true (flip 4) yv4 ws angular4) 33 1 = true := by decide +kernel
theorem yc4_34 : block (columnOK true (flip 4) yv4 ws angular4) 34 1 = true := by decide +kernel
theorem yc4_35 : block (columnOK true (flip 4) yv4 ws angular4) 35 1 = true := by decide +kernel
theorem yc4_36 : block (columnOK true (flip 4) yv4 ws angular4) 36 1 = true := by decide +kernel
theorem yc4_37 : block (columnOK true (flip 4) yv4 ws angular4) 37 1 = true := by decide +kernel
theorem yc4_38 : block (columnOK true (flip 4) yv4 ws angular4) 38 1 = true := by decide +kernel
theorem yc4_39 : block (columnOK true (flip 4) yv4 ws angular4) 39 1 = true := by decide +kernel
theorem yc4_40 : block (columnOK true (flip 4) yv4 ws angular4) 40 1 = true := by decide +kernel
theorem yc4_41 : block (columnOK true (flip 4) yv4 ws angular4) 41 1 = true := by decide +kernel
theorem yc4_42 : block (columnOK true (flip 4) yv4 ws angular4) 42 1 = true := by decide +kernel
theorem yc4_43 : block (columnOK true (flip 4) yv4 ws angular4) 43 1 = true := by decide +kernel
theorem yc4_44 : block (columnOK true (flip 4) yv4 ws angular4) 44 1 = true := by decide +kernel
theorem yc4_45 : block (columnOK true (flip 4) yv4 ws angular4) 45 1 = true := by decide +kernel
theorem yc4_46 : block (columnOK true (flip 4) yv4 ws angular4) 46 1 = true := by decide +kernel
theorem yc4_47 : block (columnOK true (flip 4) yv4 ws angular4) 47 1 = true := by decide +kernel
theorem yc4_48 : block (columnOK true (flip 4) yv4 ws angular4) 48 1 = true := by decide +kernel
theorem yc4_49 : block (columnOK true (flip 4) yv4 ws angular4) 49 1 = true := by decide +kernel
theorem yc4_50 : block (columnOK true (flip 4) yv4 ws angular4) 50 1 = true := by decide +kernel
theorem yc4_51 : block (columnOK true (flip 4) yv4 ws angular4) 51 1 = true := by decide +kernel
theorem yc4_52 : block (columnOK true (flip 4) yv4 ws angular4) 52 1 = true := by decide +kernel
theorem yc4_53 : block (columnOK true (flip 4) yv4 ws angular4) 53 1 = true := by decide +kernel
theorem yc4_54 : block (columnOK true (flip 4) yv4 ws angular4) 54 1 = true := by decide +kernel
theorem yc4_55 : block (columnOK true (flip 4) yv4 ws angular4) 55 1 = true := by decide +kernel
theorem yc4_56 : block (columnOK true (flip 4) yv4 ws angular4) 56 1 = true := by decide +kernel
theorem yc4_57 : block (columnOK true (flip 4) yv4 ws angular4) 57 1 = true := by decide +kernel
theorem yc4_58 : block (columnOK true (flip 4) yv4 ws angular4) 58 1 = true := by decide +kernel
theorem yc4_59 : block (columnOK true (flip 4) yv4 ws angular4) 59 1 = true := by decide +kernel
theorem yc4_60 : block (columnOK true (flip 4) yv4 ws angular4) 60 1 = true := by decide +kernel
theorem yc4 : every (columnOK true (flip 4) yv4 ws angular4) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc4_0 yc4_1 rfl rfl) yc4_2 rfl rfl) yc4_3 rfl rfl) yc4_4 rfl rfl) yc4_5 rfl rfl) yc4_6 rfl rfl) yc4_7 rfl rfl) yc4_8 rfl rfl) yc4_9 rfl rfl) yc4_10 rfl rfl) yc4_11 rfl rfl) yc4_12 rfl rfl) yc4_13 rfl rfl) yc4_14 rfl rfl) yc4_15 rfl rfl) yc4_16 rfl rfl) yc4_17 rfl rfl) yc4_18 rfl rfl) yc4_19 rfl rfl) yc4_20 rfl rfl) yc4_21 rfl rfl) yc4_22 rfl rfl) yc4_23 rfl rfl) yc4_24 rfl rfl) yc4_25 rfl rfl) yc4_26 rfl rfl) yc4_27 rfl rfl) yc4_28 rfl rfl) yc4_29 rfl rfl) yc4_30 rfl rfl) yc4_31 rfl rfl) yc4_32 rfl rfl) yc4_33 rfl rfl) yc4_34 rfl rfl) yc4_35 rfl rfl) yc4_36 rfl rfl) yc4_37 rfl rfl) yc4_38 rfl rfl) yc4_39 rfl rfl) yc4_40 rfl rfl) yc4_41 rfl rfl) yc4_42 rfl rfl) yc4_43 rfl rfl) yc4_44 rfl rfl) yc4_45 rfl rfl) yc4_46 rfl rfl) yc4_47 rfl rfl) yc4_48 rfl rfl) yc4_49 rfl rfl) yc4_50 rfl rfl) yc4_51 rfl rfl) yc4_52 rfl rfl) yc4_53 rfl rfl) yc4_54 rfl rfl) yc4_55 rfl rfl) yc4_56 rfl rfl) yc4_57 rfl rfl) yc4_58 rfl rfl) yc4_59 rfl rfl) yc4_60 rfl rfl)
theorem yl4 : link 1026 true (flip 4) (read b4) yv4 ws angular4 = true :=
  linkFull yt4 yc4 (by decide +kernel)
theorem mid4 : intermediateOK angular4 = true := by decide +kernel
theorem yc101_0 : block (columnOK true (flip 101) yv4 ws angular101) 0 1 = true := by decide +kernel
theorem yc101_1 : block (columnOK true (flip 101) yv4 ws angular101) 1 1 = true := by decide +kernel
theorem yc101_2 : block (columnOK true (flip 101) yv4 ws angular101) 2 1 = true := by decide +kernel
theorem yc101_3 : block (columnOK true (flip 101) yv4 ws angular101) 3 1 = true := by decide +kernel
theorem yc101_4 : block (columnOK true (flip 101) yv4 ws angular101) 4 1 = true := by decide +kernel
theorem yc101_5 : block (columnOK true (flip 101) yv4 ws angular101) 5 1 = true := by decide +kernel
theorem yc101_6 : block (columnOK true (flip 101) yv4 ws angular101) 6 1 = true := by decide +kernel
theorem yc101_7 : block (columnOK true (flip 101) yv4 ws angular101) 7 1 = true := by decide +kernel
theorem yc101_8 : block (columnOK true (flip 101) yv4 ws angular101) 8 1 = true := by decide +kernel
theorem yc101_9 : block (columnOK true (flip 101) yv4 ws angular101) 9 1 = true := by decide +kernel
theorem yc101_10 : block (columnOK true (flip 101) yv4 ws angular101) 10 1 = true := by decide +kernel
theorem yc101_11 : block (columnOK true (flip 101) yv4 ws angular101) 11 1 = true := by decide +kernel
theorem yc101_12 : block (columnOK true (flip 101) yv4 ws angular101) 12 1 = true := by decide +kernel
theorem yc101_13 : block (columnOK true (flip 101) yv4 ws angular101) 13 1 = true := by decide +kernel
theorem yc101_14 : block (columnOK true (flip 101) yv4 ws angular101) 14 1 = true := by decide +kernel
theorem yc101_15 : block (columnOK true (flip 101) yv4 ws angular101) 15 1 = true := by decide +kernel
theorem yc101_16 : block (columnOK true (flip 101) yv4 ws angular101) 16 1 = true := by decide +kernel
theorem yc101_17 : block (columnOK true (flip 101) yv4 ws angular101) 17 1 = true := by decide +kernel
theorem yc101_18 : block (columnOK true (flip 101) yv4 ws angular101) 18 1 = true := by decide +kernel
theorem yc101_19 : block (columnOK true (flip 101) yv4 ws angular101) 19 1 = true := by decide +kernel
theorem yc101_20 : block (columnOK true (flip 101) yv4 ws angular101) 20 1 = true := by decide +kernel
theorem yc101_21 : block (columnOK true (flip 101) yv4 ws angular101) 21 1 = true := by decide +kernel
theorem yc101_22 : block (columnOK true (flip 101) yv4 ws angular101) 22 1 = true := by decide +kernel
theorem yc101_23 : block (columnOK true (flip 101) yv4 ws angular101) 23 1 = true := by decide +kernel
theorem yc101_24 : block (columnOK true (flip 101) yv4 ws angular101) 24 1 = true := by decide +kernel
theorem yc101_25 : block (columnOK true (flip 101) yv4 ws angular101) 25 1 = true := by decide +kernel
theorem yc101_26 : block (columnOK true (flip 101) yv4 ws angular101) 26 1 = true := by decide +kernel
theorem yc101_27 : block (columnOK true (flip 101) yv4 ws angular101) 27 1 = true := by decide +kernel
theorem yc101_28 : block (columnOK true (flip 101) yv4 ws angular101) 28 1 = true := by decide +kernel
theorem yc101_29 : block (columnOK true (flip 101) yv4 ws angular101) 29 1 = true := by decide +kernel
theorem yc101_30 : block (columnOK true (flip 101) yv4 ws angular101) 30 1 = true := by decide +kernel
theorem yc101_31 : block (columnOK true (flip 101) yv4 ws angular101) 31 1 = true := by decide +kernel
theorem yc101_32 : block (columnOK true (flip 101) yv4 ws angular101) 32 1 = true := by decide +kernel
theorem yc101_33 : block (columnOK true (flip 101) yv4 ws angular101) 33 1 = true := by decide +kernel
theorem yc101_34 : block (columnOK true (flip 101) yv4 ws angular101) 34 1 = true := by decide +kernel
theorem yc101_35 : block (columnOK true (flip 101) yv4 ws angular101) 35 1 = true := by decide +kernel
theorem yc101_36 : block (columnOK true (flip 101) yv4 ws angular101) 36 1 = true := by decide +kernel
theorem yc101_37 : block (columnOK true (flip 101) yv4 ws angular101) 37 1 = true := by decide +kernel
theorem yc101_38 : block (columnOK true (flip 101) yv4 ws angular101) 38 1 = true := by decide +kernel
theorem yc101_39 : block (columnOK true (flip 101) yv4 ws angular101) 39 1 = true := by decide +kernel
theorem yc101_40 : block (columnOK true (flip 101) yv4 ws angular101) 40 1 = true := by decide +kernel
theorem yc101_41 : block (columnOK true (flip 101) yv4 ws angular101) 41 1 = true := by decide +kernel
theorem yc101_42 : block (columnOK true (flip 101) yv4 ws angular101) 42 1 = true := by decide +kernel
theorem yc101_43 : block (columnOK true (flip 101) yv4 ws angular101) 43 1 = true := by decide +kernel
theorem yc101_44 : block (columnOK true (flip 101) yv4 ws angular101) 44 1 = true := by decide +kernel
theorem yc101_45 : block (columnOK true (flip 101) yv4 ws angular101) 45 1 = true := by decide +kernel
theorem yc101_46 : block (columnOK true (flip 101) yv4 ws angular101) 46 1 = true := by decide +kernel
theorem yc101_47 : block (columnOK true (flip 101) yv4 ws angular101) 47 1 = true := by decide +kernel
theorem yc101_48 : block (columnOK true (flip 101) yv4 ws angular101) 48 1 = true := by decide +kernel
theorem yc101_49 : block (columnOK true (flip 101) yv4 ws angular101) 49 1 = true := by decide +kernel
theorem yc101_50 : block (columnOK true (flip 101) yv4 ws angular101) 50 1 = true := by decide +kernel
theorem yc101_51 : block (columnOK true (flip 101) yv4 ws angular101) 51 1 = true := by decide +kernel
theorem yc101_52 : block (columnOK true (flip 101) yv4 ws angular101) 52 1 = true := by decide +kernel
theorem yc101_53 : block (columnOK true (flip 101) yv4 ws angular101) 53 1 = true := by decide +kernel
theorem yc101_54 : block (columnOK true (flip 101) yv4 ws angular101) 54 1 = true := by decide +kernel
theorem yc101_55 : block (columnOK true (flip 101) yv4 ws angular101) 55 1 = true := by decide +kernel
theorem yc101_56 : block (columnOK true (flip 101) yv4 ws angular101) 56 1 = true := by decide +kernel
theorem yc101_57 : block (columnOK true (flip 101) yv4 ws angular101) 57 1 = true := by decide +kernel
theorem yc101_58 : block (columnOK true (flip 101) yv4 ws angular101) 58 1 = true := by decide +kernel
theorem yc101_59 : block (columnOK true (flip 101) yv4 ws angular101) 59 1 = true := by decide +kernel
theorem yc101_60 : block (columnOK true (flip 101) yv4 ws angular101) 60 1 = true := by decide +kernel
theorem yc101 : every (columnOK true (flip 101) yv4 ws angular101) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc101_0 yc101_1 rfl rfl) yc101_2 rfl rfl) yc101_3 rfl rfl) yc101_4 rfl rfl) yc101_5 rfl rfl) yc101_6 rfl rfl) yc101_7 rfl rfl) yc101_8 rfl rfl) yc101_9 rfl rfl) yc101_10 rfl rfl) yc101_11 rfl rfl) yc101_12 rfl rfl) yc101_13 rfl rfl) yc101_14 rfl rfl) yc101_15 rfl rfl) yc101_16 rfl rfl) yc101_17 rfl rfl) yc101_18 rfl rfl) yc101_19 rfl rfl) yc101_20 rfl rfl) yc101_21 rfl rfl) yc101_22 rfl rfl) yc101_23 rfl rfl) yc101_24 rfl rfl) yc101_25 rfl rfl) yc101_26 rfl rfl) yc101_27 rfl rfl) yc101_28 rfl rfl) yc101_29 rfl rfl) yc101_30 rfl rfl) yc101_31 rfl rfl) yc101_32 rfl rfl) yc101_33 rfl rfl) yc101_34 rfl rfl) yc101_35 rfl rfl) yc101_36 rfl rfl) yc101_37 rfl rfl) yc101_38 rfl rfl) yc101_39 rfl rfl) yc101_40 rfl rfl) yc101_41 rfl rfl) yc101_42 rfl rfl) yc101_43 rfl rfl) yc101_44 rfl rfl) yc101_45 rfl rfl) yc101_46 rfl rfl) yc101_47 rfl rfl) yc101_48 rfl rfl) yc101_49 rfl rfl) yc101_50 rfl rfl) yc101_51 rfl rfl) yc101_52 rfl rfl) yc101_53 rfl rfl) yc101_54 rfl rfl) yc101_55 rfl rfl) yc101_56 rfl rfl) yc101_57 rfl rfl) yc101_58 rfl rfl) yc101_59 rfl rfl) yc101_60 rfl rfl)
theorem yl101 : link 1026 true (flip 101) (read b4) yv4 ws angular101 = true :=
  linkFull yt4 yc101 (by decide +kernel)
theorem mid101 : intermediateOK angular101 = true := by decide +kernel
