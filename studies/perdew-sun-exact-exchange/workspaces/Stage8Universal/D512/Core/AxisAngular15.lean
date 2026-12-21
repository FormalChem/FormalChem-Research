import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a15 : Data := yReal 15
def b15 : Data := yImag 15
theorem yr15_0 : block (angChecks 15 a15 b15) 0 34 = true := angBlock_to_block 15 a15 b15 0 34 (by decide +kernel)
theorem yr15_1 : block (angChecks 15 a15 b15) 34 34 = true := angBlock_to_block 15 a15 b15 34 34 (by decide +kernel)
theorem yr15_2 : block (angChecks 15 a15 b15) 68 34 = true := angBlock_to_block 15 a15 b15 68 34 (by decide +kernel)
theorem yr15_3 : block (angChecks 15 a15 b15) 102 34 = true := angBlock_to_block 15 a15 b15 102 34 (by decide +kernel)
theorem yr15_4 : block (angChecks 15 a15 b15) 136 34 = true := angBlock_to_block 15 a15 b15 136 34 (by decide +kernel)
theorem yr15_5 : block (angChecks 15 a15 b15) 170 34 = true := angBlock_to_block 15 a15 b15 170 34 (by decide +kernel)
theorem yr15_6 : block (angChecks 15 a15 b15) 204 34 = true := angBlock_to_block 15 a15 b15 204 34 (by decide +kernel)
theorem yr15_7 : block (angChecks 15 a15 b15) 238 34 = true := angBlock_to_block 15 a15 b15 238 34 (by decide +kernel)
theorem yr15_8 : block (angChecks 15 a15 b15) 272 34 = true := angBlock_to_block 15 a15 b15 272 34 (by decide +kernel)
theorem yr15_9 : block (angChecks 15 a15 b15) 306 34 = true := angBlock_to_block 15 a15 b15 306 34 (by decide +kernel)
theorem yr15_10 : block (angChecks 15 a15 b15) 340 34 = true := angBlock_to_block 15 a15 b15 340 34 (by decide +kernel)
theorem yr15_11 : block (angChecks 15 a15 b15) 374 34 = true := angBlock_to_block 15 a15 b15 374 34 (by decide +kernel)
theorem yr15_12 : block (angChecks 15 a15 b15) 408 34 = true := angBlock_to_block 15 a15 b15 408 34 (by decide +kernel)
theorem yr15_13 : block (angChecks 15 a15 b15) 442 34 = true := angBlock_to_block 15 a15 b15 442 34 (by decide +kernel)
theorem yr15_14 : block (angChecks 15 a15 b15) 476 34 = true := angBlock_to_block 15 a15 b15 476 34 (by decide +kernel)
theorem yr15_15 : block (angChecks 15 a15 b15) 510 34 = true := angBlock_to_block 15 a15 b15 510 34 (by decide +kernel)
theorem yr15_16 : block (angChecks 15 a15 b15) 544 34 = true := angBlock_to_block 15 a15 b15 544 34 (by decide +kernel)
theorem yr15_17 : block (angChecks 15 a15 b15) 578 34 = true := angBlock_to_block 15 a15 b15 578 34 (by decide +kernel)
theorem yr15_18 : block (angChecks 15 a15 b15) 612 34 = true := angBlock_to_block 15 a15 b15 612 34 (by decide +kernel)
theorem yr15_19 : block (angChecks 15 a15 b15) 646 34 = true := angBlock_to_block 15 a15 b15 646 34 (by decide +kernel)
theorem yr15_20 : block (angChecks 15 a15 b15) 680 34 = true := angBlock_to_block 15 a15 b15 680 34 (by decide +kernel)
theorem yr15_21 : block (angChecks 15 a15 b15) 714 34 = true := angBlock_to_block 15 a15 b15 714 34 (by decide +kernel)
theorem yr15_22 : block (angChecks 15 a15 b15) 748 34 = true := angBlock_to_block 15 a15 b15 748 34 (by decide +kernel)
theorem yr15_23 : block (angChecks 15 a15 b15) 782 34 = true := angBlock_to_block 15 a15 b15 782 34 (by decide +kernel)
theorem yr15_24 : block (angChecks 15 a15 b15) 816 34 = true := angBlock_to_block 15 a15 b15 816 34 (by decide +kernel)
theorem yr15_25 : block (angChecks 15 a15 b15) 850 34 = true := angBlock_to_block 15 a15 b15 850 34 (by decide +kernel)
theorem yr15_26 : block (angChecks 15 a15 b15) 884 34 = true := angBlock_to_block 15 a15 b15 884 34 (by decide +kernel)
theorem yr15_27 : block (angChecks 15 a15 b15) 918 34 = true := angBlock_to_block 15 a15 b15 918 34 (by decide +kernel)
theorem yr15_28 : block (angChecks 15 a15 b15) 952 34 = true := angBlock_to_block 15 a15 b15 952 34 (by decide +kernel)
theorem yr15_29 : block (angChecks 15 a15 b15) 986 34 = true := angBlock_to_block 15 a15 b15 986 34 (by decide +kernel)
theorem yr15_30 : block (angChecks 15 a15 b15) 1020 6 = true := angBlock_to_block 15 a15 b15 1020 6 (by decide +kernel)
theorem yr15 : angularOK (ycell 15) (read a15) (read b15) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr15_0 yr15_1 rfl rfl) yr15_2 rfl rfl) yr15_3 rfl rfl) yr15_4 rfl rfl) yr15_5 rfl rfl) yr15_6 rfl rfl) yr15_7 rfl rfl) yr15_8 rfl rfl) yr15_9 rfl rfl) yr15_10 rfl rfl) yr15_11 rfl rfl) yr15_12 rfl rfl) yr15_13 rfl rfl) yr15_14 rfl rfl) yr15_15 rfl rfl) yr15_16 rfl rfl) yr15_17 rfl rfl) yr15_18 rfl rfl) yr15_19 rfl rfl) yr15_20 rfl rfl) yr15_21 rfl rfl) yr15_22 rfl rfl) yr15_23 rfl rfl) yr15_24 rfl rfl) yr15_25 rfl rfl) yr15_26 rfl rfl) yr15_27 rfl rfl) yr15_28 rfl rfl) yr15_29 rfl rfl) yr15_30 rfl rfl) (by decide +kernel)

def yv15 : PackedRows := yPacked 15
theorem yt15_0 : block (taylorOK (read b15) yv15) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 0 65 (by decide +kernel)
theorem yt15_1 : block (taylorOK (read b15) yv15) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 65 65 (by decide +kernel)
theorem yt15_2 : block (taylorOK (read b15) yv15) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 130 65 (by decide +kernel)
theorem yt15_3 : block (taylorOK (read b15) yv15) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 195 65 (by decide +kernel)
theorem yt15_4 : block (taylorOK (read b15) yv15) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 260 65 (by decide +kernel)
theorem yt15_5 : block (taylorOK (read b15) yv15) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 325 65 (by decide +kernel)
theorem yt15_6 : block (taylorOK (read b15) yv15) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 390 65 (by decide +kernel)
theorem yt15_7 : block (taylorOK (read b15) yv15) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 455 65 (by decide +kernel)
theorem yt15_8 : block (taylorOK (read b15) yv15) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 520 65 (by decide +kernel)
theorem yt15_9 : block (taylorOK (read b15) yv15) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 585 65 (by decide +kernel)
theorem yt15_10 : block (taylorOK (read b15) yv15) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 650 65 (by decide +kernel)
theorem yt15_11 : block (taylorOK (read b15) yv15) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 715 65 (by decide +kernel)
theorem yt15_12 : block (taylorOK (read b15) yv15) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 780 65 (by decide +kernel)
theorem yt15_13 : block (taylorOK (read b15) yv15) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 845 65 (by decide +kernel)
theorem yt15_14 : block (taylorOK (read b15) yv15) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 910 65 (by decide +kernel)
theorem yt15_15 : block (taylorOK (read b15) yv15) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b15 yv15 975 51 (by decide +kernel)
theorem yt15 : every (taylorOK (read b15) yv15) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt15_0 yt15_1 rfl rfl) yt15_2 rfl rfl) yt15_3 rfl rfl) yt15_4 rfl rfl) yt15_5 rfl rfl) yt15_6 rfl rfl) yt15_7 rfl rfl) yt15_8 rfl rfl) yt15_9 rfl rfl) yt15_10 rfl rfl) yt15_11 rfl rfl) yt15_12 rfl rfl) yt15_13 rfl rfl) yt15_14 rfl rfl) yt15_15 rfl rfl)
theorem yc15_0 : block (columnOK true (flip 15) yv15 ws angular15) 0 1 = true := by decide +kernel
theorem yc15_1 : block (columnOK true (flip 15) yv15 ws angular15) 1 1 = true := by decide +kernel
theorem yc15_2 : block (columnOK true (flip 15) yv15 ws angular15) 2 1 = true := by decide +kernel
theorem yc15_3 : block (columnOK true (flip 15) yv15 ws angular15) 3 1 = true := by decide +kernel
theorem yc15_4 : block (columnOK true (flip 15) yv15 ws angular15) 4 1 = true := by decide +kernel
theorem yc15_5 : block (columnOK true (flip 15) yv15 ws angular15) 5 1 = true := by decide +kernel
theorem yc15_6 : block (columnOK true (flip 15) yv15 ws angular15) 6 1 = true := by decide +kernel
theorem yc15_7 : block (columnOK true (flip 15) yv15 ws angular15) 7 1 = true := by decide +kernel
theorem yc15_8 : block (columnOK true (flip 15) yv15 ws angular15) 8 1 = true := by decide +kernel
theorem yc15_9 : block (columnOK true (flip 15) yv15 ws angular15) 9 1 = true := by decide +kernel
theorem yc15_10 : block (columnOK true (flip 15) yv15 ws angular15) 10 1 = true := by decide +kernel
theorem yc15_11 : block (columnOK true (flip 15) yv15 ws angular15) 11 1 = true := by decide +kernel
theorem yc15_12 : block (columnOK true (flip 15) yv15 ws angular15) 12 1 = true := by decide +kernel
theorem yc15_13 : block (columnOK true (flip 15) yv15 ws angular15) 13 1 = true := by decide +kernel
theorem yc15_14 : block (columnOK true (flip 15) yv15 ws angular15) 14 1 = true := by decide +kernel
theorem yc15_15 : block (columnOK true (flip 15) yv15 ws angular15) 15 1 = true := by decide +kernel
theorem yc15_16 : block (columnOK true (flip 15) yv15 ws angular15) 16 1 = true := by decide +kernel
theorem yc15_17 : block (columnOK true (flip 15) yv15 ws angular15) 17 1 = true := by decide +kernel
theorem yc15_18 : block (columnOK true (flip 15) yv15 ws angular15) 18 1 = true := by decide +kernel
theorem yc15_19 : block (columnOK true (flip 15) yv15 ws angular15) 19 1 = true := by decide +kernel
theorem yc15_20 : block (columnOK true (flip 15) yv15 ws angular15) 20 1 = true := by decide +kernel
theorem yc15_21 : block (columnOK true (flip 15) yv15 ws angular15) 21 1 = true := by decide +kernel
theorem yc15_22 : block (columnOK true (flip 15) yv15 ws angular15) 22 1 = true := by decide +kernel
theorem yc15_23 : block (columnOK true (flip 15) yv15 ws angular15) 23 1 = true := by decide +kernel
theorem yc15_24 : block (columnOK true (flip 15) yv15 ws angular15) 24 1 = true := by decide +kernel
theorem yc15_25 : block (columnOK true (flip 15) yv15 ws angular15) 25 1 = true := by decide +kernel
theorem yc15_26 : block (columnOK true (flip 15) yv15 ws angular15) 26 1 = true := by decide +kernel
theorem yc15_27 : block (columnOK true (flip 15) yv15 ws angular15) 27 1 = true := by decide +kernel
theorem yc15_28 : block (columnOK true (flip 15) yv15 ws angular15) 28 1 = true := by decide +kernel
theorem yc15_29 : block (columnOK true (flip 15) yv15 ws angular15) 29 1 = true := by decide +kernel
theorem yc15_30 : block (columnOK true (flip 15) yv15 ws angular15) 30 1 = true := by decide +kernel
theorem yc15_31 : block (columnOK true (flip 15) yv15 ws angular15) 31 1 = true := by decide +kernel
theorem yc15_32 : block (columnOK true (flip 15) yv15 ws angular15) 32 1 = true := by decide +kernel
theorem yc15_33 : block (columnOK true (flip 15) yv15 ws angular15) 33 1 = true := by decide +kernel
theorem yc15_34 : block (columnOK true (flip 15) yv15 ws angular15) 34 1 = true := by decide +kernel
theorem yc15_35 : block (columnOK true (flip 15) yv15 ws angular15) 35 1 = true := by decide +kernel
theorem yc15_36 : block (columnOK true (flip 15) yv15 ws angular15) 36 1 = true := by decide +kernel
theorem yc15_37 : block (columnOK true (flip 15) yv15 ws angular15) 37 1 = true := by decide +kernel
theorem yc15_38 : block (columnOK true (flip 15) yv15 ws angular15) 38 1 = true := by decide +kernel
theorem yc15_39 : block (columnOK true (flip 15) yv15 ws angular15) 39 1 = true := by decide +kernel
theorem yc15_40 : block (columnOK true (flip 15) yv15 ws angular15) 40 1 = true := by decide +kernel
theorem yc15_41 : block (columnOK true (flip 15) yv15 ws angular15) 41 1 = true := by decide +kernel
theorem yc15_42 : block (columnOK true (flip 15) yv15 ws angular15) 42 1 = true := by decide +kernel
theorem yc15_43 : block (columnOK true (flip 15) yv15 ws angular15) 43 1 = true := by decide +kernel
theorem yc15_44 : block (columnOK true (flip 15) yv15 ws angular15) 44 1 = true := by decide +kernel
theorem yc15_45 : block (columnOK true (flip 15) yv15 ws angular15) 45 1 = true := by decide +kernel
theorem yc15_46 : block (columnOK true (flip 15) yv15 ws angular15) 46 1 = true := by decide +kernel
theorem yc15_47 : block (columnOK true (flip 15) yv15 ws angular15) 47 1 = true := by decide +kernel
theorem yc15_48 : block (columnOK true (flip 15) yv15 ws angular15) 48 1 = true := by decide +kernel
theorem yc15_49 : block (columnOK true (flip 15) yv15 ws angular15) 49 1 = true := by decide +kernel
theorem yc15_50 : block (columnOK true (flip 15) yv15 ws angular15) 50 1 = true := by decide +kernel
theorem yc15_51 : block (columnOK true (flip 15) yv15 ws angular15) 51 1 = true := by decide +kernel
theorem yc15_52 : block (columnOK true (flip 15) yv15 ws angular15) 52 1 = true := by decide +kernel
theorem yc15_53 : block (columnOK true (flip 15) yv15 ws angular15) 53 1 = true := by decide +kernel
theorem yc15_54 : block (columnOK true (flip 15) yv15 ws angular15) 54 1 = true := by decide +kernel
theorem yc15_55 : block (columnOK true (flip 15) yv15 ws angular15) 55 1 = true := by decide +kernel
theorem yc15_56 : block (columnOK true (flip 15) yv15 ws angular15) 56 1 = true := by decide +kernel
theorem yc15_57 : block (columnOK true (flip 15) yv15 ws angular15) 57 1 = true := by decide +kernel
theorem yc15_58 : block (columnOK true (flip 15) yv15 ws angular15) 58 1 = true := by decide +kernel
theorem yc15_59 : block (columnOK true (flip 15) yv15 ws angular15) 59 1 = true := by decide +kernel
theorem yc15_60 : block (columnOK true (flip 15) yv15 ws angular15) 60 1 = true := by decide +kernel
theorem yc15 : every (columnOK true (flip 15) yv15 ws angular15) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc15_0 yc15_1 rfl rfl) yc15_2 rfl rfl) yc15_3 rfl rfl) yc15_4 rfl rfl) yc15_5 rfl rfl) yc15_6 rfl rfl) yc15_7 rfl rfl) yc15_8 rfl rfl) yc15_9 rfl rfl) yc15_10 rfl rfl) yc15_11 rfl rfl) yc15_12 rfl rfl) yc15_13 rfl rfl) yc15_14 rfl rfl) yc15_15 rfl rfl) yc15_16 rfl rfl) yc15_17 rfl rfl) yc15_18 rfl rfl) yc15_19 rfl rfl) yc15_20 rfl rfl) yc15_21 rfl rfl) yc15_22 rfl rfl) yc15_23 rfl rfl) yc15_24 rfl rfl) yc15_25 rfl rfl) yc15_26 rfl rfl) yc15_27 rfl rfl) yc15_28 rfl rfl) yc15_29 rfl rfl) yc15_30 rfl rfl) yc15_31 rfl rfl) yc15_32 rfl rfl) yc15_33 rfl rfl) yc15_34 rfl rfl) yc15_35 rfl rfl) yc15_36 rfl rfl) yc15_37 rfl rfl) yc15_38 rfl rfl) yc15_39 rfl rfl) yc15_40 rfl rfl) yc15_41 rfl rfl) yc15_42 rfl rfl) yc15_43 rfl rfl) yc15_44 rfl rfl) yc15_45 rfl rfl) yc15_46 rfl rfl) yc15_47 rfl rfl) yc15_48 rfl rfl) yc15_49 rfl rfl) yc15_50 rfl rfl) yc15_51 rfl rfl) yc15_52 rfl rfl) yc15_53 rfl rfl) yc15_54 rfl rfl) yc15_55 rfl rfl) yc15_56 rfl rfl) yc15_57 rfl rfl) yc15_58 rfl rfl) yc15_59 rfl rfl) yc15_60 rfl rfl)
theorem yl15 : link 1026 true (flip 15) (read b15) yv15 ws angular15 = true :=
  linkFull yt15 yc15 (by decide +kernel)
theorem mid15 : intermediateOK angular15 = true := by decide +kernel
theorem yc112_0 : block (columnOK true (flip 112) yv15 ws angular112) 0 1 = true := by decide +kernel
theorem yc112_1 : block (columnOK true (flip 112) yv15 ws angular112) 1 1 = true := by decide +kernel
theorem yc112_2 : block (columnOK true (flip 112) yv15 ws angular112) 2 1 = true := by decide +kernel
theorem yc112_3 : block (columnOK true (flip 112) yv15 ws angular112) 3 1 = true := by decide +kernel
theorem yc112_4 : block (columnOK true (flip 112) yv15 ws angular112) 4 1 = true := by decide +kernel
theorem yc112_5 : block (columnOK true (flip 112) yv15 ws angular112) 5 1 = true := by decide +kernel
theorem yc112_6 : block (columnOK true (flip 112) yv15 ws angular112) 6 1 = true := by decide +kernel
theorem yc112_7 : block (columnOK true (flip 112) yv15 ws angular112) 7 1 = true := by decide +kernel
theorem yc112_8 : block (columnOK true (flip 112) yv15 ws angular112) 8 1 = true := by decide +kernel
theorem yc112_9 : block (columnOK true (flip 112) yv15 ws angular112) 9 1 = true := by decide +kernel
theorem yc112_10 : block (columnOK true (flip 112) yv15 ws angular112) 10 1 = true := by decide +kernel
theorem yc112_11 : block (columnOK true (flip 112) yv15 ws angular112) 11 1 = true := by decide +kernel
theorem yc112_12 : block (columnOK true (flip 112) yv15 ws angular112) 12 1 = true := by decide +kernel
theorem yc112_13 : block (columnOK true (flip 112) yv15 ws angular112) 13 1 = true := by decide +kernel
theorem yc112_14 : block (columnOK true (flip 112) yv15 ws angular112) 14 1 = true := by decide +kernel
theorem yc112_15 : block (columnOK true (flip 112) yv15 ws angular112) 15 1 = true := by decide +kernel
theorem yc112_16 : block (columnOK true (flip 112) yv15 ws angular112) 16 1 = true := by decide +kernel
theorem yc112_17 : block (columnOK true (flip 112) yv15 ws angular112) 17 1 = true := by decide +kernel
theorem yc112_18 : block (columnOK true (flip 112) yv15 ws angular112) 18 1 = true := by decide +kernel
theorem yc112_19 : block (columnOK true (flip 112) yv15 ws angular112) 19 1 = true := by decide +kernel
theorem yc112_20 : block (columnOK true (flip 112) yv15 ws angular112) 20 1 = true := by decide +kernel
theorem yc112_21 : block (columnOK true (flip 112) yv15 ws angular112) 21 1 = true := by decide +kernel
theorem yc112_22 : block (columnOK true (flip 112) yv15 ws angular112) 22 1 = true := by decide +kernel
theorem yc112_23 : block (columnOK true (flip 112) yv15 ws angular112) 23 1 = true := by decide +kernel
theorem yc112_24 : block (columnOK true (flip 112) yv15 ws angular112) 24 1 = true := by decide +kernel
theorem yc112_25 : block (columnOK true (flip 112) yv15 ws angular112) 25 1 = true := by decide +kernel
theorem yc112_26 : block (columnOK true (flip 112) yv15 ws angular112) 26 1 = true := by decide +kernel
theorem yc112_27 : block (columnOK true (flip 112) yv15 ws angular112) 27 1 = true := by decide +kernel
theorem yc112_28 : block (columnOK true (flip 112) yv15 ws angular112) 28 1 = true := by decide +kernel
theorem yc112_29 : block (columnOK true (flip 112) yv15 ws angular112) 29 1 = true := by decide +kernel
theorem yc112_30 : block (columnOK true (flip 112) yv15 ws angular112) 30 1 = true := by decide +kernel
theorem yc112_31 : block (columnOK true (flip 112) yv15 ws angular112) 31 1 = true := by decide +kernel
theorem yc112_32 : block (columnOK true (flip 112) yv15 ws angular112) 32 1 = true := by decide +kernel
theorem yc112_33 : block (columnOK true (flip 112) yv15 ws angular112) 33 1 = true := by decide +kernel
theorem yc112_34 : block (columnOK true (flip 112) yv15 ws angular112) 34 1 = true := by decide +kernel
theorem yc112_35 : block (columnOK true (flip 112) yv15 ws angular112) 35 1 = true := by decide +kernel
theorem yc112_36 : block (columnOK true (flip 112) yv15 ws angular112) 36 1 = true := by decide +kernel
theorem yc112_37 : block (columnOK true (flip 112) yv15 ws angular112) 37 1 = true := by decide +kernel
theorem yc112_38 : block (columnOK true (flip 112) yv15 ws angular112) 38 1 = true := by decide +kernel
theorem yc112_39 : block (columnOK true (flip 112) yv15 ws angular112) 39 1 = true := by decide +kernel
theorem yc112_40 : block (columnOK true (flip 112) yv15 ws angular112) 40 1 = true := by decide +kernel
theorem yc112_41 : block (columnOK true (flip 112) yv15 ws angular112) 41 1 = true := by decide +kernel
theorem yc112_42 : block (columnOK true (flip 112) yv15 ws angular112) 42 1 = true := by decide +kernel
theorem yc112_43 : block (columnOK true (flip 112) yv15 ws angular112) 43 1 = true := by decide +kernel
theorem yc112_44 : block (columnOK true (flip 112) yv15 ws angular112) 44 1 = true := by decide +kernel
theorem yc112_45 : block (columnOK true (flip 112) yv15 ws angular112) 45 1 = true := by decide +kernel
theorem yc112_46 : block (columnOK true (flip 112) yv15 ws angular112) 46 1 = true := by decide +kernel
theorem yc112_47 : block (columnOK true (flip 112) yv15 ws angular112) 47 1 = true := by decide +kernel
theorem yc112_48 : block (columnOK true (flip 112) yv15 ws angular112) 48 1 = true := by decide +kernel
theorem yc112_49 : block (columnOK true (flip 112) yv15 ws angular112) 49 1 = true := by decide +kernel
theorem yc112_50 : block (columnOK true (flip 112) yv15 ws angular112) 50 1 = true := by decide +kernel
theorem yc112_51 : block (columnOK true (flip 112) yv15 ws angular112) 51 1 = true := by decide +kernel
theorem yc112_52 : block (columnOK true (flip 112) yv15 ws angular112) 52 1 = true := by decide +kernel
theorem yc112_53 : block (columnOK true (flip 112) yv15 ws angular112) 53 1 = true := by decide +kernel
theorem yc112_54 : block (columnOK true (flip 112) yv15 ws angular112) 54 1 = true := by decide +kernel
theorem yc112_55 : block (columnOK true (flip 112) yv15 ws angular112) 55 1 = true := by decide +kernel
theorem yc112_56 : block (columnOK true (flip 112) yv15 ws angular112) 56 1 = true := by decide +kernel
theorem yc112_57 : block (columnOK true (flip 112) yv15 ws angular112) 57 1 = true := by decide +kernel
theorem yc112_58 : block (columnOK true (flip 112) yv15 ws angular112) 58 1 = true := by decide +kernel
theorem yc112_59 : block (columnOK true (flip 112) yv15 ws angular112) 59 1 = true := by decide +kernel
theorem yc112_60 : block (columnOK true (flip 112) yv15 ws angular112) 60 1 = true := by decide +kernel
theorem yc112 : every (columnOK true (flip 112) yv15 ws angular112) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc112_0 yc112_1 rfl rfl) yc112_2 rfl rfl) yc112_3 rfl rfl) yc112_4 rfl rfl) yc112_5 rfl rfl) yc112_6 rfl rfl) yc112_7 rfl rfl) yc112_8 rfl rfl) yc112_9 rfl rfl) yc112_10 rfl rfl) yc112_11 rfl rfl) yc112_12 rfl rfl) yc112_13 rfl rfl) yc112_14 rfl rfl) yc112_15 rfl rfl) yc112_16 rfl rfl) yc112_17 rfl rfl) yc112_18 rfl rfl) yc112_19 rfl rfl) yc112_20 rfl rfl) yc112_21 rfl rfl) yc112_22 rfl rfl) yc112_23 rfl rfl) yc112_24 rfl rfl) yc112_25 rfl rfl) yc112_26 rfl rfl) yc112_27 rfl rfl) yc112_28 rfl rfl) yc112_29 rfl rfl) yc112_30 rfl rfl) yc112_31 rfl rfl) yc112_32 rfl rfl) yc112_33 rfl rfl) yc112_34 rfl rfl) yc112_35 rfl rfl) yc112_36 rfl rfl) yc112_37 rfl rfl) yc112_38 rfl rfl) yc112_39 rfl rfl) yc112_40 rfl rfl) yc112_41 rfl rfl) yc112_42 rfl rfl) yc112_43 rfl rfl) yc112_44 rfl rfl) yc112_45 rfl rfl) yc112_46 rfl rfl) yc112_47 rfl rfl) yc112_48 rfl rfl) yc112_49 rfl rfl) yc112_50 rfl rfl) yc112_51 rfl rfl) yc112_52 rfl rfl) yc112_53 rfl rfl) yc112_54 rfl rfl) yc112_55 rfl rfl) yc112_56 rfl rfl) yc112_57 rfl rfl) yc112_58 rfl rfl) yc112_59 rfl rfl) yc112_60 rfl rfl)
theorem yl112 : link 1026 true (flip 112) (read b15) yv15 ws angular112 = true :=
  linkFull yt15 yc112 (by decide +kernel)
theorem mid112 : intermediateOK angular112 = true := by decide +kernel
