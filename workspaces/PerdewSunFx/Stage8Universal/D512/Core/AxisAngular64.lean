import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a64 : Data := yReal 64
def b64 : Data := yImag 64
theorem yr64_0 : block (angChecks 64 a64 b64) 0 34 = true := angBlock_to_block 64 a64 b64 0 34 (by decide +kernel)
theorem yr64_1 : block (angChecks 64 a64 b64) 34 34 = true := angBlock_to_block 64 a64 b64 34 34 (by decide +kernel)
theorem yr64_2 : block (angChecks 64 a64 b64) 68 34 = true := angBlock_to_block 64 a64 b64 68 34 (by decide +kernel)
theorem yr64_3 : block (angChecks 64 a64 b64) 102 34 = true := angBlock_to_block 64 a64 b64 102 34 (by decide +kernel)
theorem yr64_4 : block (angChecks 64 a64 b64) 136 34 = true := angBlock_to_block 64 a64 b64 136 34 (by decide +kernel)
theorem yr64_5 : block (angChecks 64 a64 b64) 170 34 = true := angBlock_to_block 64 a64 b64 170 34 (by decide +kernel)
theorem yr64_6 : block (angChecks 64 a64 b64) 204 34 = true := angBlock_to_block 64 a64 b64 204 34 (by decide +kernel)
theorem yr64_7 : block (angChecks 64 a64 b64) 238 34 = true := angBlock_to_block 64 a64 b64 238 34 (by decide +kernel)
theorem yr64_8 : block (angChecks 64 a64 b64) 272 34 = true := angBlock_to_block 64 a64 b64 272 34 (by decide +kernel)
theorem yr64_9 : block (angChecks 64 a64 b64) 306 34 = true := angBlock_to_block 64 a64 b64 306 34 (by decide +kernel)
theorem yr64_10 : block (angChecks 64 a64 b64) 340 34 = true := angBlock_to_block 64 a64 b64 340 34 (by decide +kernel)
theorem yr64_11 : block (angChecks 64 a64 b64) 374 34 = true := angBlock_to_block 64 a64 b64 374 34 (by decide +kernel)
theorem yr64_12 : block (angChecks 64 a64 b64) 408 34 = true := angBlock_to_block 64 a64 b64 408 34 (by decide +kernel)
theorem yr64_13 : block (angChecks 64 a64 b64) 442 34 = true := angBlock_to_block 64 a64 b64 442 34 (by decide +kernel)
theorem yr64_14 : block (angChecks 64 a64 b64) 476 34 = true := angBlock_to_block 64 a64 b64 476 34 (by decide +kernel)
theorem yr64_15 : block (angChecks 64 a64 b64) 510 34 = true := angBlock_to_block 64 a64 b64 510 34 (by decide +kernel)
theorem yr64_16 : block (angChecks 64 a64 b64) 544 34 = true := angBlock_to_block 64 a64 b64 544 34 (by decide +kernel)
theorem yr64_17 : block (angChecks 64 a64 b64) 578 34 = true := angBlock_to_block 64 a64 b64 578 34 (by decide +kernel)
theorem yr64_18 : block (angChecks 64 a64 b64) 612 34 = true := angBlock_to_block 64 a64 b64 612 34 (by decide +kernel)
theorem yr64_19 : block (angChecks 64 a64 b64) 646 34 = true := angBlock_to_block 64 a64 b64 646 34 (by decide +kernel)
theorem yr64_20 : block (angChecks 64 a64 b64) 680 34 = true := angBlock_to_block 64 a64 b64 680 34 (by decide +kernel)
theorem yr64_21 : block (angChecks 64 a64 b64) 714 34 = true := angBlock_to_block 64 a64 b64 714 34 (by decide +kernel)
theorem yr64_22 : block (angChecks 64 a64 b64) 748 34 = true := angBlock_to_block 64 a64 b64 748 34 (by decide +kernel)
theorem yr64_23 : block (angChecks 64 a64 b64) 782 34 = true := angBlock_to_block 64 a64 b64 782 34 (by decide +kernel)
theorem yr64_24 : block (angChecks 64 a64 b64) 816 34 = true := angBlock_to_block 64 a64 b64 816 34 (by decide +kernel)
theorem yr64_25 : block (angChecks 64 a64 b64) 850 34 = true := angBlock_to_block 64 a64 b64 850 34 (by decide +kernel)
theorem yr64_26 : block (angChecks 64 a64 b64) 884 34 = true := angBlock_to_block 64 a64 b64 884 34 (by decide +kernel)
theorem yr64_27 : block (angChecks 64 a64 b64) 918 34 = true := angBlock_to_block 64 a64 b64 918 34 (by decide +kernel)
theorem yr64_28 : block (angChecks 64 a64 b64) 952 34 = true := angBlock_to_block 64 a64 b64 952 34 (by decide +kernel)
theorem yr64_29 : block (angChecks 64 a64 b64) 986 34 = true := angBlock_to_block 64 a64 b64 986 34 (by decide +kernel)
theorem yr64_30 : block (angChecks 64 a64 b64) 1020 6 = true := angBlock_to_block 64 a64 b64 1020 6 (by decide +kernel)
theorem yr64 : angularOK (ycell 64) (read a64) (read b64) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr64_0 yr64_1 rfl rfl) yr64_2 rfl rfl) yr64_3 rfl rfl) yr64_4 rfl rfl) yr64_5 rfl rfl) yr64_6 rfl rfl) yr64_7 rfl rfl) yr64_8 rfl rfl) yr64_9 rfl rfl) yr64_10 rfl rfl) yr64_11 rfl rfl) yr64_12 rfl rfl) yr64_13 rfl rfl) yr64_14 rfl rfl) yr64_15 rfl rfl) yr64_16 rfl rfl) yr64_17 rfl rfl) yr64_18 rfl rfl) yr64_19 rfl rfl) yr64_20 rfl rfl) yr64_21 rfl rfl) yr64_22 rfl rfl) yr64_23 rfl rfl) yr64_24 rfl rfl) yr64_25 rfl rfl) yr64_26 rfl rfl) yr64_27 rfl rfl) yr64_28 rfl rfl) yr64_29 rfl rfl) yr64_30 rfl rfl) (by decide +kernel)

def yv64 : PackedRows := yPacked 64
theorem yt64_0 : block (taylorOK (read b64) yv64) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 0 65 (by decide +kernel)
theorem yt64_1 : block (taylorOK (read b64) yv64) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 65 65 (by decide +kernel)
theorem yt64_2 : block (taylorOK (read b64) yv64) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 130 65 (by decide +kernel)
theorem yt64_3 : block (taylorOK (read b64) yv64) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 195 65 (by decide +kernel)
theorem yt64_4 : block (taylorOK (read b64) yv64) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 260 65 (by decide +kernel)
theorem yt64_5 : block (taylorOK (read b64) yv64) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 325 65 (by decide +kernel)
theorem yt64_6 : block (taylorOK (read b64) yv64) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 390 65 (by decide +kernel)
theorem yt64_7 : block (taylorOK (read b64) yv64) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 455 65 (by decide +kernel)
theorem yt64_8 : block (taylorOK (read b64) yv64) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 520 65 (by decide +kernel)
theorem yt64_9 : block (taylorOK (read b64) yv64) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 585 65 (by decide +kernel)
theorem yt64_10 : block (taylorOK (read b64) yv64) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 650 65 (by decide +kernel)
theorem yt64_11 : block (taylorOK (read b64) yv64) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 715 65 (by decide +kernel)
theorem yt64_12 : block (taylorOK (read b64) yv64) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 780 65 (by decide +kernel)
theorem yt64_13 : block (taylorOK (read b64) yv64) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 845 65 (by decide +kernel)
theorem yt64_14 : block (taylorOK (read b64) yv64) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 910 65 (by decide +kernel)
theorem yt64_15 : block (taylorOK (read b64) yv64) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b64 yv64 975 51 (by decide +kernel)
theorem yt64 : every (taylorOK (read b64) yv64) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt64_0 yt64_1 rfl rfl) yt64_2 rfl rfl) yt64_3 rfl rfl) yt64_4 rfl rfl) yt64_5 rfl rfl) yt64_6 rfl rfl) yt64_7 rfl rfl) yt64_8 rfl rfl) yt64_9 rfl rfl) yt64_10 rfl rfl) yt64_11 rfl rfl) yt64_12 rfl rfl) yt64_13 rfl rfl) yt64_14 rfl rfl) yt64_15 rfl rfl)
theorem yc64_0 : block (columnOK true (flip 64) yv64 ws angular64) 0 1 = true := by decide +kernel
theorem yc64_1 : block (columnOK true (flip 64) yv64 ws angular64) 1 1 = true := by decide +kernel
theorem yc64_2 : block (columnOK true (flip 64) yv64 ws angular64) 2 1 = true := by decide +kernel
theorem yc64_3 : block (columnOK true (flip 64) yv64 ws angular64) 3 1 = true := by decide +kernel
theorem yc64_4 : block (columnOK true (flip 64) yv64 ws angular64) 4 1 = true := by decide +kernel
theorem yc64_5 : block (columnOK true (flip 64) yv64 ws angular64) 5 1 = true := by decide +kernel
theorem yc64_6 : block (columnOK true (flip 64) yv64 ws angular64) 6 1 = true := by decide +kernel
theorem yc64_7 : block (columnOK true (flip 64) yv64 ws angular64) 7 1 = true := by decide +kernel
theorem yc64_8 : block (columnOK true (flip 64) yv64 ws angular64) 8 1 = true := by decide +kernel
theorem yc64_9 : block (columnOK true (flip 64) yv64 ws angular64) 9 1 = true := by decide +kernel
theorem yc64_10 : block (columnOK true (flip 64) yv64 ws angular64) 10 1 = true := by decide +kernel
theorem yc64_11 : block (columnOK true (flip 64) yv64 ws angular64) 11 1 = true := by decide +kernel
theorem yc64_12 : block (columnOK true (flip 64) yv64 ws angular64) 12 1 = true := by decide +kernel
theorem yc64_13 : block (columnOK true (flip 64) yv64 ws angular64) 13 1 = true := by decide +kernel
theorem yc64_14 : block (columnOK true (flip 64) yv64 ws angular64) 14 1 = true := by decide +kernel
theorem yc64_15 : block (columnOK true (flip 64) yv64 ws angular64) 15 1 = true := by decide +kernel
theorem yc64_16 : block (columnOK true (flip 64) yv64 ws angular64) 16 1 = true := by decide +kernel
theorem yc64_17 : block (columnOK true (flip 64) yv64 ws angular64) 17 1 = true := by decide +kernel
theorem yc64_18 : block (columnOK true (flip 64) yv64 ws angular64) 18 1 = true := by decide +kernel
theorem yc64_19 : block (columnOK true (flip 64) yv64 ws angular64) 19 1 = true := by decide +kernel
theorem yc64_20 : block (columnOK true (flip 64) yv64 ws angular64) 20 1 = true := by decide +kernel
theorem yc64_21 : block (columnOK true (flip 64) yv64 ws angular64) 21 1 = true := by decide +kernel
theorem yc64_22 : block (columnOK true (flip 64) yv64 ws angular64) 22 1 = true := by decide +kernel
theorem yc64_23 : block (columnOK true (flip 64) yv64 ws angular64) 23 1 = true := by decide +kernel
theorem yc64_24 : block (columnOK true (flip 64) yv64 ws angular64) 24 1 = true := by decide +kernel
theorem yc64_25 : block (columnOK true (flip 64) yv64 ws angular64) 25 1 = true := by decide +kernel
theorem yc64_26 : block (columnOK true (flip 64) yv64 ws angular64) 26 1 = true := by decide +kernel
theorem yc64_27 : block (columnOK true (flip 64) yv64 ws angular64) 27 1 = true := by decide +kernel
theorem yc64_28 : block (columnOK true (flip 64) yv64 ws angular64) 28 1 = true := by decide +kernel
theorem yc64_29 : block (columnOK true (flip 64) yv64 ws angular64) 29 1 = true := by decide +kernel
theorem yc64_30 : block (columnOK true (flip 64) yv64 ws angular64) 30 1 = true := by decide +kernel
theorem yc64_31 : block (columnOK true (flip 64) yv64 ws angular64) 31 1 = true := by decide +kernel
theorem yc64_32 : block (columnOK true (flip 64) yv64 ws angular64) 32 1 = true := by decide +kernel
theorem yc64_33 : block (columnOK true (flip 64) yv64 ws angular64) 33 1 = true := by decide +kernel
theorem yc64_34 : block (columnOK true (flip 64) yv64 ws angular64) 34 1 = true := by decide +kernel
theorem yc64_35 : block (columnOK true (flip 64) yv64 ws angular64) 35 1 = true := by decide +kernel
theorem yc64_36 : block (columnOK true (flip 64) yv64 ws angular64) 36 1 = true := by decide +kernel
theorem yc64_37 : block (columnOK true (flip 64) yv64 ws angular64) 37 1 = true := by decide +kernel
theorem yc64_38 : block (columnOK true (flip 64) yv64 ws angular64) 38 1 = true := by decide +kernel
theorem yc64_39 : block (columnOK true (flip 64) yv64 ws angular64) 39 1 = true := by decide +kernel
theorem yc64_40 : block (columnOK true (flip 64) yv64 ws angular64) 40 1 = true := by decide +kernel
theorem yc64_41 : block (columnOK true (flip 64) yv64 ws angular64) 41 1 = true := by decide +kernel
theorem yc64_42 : block (columnOK true (flip 64) yv64 ws angular64) 42 1 = true := by decide +kernel
theorem yc64_43 : block (columnOK true (flip 64) yv64 ws angular64) 43 1 = true := by decide +kernel
theorem yc64_44 : block (columnOK true (flip 64) yv64 ws angular64) 44 1 = true := by decide +kernel
theorem yc64_45 : block (columnOK true (flip 64) yv64 ws angular64) 45 1 = true := by decide +kernel
theorem yc64_46 : block (columnOK true (flip 64) yv64 ws angular64) 46 1 = true := by decide +kernel
theorem yc64_47 : block (columnOK true (flip 64) yv64 ws angular64) 47 1 = true := by decide +kernel
theorem yc64_48 : block (columnOK true (flip 64) yv64 ws angular64) 48 1 = true := by decide +kernel
theorem yc64_49 : block (columnOK true (flip 64) yv64 ws angular64) 49 1 = true := by decide +kernel
theorem yc64_50 : block (columnOK true (flip 64) yv64 ws angular64) 50 1 = true := by decide +kernel
theorem yc64_51 : block (columnOK true (flip 64) yv64 ws angular64) 51 1 = true := by decide +kernel
theorem yc64_52 : block (columnOK true (flip 64) yv64 ws angular64) 52 1 = true := by decide +kernel
theorem yc64_53 : block (columnOK true (flip 64) yv64 ws angular64) 53 1 = true := by decide +kernel
theorem yc64_54 : block (columnOK true (flip 64) yv64 ws angular64) 54 1 = true := by decide +kernel
theorem yc64_55 : block (columnOK true (flip 64) yv64 ws angular64) 55 1 = true := by decide +kernel
theorem yc64_56 : block (columnOK true (flip 64) yv64 ws angular64) 56 1 = true := by decide +kernel
theorem yc64_57 : block (columnOK true (flip 64) yv64 ws angular64) 57 1 = true := by decide +kernel
theorem yc64_58 : block (columnOK true (flip 64) yv64 ws angular64) 58 1 = true := by decide +kernel
theorem yc64_59 : block (columnOK true (flip 64) yv64 ws angular64) 59 1 = true := by decide +kernel
theorem yc64_60 : block (columnOK true (flip 64) yv64 ws angular64) 60 1 = true := by decide +kernel
theorem yc64 : every (columnOK true (flip 64) yv64 ws angular64) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc64_0 yc64_1 rfl rfl) yc64_2 rfl rfl) yc64_3 rfl rfl) yc64_4 rfl rfl) yc64_5 rfl rfl) yc64_6 rfl rfl) yc64_7 rfl rfl) yc64_8 rfl rfl) yc64_9 rfl rfl) yc64_10 rfl rfl) yc64_11 rfl rfl) yc64_12 rfl rfl) yc64_13 rfl rfl) yc64_14 rfl rfl) yc64_15 rfl rfl) yc64_16 rfl rfl) yc64_17 rfl rfl) yc64_18 rfl rfl) yc64_19 rfl rfl) yc64_20 rfl rfl) yc64_21 rfl rfl) yc64_22 rfl rfl) yc64_23 rfl rfl) yc64_24 rfl rfl) yc64_25 rfl rfl) yc64_26 rfl rfl) yc64_27 rfl rfl) yc64_28 rfl rfl) yc64_29 rfl rfl) yc64_30 rfl rfl) yc64_31 rfl rfl) yc64_32 rfl rfl) yc64_33 rfl rfl) yc64_34 rfl rfl) yc64_35 rfl rfl) yc64_36 rfl rfl) yc64_37 rfl rfl) yc64_38 rfl rfl) yc64_39 rfl rfl) yc64_40 rfl rfl) yc64_41 rfl rfl) yc64_42 rfl rfl) yc64_43 rfl rfl) yc64_44 rfl rfl) yc64_45 rfl rfl) yc64_46 rfl rfl) yc64_47 rfl rfl) yc64_48 rfl rfl) yc64_49 rfl rfl) yc64_50 rfl rfl) yc64_51 rfl rfl) yc64_52 rfl rfl) yc64_53 rfl rfl) yc64_54 rfl rfl) yc64_55 rfl rfl) yc64_56 rfl rfl) yc64_57 rfl rfl) yc64_58 rfl rfl) yc64_59 rfl rfl) yc64_60 rfl rfl)
theorem yl64 : link 1026 true (flip 64) (read b64) yv64 ws angular64 = true :=
  linkFull yt64 yc64 (by decide +kernel)
theorem mid64 : intermediateOK angular64 = true := by decide +kernel
theorem yc161_0 : block (columnOK true (flip 161) yv64 ws angular161) 0 1 = true := by decide +kernel
theorem yc161_1 : block (columnOK true (flip 161) yv64 ws angular161) 1 1 = true := by decide +kernel
theorem yc161_2 : block (columnOK true (flip 161) yv64 ws angular161) 2 1 = true := by decide +kernel
theorem yc161_3 : block (columnOK true (flip 161) yv64 ws angular161) 3 1 = true := by decide +kernel
theorem yc161_4 : block (columnOK true (flip 161) yv64 ws angular161) 4 1 = true := by decide +kernel
theorem yc161_5 : block (columnOK true (flip 161) yv64 ws angular161) 5 1 = true := by decide +kernel
theorem yc161_6 : block (columnOK true (flip 161) yv64 ws angular161) 6 1 = true := by decide +kernel
theorem yc161_7 : block (columnOK true (flip 161) yv64 ws angular161) 7 1 = true := by decide +kernel
theorem yc161_8 : block (columnOK true (flip 161) yv64 ws angular161) 8 1 = true := by decide +kernel
theorem yc161_9 : block (columnOK true (flip 161) yv64 ws angular161) 9 1 = true := by decide +kernel
theorem yc161_10 : block (columnOK true (flip 161) yv64 ws angular161) 10 1 = true := by decide +kernel
theorem yc161_11 : block (columnOK true (flip 161) yv64 ws angular161) 11 1 = true := by decide +kernel
theorem yc161_12 : block (columnOK true (flip 161) yv64 ws angular161) 12 1 = true := by decide +kernel
theorem yc161_13 : block (columnOK true (flip 161) yv64 ws angular161) 13 1 = true := by decide +kernel
theorem yc161_14 : block (columnOK true (flip 161) yv64 ws angular161) 14 1 = true := by decide +kernel
theorem yc161_15 : block (columnOK true (flip 161) yv64 ws angular161) 15 1 = true := by decide +kernel
theorem yc161_16 : block (columnOK true (flip 161) yv64 ws angular161) 16 1 = true := by decide +kernel
theorem yc161_17 : block (columnOK true (flip 161) yv64 ws angular161) 17 1 = true := by decide +kernel
theorem yc161_18 : block (columnOK true (flip 161) yv64 ws angular161) 18 1 = true := by decide +kernel
theorem yc161_19 : block (columnOK true (flip 161) yv64 ws angular161) 19 1 = true := by decide +kernel
theorem yc161_20 : block (columnOK true (flip 161) yv64 ws angular161) 20 1 = true := by decide +kernel
theorem yc161_21 : block (columnOK true (flip 161) yv64 ws angular161) 21 1 = true := by decide +kernel
theorem yc161_22 : block (columnOK true (flip 161) yv64 ws angular161) 22 1 = true := by decide +kernel
theorem yc161_23 : block (columnOK true (flip 161) yv64 ws angular161) 23 1 = true := by decide +kernel
theorem yc161_24 : block (columnOK true (flip 161) yv64 ws angular161) 24 1 = true := by decide +kernel
theorem yc161_25 : block (columnOK true (flip 161) yv64 ws angular161) 25 1 = true := by decide +kernel
theorem yc161_26 : block (columnOK true (flip 161) yv64 ws angular161) 26 1 = true := by decide +kernel
theorem yc161_27 : block (columnOK true (flip 161) yv64 ws angular161) 27 1 = true := by decide +kernel
theorem yc161_28 : block (columnOK true (flip 161) yv64 ws angular161) 28 1 = true := by decide +kernel
theorem yc161_29 : block (columnOK true (flip 161) yv64 ws angular161) 29 1 = true := by decide +kernel
theorem yc161_30 : block (columnOK true (flip 161) yv64 ws angular161) 30 1 = true := by decide +kernel
theorem yc161_31 : block (columnOK true (flip 161) yv64 ws angular161) 31 1 = true := by decide +kernel
theorem yc161_32 : block (columnOK true (flip 161) yv64 ws angular161) 32 1 = true := by decide +kernel
theorem yc161_33 : block (columnOK true (flip 161) yv64 ws angular161) 33 1 = true := by decide +kernel
theorem yc161_34 : block (columnOK true (flip 161) yv64 ws angular161) 34 1 = true := by decide +kernel
theorem yc161_35 : block (columnOK true (flip 161) yv64 ws angular161) 35 1 = true := by decide +kernel
theorem yc161_36 : block (columnOK true (flip 161) yv64 ws angular161) 36 1 = true := by decide +kernel
theorem yc161_37 : block (columnOK true (flip 161) yv64 ws angular161) 37 1 = true := by decide +kernel
theorem yc161_38 : block (columnOK true (flip 161) yv64 ws angular161) 38 1 = true := by decide +kernel
theorem yc161_39 : block (columnOK true (flip 161) yv64 ws angular161) 39 1 = true := by decide +kernel
theorem yc161_40 : block (columnOK true (flip 161) yv64 ws angular161) 40 1 = true := by decide +kernel
theorem yc161_41 : block (columnOK true (flip 161) yv64 ws angular161) 41 1 = true := by decide +kernel
theorem yc161_42 : block (columnOK true (flip 161) yv64 ws angular161) 42 1 = true := by decide +kernel
theorem yc161_43 : block (columnOK true (flip 161) yv64 ws angular161) 43 1 = true := by decide +kernel
theorem yc161_44 : block (columnOK true (flip 161) yv64 ws angular161) 44 1 = true := by decide +kernel
theorem yc161_45 : block (columnOK true (flip 161) yv64 ws angular161) 45 1 = true := by decide +kernel
theorem yc161_46 : block (columnOK true (flip 161) yv64 ws angular161) 46 1 = true := by decide +kernel
theorem yc161_47 : block (columnOK true (flip 161) yv64 ws angular161) 47 1 = true := by decide +kernel
theorem yc161_48 : block (columnOK true (flip 161) yv64 ws angular161) 48 1 = true := by decide +kernel
theorem yc161_49 : block (columnOK true (flip 161) yv64 ws angular161) 49 1 = true := by decide +kernel
theorem yc161_50 : block (columnOK true (flip 161) yv64 ws angular161) 50 1 = true := by decide +kernel
theorem yc161_51 : block (columnOK true (flip 161) yv64 ws angular161) 51 1 = true := by decide +kernel
theorem yc161_52 : block (columnOK true (flip 161) yv64 ws angular161) 52 1 = true := by decide +kernel
theorem yc161_53 : block (columnOK true (flip 161) yv64 ws angular161) 53 1 = true := by decide +kernel
theorem yc161_54 : block (columnOK true (flip 161) yv64 ws angular161) 54 1 = true := by decide +kernel
theorem yc161_55 : block (columnOK true (flip 161) yv64 ws angular161) 55 1 = true := by decide +kernel
theorem yc161_56 : block (columnOK true (flip 161) yv64 ws angular161) 56 1 = true := by decide +kernel
theorem yc161_57 : block (columnOK true (flip 161) yv64 ws angular161) 57 1 = true := by decide +kernel
theorem yc161_58 : block (columnOK true (flip 161) yv64 ws angular161) 58 1 = true := by decide +kernel
theorem yc161_59 : block (columnOK true (flip 161) yv64 ws angular161) 59 1 = true := by decide +kernel
theorem yc161_60 : block (columnOK true (flip 161) yv64 ws angular161) 60 1 = true := by decide +kernel
theorem yc161 : every (columnOK true (flip 161) yv64 ws angular161) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc161_0 yc161_1 rfl rfl) yc161_2 rfl rfl) yc161_3 rfl rfl) yc161_4 rfl rfl) yc161_5 rfl rfl) yc161_6 rfl rfl) yc161_7 rfl rfl) yc161_8 rfl rfl) yc161_9 rfl rfl) yc161_10 rfl rfl) yc161_11 rfl rfl) yc161_12 rfl rfl) yc161_13 rfl rfl) yc161_14 rfl rfl) yc161_15 rfl rfl) yc161_16 rfl rfl) yc161_17 rfl rfl) yc161_18 rfl rfl) yc161_19 rfl rfl) yc161_20 rfl rfl) yc161_21 rfl rfl) yc161_22 rfl rfl) yc161_23 rfl rfl) yc161_24 rfl rfl) yc161_25 rfl rfl) yc161_26 rfl rfl) yc161_27 rfl rfl) yc161_28 rfl rfl) yc161_29 rfl rfl) yc161_30 rfl rfl) yc161_31 rfl rfl) yc161_32 rfl rfl) yc161_33 rfl rfl) yc161_34 rfl rfl) yc161_35 rfl rfl) yc161_36 rfl rfl) yc161_37 rfl rfl) yc161_38 rfl rfl) yc161_39 rfl rfl) yc161_40 rfl rfl) yc161_41 rfl rfl) yc161_42 rfl rfl) yc161_43 rfl rfl) yc161_44 rfl rfl) yc161_45 rfl rfl) yc161_46 rfl rfl) yc161_47 rfl rfl) yc161_48 rfl rfl) yc161_49 rfl rfl) yc161_50 rfl rfl) yc161_51 rfl rfl) yc161_52 rfl rfl) yc161_53 rfl rfl) yc161_54 rfl rfl) yc161_55 rfl rfl) yc161_56 rfl rfl) yc161_57 rfl rfl) yc161_58 rfl rfl) yc161_59 rfl rfl) yc161_60 rfl rfl)
theorem yl161 : link 1026 true (flip 161) (read b64) yv64 ws angular161 = true :=
  linkFull yt64 yc161 (by decide +kernel)
theorem mid161 : intermediateOK angular161 = true := by decide +kernel
