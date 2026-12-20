import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a12 : Data := yReal 12
def b12 : Data := yImag 12
theorem yr12_0 : block (angChecks 12 a12 b12) 0 34 = true := angBlock_to_block 12 a12 b12 0 34 (by decide +kernel)
theorem yr12_1 : block (angChecks 12 a12 b12) 34 34 = true := angBlock_to_block 12 a12 b12 34 34 (by decide +kernel)
theorem yr12_2 : block (angChecks 12 a12 b12) 68 34 = true := angBlock_to_block 12 a12 b12 68 34 (by decide +kernel)
theorem yr12_3 : block (angChecks 12 a12 b12) 102 34 = true := angBlock_to_block 12 a12 b12 102 34 (by decide +kernel)
theorem yr12_4 : block (angChecks 12 a12 b12) 136 34 = true := angBlock_to_block 12 a12 b12 136 34 (by decide +kernel)
theorem yr12_5 : block (angChecks 12 a12 b12) 170 34 = true := angBlock_to_block 12 a12 b12 170 34 (by decide +kernel)
theorem yr12_6 : block (angChecks 12 a12 b12) 204 34 = true := angBlock_to_block 12 a12 b12 204 34 (by decide +kernel)
theorem yr12_7 : block (angChecks 12 a12 b12) 238 34 = true := angBlock_to_block 12 a12 b12 238 34 (by decide +kernel)
theorem yr12_8 : block (angChecks 12 a12 b12) 272 34 = true := angBlock_to_block 12 a12 b12 272 34 (by decide +kernel)
theorem yr12_9 : block (angChecks 12 a12 b12) 306 34 = true := angBlock_to_block 12 a12 b12 306 34 (by decide +kernel)
theorem yr12_10 : block (angChecks 12 a12 b12) 340 34 = true := angBlock_to_block 12 a12 b12 340 34 (by decide +kernel)
theorem yr12_11 : block (angChecks 12 a12 b12) 374 34 = true := angBlock_to_block 12 a12 b12 374 34 (by decide +kernel)
theorem yr12_12 : block (angChecks 12 a12 b12) 408 34 = true := angBlock_to_block 12 a12 b12 408 34 (by decide +kernel)
theorem yr12_13 : block (angChecks 12 a12 b12) 442 34 = true := angBlock_to_block 12 a12 b12 442 34 (by decide +kernel)
theorem yr12_14 : block (angChecks 12 a12 b12) 476 34 = true := angBlock_to_block 12 a12 b12 476 34 (by decide +kernel)
theorem yr12_15 : block (angChecks 12 a12 b12) 510 34 = true := angBlock_to_block 12 a12 b12 510 34 (by decide +kernel)
theorem yr12_16 : block (angChecks 12 a12 b12) 544 34 = true := angBlock_to_block 12 a12 b12 544 34 (by decide +kernel)
theorem yr12_17 : block (angChecks 12 a12 b12) 578 34 = true := angBlock_to_block 12 a12 b12 578 34 (by decide +kernel)
theorem yr12_18 : block (angChecks 12 a12 b12) 612 34 = true := angBlock_to_block 12 a12 b12 612 34 (by decide +kernel)
theorem yr12_19 : block (angChecks 12 a12 b12) 646 34 = true := angBlock_to_block 12 a12 b12 646 34 (by decide +kernel)
theorem yr12_20 : block (angChecks 12 a12 b12) 680 34 = true := angBlock_to_block 12 a12 b12 680 34 (by decide +kernel)
theorem yr12_21 : block (angChecks 12 a12 b12) 714 34 = true := angBlock_to_block 12 a12 b12 714 34 (by decide +kernel)
theorem yr12_22 : block (angChecks 12 a12 b12) 748 34 = true := angBlock_to_block 12 a12 b12 748 34 (by decide +kernel)
theorem yr12_23 : block (angChecks 12 a12 b12) 782 34 = true := angBlock_to_block 12 a12 b12 782 34 (by decide +kernel)
theorem yr12_24 : block (angChecks 12 a12 b12) 816 34 = true := angBlock_to_block 12 a12 b12 816 34 (by decide +kernel)
theorem yr12_25 : block (angChecks 12 a12 b12) 850 34 = true := angBlock_to_block 12 a12 b12 850 34 (by decide +kernel)
theorem yr12_26 : block (angChecks 12 a12 b12) 884 34 = true := angBlock_to_block 12 a12 b12 884 34 (by decide +kernel)
theorem yr12_27 : block (angChecks 12 a12 b12) 918 34 = true := angBlock_to_block 12 a12 b12 918 34 (by decide +kernel)
theorem yr12_28 : block (angChecks 12 a12 b12) 952 34 = true := angBlock_to_block 12 a12 b12 952 34 (by decide +kernel)
theorem yr12_29 : block (angChecks 12 a12 b12) 986 34 = true := angBlock_to_block 12 a12 b12 986 34 (by decide +kernel)
theorem yr12_30 : block (angChecks 12 a12 b12) 1020 6 = true := angBlock_to_block 12 a12 b12 1020 6 (by decide +kernel)
theorem yr12 : angularOK (ycell 12) (read a12) (read b12) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr12_0 yr12_1 rfl rfl) yr12_2 rfl rfl) yr12_3 rfl rfl) yr12_4 rfl rfl) yr12_5 rfl rfl) yr12_6 rfl rfl) yr12_7 rfl rfl) yr12_8 rfl rfl) yr12_9 rfl rfl) yr12_10 rfl rfl) yr12_11 rfl rfl) yr12_12 rfl rfl) yr12_13 rfl rfl) yr12_14 rfl rfl) yr12_15 rfl rfl) yr12_16 rfl rfl) yr12_17 rfl rfl) yr12_18 rfl rfl) yr12_19 rfl rfl) yr12_20 rfl rfl) yr12_21 rfl rfl) yr12_22 rfl rfl) yr12_23 rfl rfl) yr12_24 rfl rfl) yr12_25 rfl rfl) yr12_26 rfl rfl) yr12_27 rfl rfl) yr12_28 rfl rfl) yr12_29 rfl rfl) yr12_30 rfl rfl) (by decide +kernel)

def yv12 : PackedRows := yPacked 12
theorem yt12_0 : block (taylorOK (read b12) yv12) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 0 65 (by decide +kernel)
theorem yt12_1 : block (taylorOK (read b12) yv12) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 65 65 (by decide +kernel)
theorem yt12_2 : block (taylorOK (read b12) yv12) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 130 65 (by decide +kernel)
theorem yt12_3 : block (taylorOK (read b12) yv12) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 195 65 (by decide +kernel)
theorem yt12_4 : block (taylorOK (read b12) yv12) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 260 65 (by decide +kernel)
theorem yt12_5 : block (taylorOK (read b12) yv12) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 325 65 (by decide +kernel)
theorem yt12_6 : block (taylorOK (read b12) yv12) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 390 65 (by decide +kernel)
theorem yt12_7 : block (taylorOK (read b12) yv12) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 455 65 (by decide +kernel)
theorem yt12_8 : block (taylorOK (read b12) yv12) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 520 65 (by decide +kernel)
theorem yt12_9 : block (taylorOK (read b12) yv12) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 585 65 (by decide +kernel)
theorem yt12_10 : block (taylorOK (read b12) yv12) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 650 65 (by decide +kernel)
theorem yt12_11 : block (taylorOK (read b12) yv12) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 715 65 (by decide +kernel)
theorem yt12_12 : block (taylorOK (read b12) yv12) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 780 65 (by decide +kernel)
theorem yt12_13 : block (taylorOK (read b12) yv12) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 845 65 (by decide +kernel)
theorem yt12_14 : block (taylorOK (read b12) yv12) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 910 65 (by decide +kernel)
theorem yt12_15 : block (taylorOK (read b12) yv12) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b12 yv12 975 51 (by decide +kernel)
theorem yt12 : every (taylorOK (read b12) yv12) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt12_0 yt12_1 rfl rfl) yt12_2 rfl rfl) yt12_3 rfl rfl) yt12_4 rfl rfl) yt12_5 rfl rfl) yt12_6 rfl rfl) yt12_7 rfl rfl) yt12_8 rfl rfl) yt12_9 rfl rfl) yt12_10 rfl rfl) yt12_11 rfl rfl) yt12_12 rfl rfl) yt12_13 rfl rfl) yt12_14 rfl rfl) yt12_15 rfl rfl)
theorem yc12_0 : block (columnOK true (flip 12) yv12 ws angular12) 0 1 = true := by decide +kernel
theorem yc12_1 : block (columnOK true (flip 12) yv12 ws angular12) 1 1 = true := by decide +kernel
theorem yc12_2 : block (columnOK true (flip 12) yv12 ws angular12) 2 1 = true := by decide +kernel
theorem yc12_3 : block (columnOK true (flip 12) yv12 ws angular12) 3 1 = true := by decide +kernel
theorem yc12_4 : block (columnOK true (flip 12) yv12 ws angular12) 4 1 = true := by decide +kernel
theorem yc12_5 : block (columnOK true (flip 12) yv12 ws angular12) 5 1 = true := by decide +kernel
theorem yc12_6 : block (columnOK true (flip 12) yv12 ws angular12) 6 1 = true := by decide +kernel
theorem yc12_7 : block (columnOK true (flip 12) yv12 ws angular12) 7 1 = true := by decide +kernel
theorem yc12_8 : block (columnOK true (flip 12) yv12 ws angular12) 8 1 = true := by decide +kernel
theorem yc12_9 : block (columnOK true (flip 12) yv12 ws angular12) 9 1 = true := by decide +kernel
theorem yc12_10 : block (columnOK true (flip 12) yv12 ws angular12) 10 1 = true := by decide +kernel
theorem yc12_11 : block (columnOK true (flip 12) yv12 ws angular12) 11 1 = true := by decide +kernel
theorem yc12_12 : block (columnOK true (flip 12) yv12 ws angular12) 12 1 = true := by decide +kernel
theorem yc12_13 : block (columnOK true (flip 12) yv12 ws angular12) 13 1 = true := by decide +kernel
theorem yc12_14 : block (columnOK true (flip 12) yv12 ws angular12) 14 1 = true := by decide +kernel
theorem yc12_15 : block (columnOK true (flip 12) yv12 ws angular12) 15 1 = true := by decide +kernel
theorem yc12_16 : block (columnOK true (flip 12) yv12 ws angular12) 16 1 = true := by decide +kernel
theorem yc12_17 : block (columnOK true (flip 12) yv12 ws angular12) 17 1 = true := by decide +kernel
theorem yc12_18 : block (columnOK true (flip 12) yv12 ws angular12) 18 1 = true := by decide +kernel
theorem yc12_19 : block (columnOK true (flip 12) yv12 ws angular12) 19 1 = true := by decide +kernel
theorem yc12_20 : block (columnOK true (flip 12) yv12 ws angular12) 20 1 = true := by decide +kernel
theorem yc12_21 : block (columnOK true (flip 12) yv12 ws angular12) 21 1 = true := by decide +kernel
theorem yc12_22 : block (columnOK true (flip 12) yv12 ws angular12) 22 1 = true := by decide +kernel
theorem yc12_23 : block (columnOK true (flip 12) yv12 ws angular12) 23 1 = true := by decide +kernel
theorem yc12_24 : block (columnOK true (flip 12) yv12 ws angular12) 24 1 = true := by decide +kernel
theorem yc12_25 : block (columnOK true (flip 12) yv12 ws angular12) 25 1 = true := by decide +kernel
theorem yc12_26 : block (columnOK true (flip 12) yv12 ws angular12) 26 1 = true := by decide +kernel
theorem yc12_27 : block (columnOK true (flip 12) yv12 ws angular12) 27 1 = true := by decide +kernel
theorem yc12_28 : block (columnOK true (flip 12) yv12 ws angular12) 28 1 = true := by decide +kernel
theorem yc12_29 : block (columnOK true (flip 12) yv12 ws angular12) 29 1 = true := by decide +kernel
theorem yc12_30 : block (columnOK true (flip 12) yv12 ws angular12) 30 1 = true := by decide +kernel
theorem yc12_31 : block (columnOK true (flip 12) yv12 ws angular12) 31 1 = true := by decide +kernel
theorem yc12_32 : block (columnOK true (flip 12) yv12 ws angular12) 32 1 = true := by decide +kernel
theorem yc12_33 : block (columnOK true (flip 12) yv12 ws angular12) 33 1 = true := by decide +kernel
theorem yc12_34 : block (columnOK true (flip 12) yv12 ws angular12) 34 1 = true := by decide +kernel
theorem yc12_35 : block (columnOK true (flip 12) yv12 ws angular12) 35 1 = true := by decide +kernel
theorem yc12_36 : block (columnOK true (flip 12) yv12 ws angular12) 36 1 = true := by decide +kernel
theorem yc12_37 : block (columnOK true (flip 12) yv12 ws angular12) 37 1 = true := by decide +kernel
theorem yc12_38 : block (columnOK true (flip 12) yv12 ws angular12) 38 1 = true := by decide +kernel
theorem yc12_39 : block (columnOK true (flip 12) yv12 ws angular12) 39 1 = true := by decide +kernel
theorem yc12_40 : block (columnOK true (flip 12) yv12 ws angular12) 40 1 = true := by decide +kernel
theorem yc12_41 : block (columnOK true (flip 12) yv12 ws angular12) 41 1 = true := by decide +kernel
theorem yc12_42 : block (columnOK true (flip 12) yv12 ws angular12) 42 1 = true := by decide +kernel
theorem yc12_43 : block (columnOK true (flip 12) yv12 ws angular12) 43 1 = true := by decide +kernel
theorem yc12_44 : block (columnOK true (flip 12) yv12 ws angular12) 44 1 = true := by decide +kernel
theorem yc12_45 : block (columnOK true (flip 12) yv12 ws angular12) 45 1 = true := by decide +kernel
theorem yc12_46 : block (columnOK true (flip 12) yv12 ws angular12) 46 1 = true := by decide +kernel
theorem yc12_47 : block (columnOK true (flip 12) yv12 ws angular12) 47 1 = true := by decide +kernel
theorem yc12_48 : block (columnOK true (flip 12) yv12 ws angular12) 48 1 = true := by decide +kernel
theorem yc12_49 : block (columnOK true (flip 12) yv12 ws angular12) 49 1 = true := by decide +kernel
theorem yc12_50 : block (columnOK true (flip 12) yv12 ws angular12) 50 1 = true := by decide +kernel
theorem yc12_51 : block (columnOK true (flip 12) yv12 ws angular12) 51 1 = true := by decide +kernel
theorem yc12_52 : block (columnOK true (flip 12) yv12 ws angular12) 52 1 = true := by decide +kernel
theorem yc12_53 : block (columnOK true (flip 12) yv12 ws angular12) 53 1 = true := by decide +kernel
theorem yc12_54 : block (columnOK true (flip 12) yv12 ws angular12) 54 1 = true := by decide +kernel
theorem yc12_55 : block (columnOK true (flip 12) yv12 ws angular12) 55 1 = true := by decide +kernel
theorem yc12_56 : block (columnOK true (flip 12) yv12 ws angular12) 56 1 = true := by decide +kernel
theorem yc12_57 : block (columnOK true (flip 12) yv12 ws angular12) 57 1 = true := by decide +kernel
theorem yc12_58 : block (columnOK true (flip 12) yv12 ws angular12) 58 1 = true := by decide +kernel
theorem yc12_59 : block (columnOK true (flip 12) yv12 ws angular12) 59 1 = true := by decide +kernel
theorem yc12_60 : block (columnOK true (flip 12) yv12 ws angular12) 60 1 = true := by decide +kernel
theorem yc12 : every (columnOK true (flip 12) yv12 ws angular12) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc12_0 yc12_1 rfl rfl) yc12_2 rfl rfl) yc12_3 rfl rfl) yc12_4 rfl rfl) yc12_5 rfl rfl) yc12_6 rfl rfl) yc12_7 rfl rfl) yc12_8 rfl rfl) yc12_9 rfl rfl) yc12_10 rfl rfl) yc12_11 rfl rfl) yc12_12 rfl rfl) yc12_13 rfl rfl) yc12_14 rfl rfl) yc12_15 rfl rfl) yc12_16 rfl rfl) yc12_17 rfl rfl) yc12_18 rfl rfl) yc12_19 rfl rfl) yc12_20 rfl rfl) yc12_21 rfl rfl) yc12_22 rfl rfl) yc12_23 rfl rfl) yc12_24 rfl rfl) yc12_25 rfl rfl) yc12_26 rfl rfl) yc12_27 rfl rfl) yc12_28 rfl rfl) yc12_29 rfl rfl) yc12_30 rfl rfl) yc12_31 rfl rfl) yc12_32 rfl rfl) yc12_33 rfl rfl) yc12_34 rfl rfl) yc12_35 rfl rfl) yc12_36 rfl rfl) yc12_37 rfl rfl) yc12_38 rfl rfl) yc12_39 rfl rfl) yc12_40 rfl rfl) yc12_41 rfl rfl) yc12_42 rfl rfl) yc12_43 rfl rfl) yc12_44 rfl rfl) yc12_45 rfl rfl) yc12_46 rfl rfl) yc12_47 rfl rfl) yc12_48 rfl rfl) yc12_49 rfl rfl) yc12_50 rfl rfl) yc12_51 rfl rfl) yc12_52 rfl rfl) yc12_53 rfl rfl) yc12_54 rfl rfl) yc12_55 rfl rfl) yc12_56 rfl rfl) yc12_57 rfl rfl) yc12_58 rfl rfl) yc12_59 rfl rfl) yc12_60 rfl rfl)
theorem yl12 : link 1026 true (flip 12) (read b12) yv12 ws angular12 = true :=
  linkFull yt12 yc12 (by decide +kernel)
theorem mid12 : intermediateOK angular12 = true := by decide +kernel
theorem yc109_0 : block (columnOK true (flip 109) yv12 ws angular109) 0 1 = true := by decide +kernel
theorem yc109_1 : block (columnOK true (flip 109) yv12 ws angular109) 1 1 = true := by decide +kernel
theorem yc109_2 : block (columnOK true (flip 109) yv12 ws angular109) 2 1 = true := by decide +kernel
theorem yc109_3 : block (columnOK true (flip 109) yv12 ws angular109) 3 1 = true := by decide +kernel
theorem yc109_4 : block (columnOK true (flip 109) yv12 ws angular109) 4 1 = true := by decide +kernel
theorem yc109_5 : block (columnOK true (flip 109) yv12 ws angular109) 5 1 = true := by decide +kernel
theorem yc109_6 : block (columnOK true (flip 109) yv12 ws angular109) 6 1 = true := by decide +kernel
theorem yc109_7 : block (columnOK true (flip 109) yv12 ws angular109) 7 1 = true := by decide +kernel
theorem yc109_8 : block (columnOK true (flip 109) yv12 ws angular109) 8 1 = true := by decide +kernel
theorem yc109_9 : block (columnOK true (flip 109) yv12 ws angular109) 9 1 = true := by decide +kernel
theorem yc109_10 : block (columnOK true (flip 109) yv12 ws angular109) 10 1 = true := by decide +kernel
theorem yc109_11 : block (columnOK true (flip 109) yv12 ws angular109) 11 1 = true := by decide +kernel
theorem yc109_12 : block (columnOK true (flip 109) yv12 ws angular109) 12 1 = true := by decide +kernel
theorem yc109_13 : block (columnOK true (flip 109) yv12 ws angular109) 13 1 = true := by decide +kernel
theorem yc109_14 : block (columnOK true (flip 109) yv12 ws angular109) 14 1 = true := by decide +kernel
theorem yc109_15 : block (columnOK true (flip 109) yv12 ws angular109) 15 1 = true := by decide +kernel
theorem yc109_16 : block (columnOK true (flip 109) yv12 ws angular109) 16 1 = true := by decide +kernel
theorem yc109_17 : block (columnOK true (flip 109) yv12 ws angular109) 17 1 = true := by decide +kernel
theorem yc109_18 : block (columnOK true (flip 109) yv12 ws angular109) 18 1 = true := by decide +kernel
theorem yc109_19 : block (columnOK true (flip 109) yv12 ws angular109) 19 1 = true := by decide +kernel
theorem yc109_20 : block (columnOK true (flip 109) yv12 ws angular109) 20 1 = true := by decide +kernel
theorem yc109_21 : block (columnOK true (flip 109) yv12 ws angular109) 21 1 = true := by decide +kernel
theorem yc109_22 : block (columnOK true (flip 109) yv12 ws angular109) 22 1 = true := by decide +kernel
theorem yc109_23 : block (columnOK true (flip 109) yv12 ws angular109) 23 1 = true := by decide +kernel
theorem yc109_24 : block (columnOK true (flip 109) yv12 ws angular109) 24 1 = true := by decide +kernel
theorem yc109_25 : block (columnOK true (flip 109) yv12 ws angular109) 25 1 = true := by decide +kernel
theorem yc109_26 : block (columnOK true (flip 109) yv12 ws angular109) 26 1 = true := by decide +kernel
theorem yc109_27 : block (columnOK true (flip 109) yv12 ws angular109) 27 1 = true := by decide +kernel
theorem yc109_28 : block (columnOK true (flip 109) yv12 ws angular109) 28 1 = true := by decide +kernel
theorem yc109_29 : block (columnOK true (flip 109) yv12 ws angular109) 29 1 = true := by decide +kernel
theorem yc109_30 : block (columnOK true (flip 109) yv12 ws angular109) 30 1 = true := by decide +kernel
theorem yc109_31 : block (columnOK true (flip 109) yv12 ws angular109) 31 1 = true := by decide +kernel
theorem yc109_32 : block (columnOK true (flip 109) yv12 ws angular109) 32 1 = true := by decide +kernel
theorem yc109_33 : block (columnOK true (flip 109) yv12 ws angular109) 33 1 = true := by decide +kernel
theorem yc109_34 : block (columnOK true (flip 109) yv12 ws angular109) 34 1 = true := by decide +kernel
theorem yc109_35 : block (columnOK true (flip 109) yv12 ws angular109) 35 1 = true := by decide +kernel
theorem yc109_36 : block (columnOK true (flip 109) yv12 ws angular109) 36 1 = true := by decide +kernel
theorem yc109_37 : block (columnOK true (flip 109) yv12 ws angular109) 37 1 = true := by decide +kernel
theorem yc109_38 : block (columnOK true (flip 109) yv12 ws angular109) 38 1 = true := by decide +kernel
theorem yc109_39 : block (columnOK true (flip 109) yv12 ws angular109) 39 1 = true := by decide +kernel
theorem yc109_40 : block (columnOK true (flip 109) yv12 ws angular109) 40 1 = true := by decide +kernel
theorem yc109_41 : block (columnOK true (flip 109) yv12 ws angular109) 41 1 = true := by decide +kernel
theorem yc109_42 : block (columnOK true (flip 109) yv12 ws angular109) 42 1 = true := by decide +kernel
theorem yc109_43 : block (columnOK true (flip 109) yv12 ws angular109) 43 1 = true := by decide +kernel
theorem yc109_44 : block (columnOK true (flip 109) yv12 ws angular109) 44 1 = true := by decide +kernel
theorem yc109_45 : block (columnOK true (flip 109) yv12 ws angular109) 45 1 = true := by decide +kernel
theorem yc109_46 : block (columnOK true (flip 109) yv12 ws angular109) 46 1 = true := by decide +kernel
theorem yc109_47 : block (columnOK true (flip 109) yv12 ws angular109) 47 1 = true := by decide +kernel
theorem yc109_48 : block (columnOK true (flip 109) yv12 ws angular109) 48 1 = true := by decide +kernel
theorem yc109_49 : block (columnOK true (flip 109) yv12 ws angular109) 49 1 = true := by decide +kernel
theorem yc109_50 : block (columnOK true (flip 109) yv12 ws angular109) 50 1 = true := by decide +kernel
theorem yc109_51 : block (columnOK true (flip 109) yv12 ws angular109) 51 1 = true := by decide +kernel
theorem yc109_52 : block (columnOK true (flip 109) yv12 ws angular109) 52 1 = true := by decide +kernel
theorem yc109_53 : block (columnOK true (flip 109) yv12 ws angular109) 53 1 = true := by decide +kernel
theorem yc109_54 : block (columnOK true (flip 109) yv12 ws angular109) 54 1 = true := by decide +kernel
theorem yc109_55 : block (columnOK true (flip 109) yv12 ws angular109) 55 1 = true := by decide +kernel
theorem yc109_56 : block (columnOK true (flip 109) yv12 ws angular109) 56 1 = true := by decide +kernel
theorem yc109_57 : block (columnOK true (flip 109) yv12 ws angular109) 57 1 = true := by decide +kernel
theorem yc109_58 : block (columnOK true (flip 109) yv12 ws angular109) 58 1 = true := by decide +kernel
theorem yc109_59 : block (columnOK true (flip 109) yv12 ws angular109) 59 1 = true := by decide +kernel
theorem yc109_60 : block (columnOK true (flip 109) yv12 ws angular109) 60 1 = true := by decide +kernel
theorem yc109 : every (columnOK true (flip 109) yv12 ws angular109) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc109_0 yc109_1 rfl rfl) yc109_2 rfl rfl) yc109_3 rfl rfl) yc109_4 rfl rfl) yc109_5 rfl rfl) yc109_6 rfl rfl) yc109_7 rfl rfl) yc109_8 rfl rfl) yc109_9 rfl rfl) yc109_10 rfl rfl) yc109_11 rfl rfl) yc109_12 rfl rfl) yc109_13 rfl rfl) yc109_14 rfl rfl) yc109_15 rfl rfl) yc109_16 rfl rfl) yc109_17 rfl rfl) yc109_18 rfl rfl) yc109_19 rfl rfl) yc109_20 rfl rfl) yc109_21 rfl rfl) yc109_22 rfl rfl) yc109_23 rfl rfl) yc109_24 rfl rfl) yc109_25 rfl rfl) yc109_26 rfl rfl) yc109_27 rfl rfl) yc109_28 rfl rfl) yc109_29 rfl rfl) yc109_30 rfl rfl) yc109_31 rfl rfl) yc109_32 rfl rfl) yc109_33 rfl rfl) yc109_34 rfl rfl) yc109_35 rfl rfl) yc109_36 rfl rfl) yc109_37 rfl rfl) yc109_38 rfl rfl) yc109_39 rfl rfl) yc109_40 rfl rfl) yc109_41 rfl rfl) yc109_42 rfl rfl) yc109_43 rfl rfl) yc109_44 rfl rfl) yc109_45 rfl rfl) yc109_46 rfl rfl) yc109_47 rfl rfl) yc109_48 rfl rfl) yc109_49 rfl rfl) yc109_50 rfl rfl) yc109_51 rfl rfl) yc109_52 rfl rfl) yc109_53 rfl rfl) yc109_54 rfl rfl) yc109_55 rfl rfl) yc109_56 rfl rfl) yc109_57 rfl rfl) yc109_58 rfl rfl) yc109_59 rfl rfl) yc109_60 rfl rfl)
theorem yl109 : link 1026 true (flip 109) (read b12) yv12 ws angular109 = true :=
  linkFull yt12 yc109 (by decide +kernel)
theorem mid109 : intermediateOK angular109 = true := by decide +kernel
