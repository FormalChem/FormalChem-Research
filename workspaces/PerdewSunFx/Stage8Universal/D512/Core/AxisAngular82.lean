import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a82 : Data := yReal 82
def b82 : Data := yImag 82
theorem yr82_0 : block (angChecks 82 a82 b82) 0 34 = true := angBlock_to_block 82 a82 b82 0 34 (by decide +kernel)
theorem yr82_1 : block (angChecks 82 a82 b82) 34 34 = true := angBlock_to_block 82 a82 b82 34 34 (by decide +kernel)
theorem yr82_2 : block (angChecks 82 a82 b82) 68 34 = true := angBlock_to_block 82 a82 b82 68 34 (by decide +kernel)
theorem yr82_3 : block (angChecks 82 a82 b82) 102 34 = true := angBlock_to_block 82 a82 b82 102 34 (by decide +kernel)
theorem yr82_4 : block (angChecks 82 a82 b82) 136 34 = true := angBlock_to_block 82 a82 b82 136 34 (by decide +kernel)
theorem yr82_5 : block (angChecks 82 a82 b82) 170 34 = true := angBlock_to_block 82 a82 b82 170 34 (by decide +kernel)
theorem yr82_6 : block (angChecks 82 a82 b82) 204 34 = true := angBlock_to_block 82 a82 b82 204 34 (by decide +kernel)
theorem yr82_7 : block (angChecks 82 a82 b82) 238 34 = true := angBlock_to_block 82 a82 b82 238 34 (by decide +kernel)
theorem yr82_8 : block (angChecks 82 a82 b82) 272 34 = true := angBlock_to_block 82 a82 b82 272 34 (by decide +kernel)
theorem yr82_9 : block (angChecks 82 a82 b82) 306 34 = true := angBlock_to_block 82 a82 b82 306 34 (by decide +kernel)
theorem yr82_10 : block (angChecks 82 a82 b82) 340 34 = true := angBlock_to_block 82 a82 b82 340 34 (by decide +kernel)
theorem yr82_11 : block (angChecks 82 a82 b82) 374 34 = true := angBlock_to_block 82 a82 b82 374 34 (by decide +kernel)
theorem yr82_12 : block (angChecks 82 a82 b82) 408 34 = true := angBlock_to_block 82 a82 b82 408 34 (by decide +kernel)
theorem yr82_13 : block (angChecks 82 a82 b82) 442 34 = true := angBlock_to_block 82 a82 b82 442 34 (by decide +kernel)
theorem yr82_14 : block (angChecks 82 a82 b82) 476 34 = true := angBlock_to_block 82 a82 b82 476 34 (by decide +kernel)
theorem yr82_15 : block (angChecks 82 a82 b82) 510 34 = true := angBlock_to_block 82 a82 b82 510 34 (by decide +kernel)
theorem yr82_16 : block (angChecks 82 a82 b82) 544 34 = true := angBlock_to_block 82 a82 b82 544 34 (by decide +kernel)
theorem yr82_17 : block (angChecks 82 a82 b82) 578 34 = true := angBlock_to_block 82 a82 b82 578 34 (by decide +kernel)
theorem yr82_18 : block (angChecks 82 a82 b82) 612 34 = true := angBlock_to_block 82 a82 b82 612 34 (by decide +kernel)
theorem yr82_19 : block (angChecks 82 a82 b82) 646 34 = true := angBlock_to_block 82 a82 b82 646 34 (by decide +kernel)
theorem yr82_20 : block (angChecks 82 a82 b82) 680 34 = true := angBlock_to_block 82 a82 b82 680 34 (by decide +kernel)
theorem yr82_21 : block (angChecks 82 a82 b82) 714 34 = true := angBlock_to_block 82 a82 b82 714 34 (by decide +kernel)
theorem yr82_22 : block (angChecks 82 a82 b82) 748 34 = true := angBlock_to_block 82 a82 b82 748 34 (by decide +kernel)
theorem yr82_23 : block (angChecks 82 a82 b82) 782 34 = true := angBlock_to_block 82 a82 b82 782 34 (by decide +kernel)
theorem yr82_24 : block (angChecks 82 a82 b82) 816 34 = true := angBlock_to_block 82 a82 b82 816 34 (by decide +kernel)
theorem yr82_25 : block (angChecks 82 a82 b82) 850 34 = true := angBlock_to_block 82 a82 b82 850 34 (by decide +kernel)
theorem yr82_26 : block (angChecks 82 a82 b82) 884 34 = true := angBlock_to_block 82 a82 b82 884 34 (by decide +kernel)
theorem yr82_27 : block (angChecks 82 a82 b82) 918 34 = true := angBlock_to_block 82 a82 b82 918 34 (by decide +kernel)
theorem yr82_28 : block (angChecks 82 a82 b82) 952 34 = true := angBlock_to_block 82 a82 b82 952 34 (by decide +kernel)
theorem yr82_29 : block (angChecks 82 a82 b82) 986 34 = true := angBlock_to_block 82 a82 b82 986 34 (by decide +kernel)
theorem yr82_30 : block (angChecks 82 a82 b82) 1020 6 = true := angBlock_to_block 82 a82 b82 1020 6 (by decide +kernel)
theorem yr82 : angularOK (ycell 82) (read a82) (read b82) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr82_0 yr82_1 rfl rfl) yr82_2 rfl rfl) yr82_3 rfl rfl) yr82_4 rfl rfl) yr82_5 rfl rfl) yr82_6 rfl rfl) yr82_7 rfl rfl) yr82_8 rfl rfl) yr82_9 rfl rfl) yr82_10 rfl rfl) yr82_11 rfl rfl) yr82_12 rfl rfl) yr82_13 rfl rfl) yr82_14 rfl rfl) yr82_15 rfl rfl) yr82_16 rfl rfl) yr82_17 rfl rfl) yr82_18 rfl rfl) yr82_19 rfl rfl) yr82_20 rfl rfl) yr82_21 rfl rfl) yr82_22 rfl rfl) yr82_23 rfl rfl) yr82_24 rfl rfl) yr82_25 rfl rfl) yr82_26 rfl rfl) yr82_27 rfl rfl) yr82_28 rfl rfl) yr82_29 rfl rfl) yr82_30 rfl rfl) (by decide +kernel)

def yv82 : PackedRows := yPacked 82
theorem yt82_0 : block (taylorOK (read b82) yv82) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 0 65 (by decide +kernel)
theorem yt82_1 : block (taylorOK (read b82) yv82) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 65 65 (by decide +kernel)
theorem yt82_2 : block (taylorOK (read b82) yv82) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 130 65 (by decide +kernel)
theorem yt82_3 : block (taylorOK (read b82) yv82) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 195 65 (by decide +kernel)
theorem yt82_4 : block (taylorOK (read b82) yv82) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 260 65 (by decide +kernel)
theorem yt82_5 : block (taylorOK (read b82) yv82) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 325 65 (by decide +kernel)
theorem yt82_6 : block (taylorOK (read b82) yv82) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 390 65 (by decide +kernel)
theorem yt82_7 : block (taylorOK (read b82) yv82) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 455 65 (by decide +kernel)
theorem yt82_8 : block (taylorOK (read b82) yv82) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 520 65 (by decide +kernel)
theorem yt82_9 : block (taylorOK (read b82) yv82) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 585 65 (by decide +kernel)
theorem yt82_10 : block (taylorOK (read b82) yv82) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 650 65 (by decide +kernel)
theorem yt82_11 : block (taylorOK (read b82) yv82) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 715 65 (by decide +kernel)
theorem yt82_12 : block (taylorOK (read b82) yv82) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 780 65 (by decide +kernel)
theorem yt82_13 : block (taylorOK (read b82) yv82) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 845 65 (by decide +kernel)
theorem yt82_14 : block (taylorOK (read b82) yv82) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 910 65 (by decide +kernel)
theorem yt82_15 : block (taylorOK (read b82) yv82) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b82 yv82 975 51 (by decide +kernel)
theorem yt82 : every (taylorOK (read b82) yv82) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt82_0 yt82_1 rfl rfl) yt82_2 rfl rfl) yt82_3 rfl rfl) yt82_4 rfl rfl) yt82_5 rfl rfl) yt82_6 rfl rfl) yt82_7 rfl rfl) yt82_8 rfl rfl) yt82_9 rfl rfl) yt82_10 rfl rfl) yt82_11 rfl rfl) yt82_12 rfl rfl) yt82_13 rfl rfl) yt82_14 rfl rfl) yt82_15 rfl rfl)
theorem yc82_0 : block (columnOK true (flip 82) yv82 ws angular82) 0 1 = true := by decide +kernel
theorem yc82_1 : block (columnOK true (flip 82) yv82 ws angular82) 1 1 = true := by decide +kernel
theorem yc82_2 : block (columnOK true (flip 82) yv82 ws angular82) 2 1 = true := by decide +kernel
theorem yc82_3 : block (columnOK true (flip 82) yv82 ws angular82) 3 1 = true := by decide +kernel
theorem yc82_4 : block (columnOK true (flip 82) yv82 ws angular82) 4 1 = true := by decide +kernel
theorem yc82_5 : block (columnOK true (flip 82) yv82 ws angular82) 5 1 = true := by decide +kernel
theorem yc82_6 : block (columnOK true (flip 82) yv82 ws angular82) 6 1 = true := by decide +kernel
theorem yc82_7 : block (columnOK true (flip 82) yv82 ws angular82) 7 1 = true := by decide +kernel
theorem yc82_8 : block (columnOK true (flip 82) yv82 ws angular82) 8 1 = true := by decide +kernel
theorem yc82_9 : block (columnOK true (flip 82) yv82 ws angular82) 9 1 = true := by decide +kernel
theorem yc82_10 : block (columnOK true (flip 82) yv82 ws angular82) 10 1 = true := by decide +kernel
theorem yc82_11 : block (columnOK true (flip 82) yv82 ws angular82) 11 1 = true := by decide +kernel
theorem yc82_12 : block (columnOK true (flip 82) yv82 ws angular82) 12 1 = true := by decide +kernel
theorem yc82_13 : block (columnOK true (flip 82) yv82 ws angular82) 13 1 = true := by decide +kernel
theorem yc82_14 : block (columnOK true (flip 82) yv82 ws angular82) 14 1 = true := by decide +kernel
theorem yc82_15 : block (columnOK true (flip 82) yv82 ws angular82) 15 1 = true := by decide +kernel
theorem yc82_16 : block (columnOK true (flip 82) yv82 ws angular82) 16 1 = true := by decide +kernel
theorem yc82_17 : block (columnOK true (flip 82) yv82 ws angular82) 17 1 = true := by decide +kernel
theorem yc82_18 : block (columnOK true (flip 82) yv82 ws angular82) 18 1 = true := by decide +kernel
theorem yc82_19 : block (columnOK true (flip 82) yv82 ws angular82) 19 1 = true := by decide +kernel
theorem yc82_20 : block (columnOK true (flip 82) yv82 ws angular82) 20 1 = true := by decide +kernel
theorem yc82_21 : block (columnOK true (flip 82) yv82 ws angular82) 21 1 = true := by decide +kernel
theorem yc82_22 : block (columnOK true (flip 82) yv82 ws angular82) 22 1 = true := by decide +kernel
theorem yc82_23 : block (columnOK true (flip 82) yv82 ws angular82) 23 1 = true := by decide +kernel
theorem yc82_24 : block (columnOK true (flip 82) yv82 ws angular82) 24 1 = true := by decide +kernel
theorem yc82_25 : block (columnOK true (flip 82) yv82 ws angular82) 25 1 = true := by decide +kernel
theorem yc82_26 : block (columnOK true (flip 82) yv82 ws angular82) 26 1 = true := by decide +kernel
theorem yc82_27 : block (columnOK true (flip 82) yv82 ws angular82) 27 1 = true := by decide +kernel
theorem yc82_28 : block (columnOK true (flip 82) yv82 ws angular82) 28 1 = true := by decide +kernel
theorem yc82_29 : block (columnOK true (flip 82) yv82 ws angular82) 29 1 = true := by decide +kernel
theorem yc82_30 : block (columnOK true (flip 82) yv82 ws angular82) 30 1 = true := by decide +kernel
theorem yc82_31 : block (columnOK true (flip 82) yv82 ws angular82) 31 1 = true := by decide +kernel
theorem yc82_32 : block (columnOK true (flip 82) yv82 ws angular82) 32 1 = true := by decide +kernel
theorem yc82_33 : block (columnOK true (flip 82) yv82 ws angular82) 33 1 = true := by decide +kernel
theorem yc82_34 : block (columnOK true (flip 82) yv82 ws angular82) 34 1 = true := by decide +kernel
theorem yc82_35 : block (columnOK true (flip 82) yv82 ws angular82) 35 1 = true := by decide +kernel
theorem yc82_36 : block (columnOK true (flip 82) yv82 ws angular82) 36 1 = true := by decide +kernel
theorem yc82_37 : block (columnOK true (flip 82) yv82 ws angular82) 37 1 = true := by decide +kernel
theorem yc82_38 : block (columnOK true (flip 82) yv82 ws angular82) 38 1 = true := by decide +kernel
theorem yc82_39 : block (columnOK true (flip 82) yv82 ws angular82) 39 1 = true := by decide +kernel
theorem yc82_40 : block (columnOK true (flip 82) yv82 ws angular82) 40 1 = true := by decide +kernel
theorem yc82_41 : block (columnOK true (flip 82) yv82 ws angular82) 41 1 = true := by decide +kernel
theorem yc82_42 : block (columnOK true (flip 82) yv82 ws angular82) 42 1 = true := by decide +kernel
theorem yc82_43 : block (columnOK true (flip 82) yv82 ws angular82) 43 1 = true := by decide +kernel
theorem yc82_44 : block (columnOK true (flip 82) yv82 ws angular82) 44 1 = true := by decide +kernel
theorem yc82_45 : block (columnOK true (flip 82) yv82 ws angular82) 45 1 = true := by decide +kernel
theorem yc82_46 : block (columnOK true (flip 82) yv82 ws angular82) 46 1 = true := by decide +kernel
theorem yc82_47 : block (columnOK true (flip 82) yv82 ws angular82) 47 1 = true := by decide +kernel
theorem yc82_48 : block (columnOK true (flip 82) yv82 ws angular82) 48 1 = true := by decide +kernel
theorem yc82_49 : block (columnOK true (flip 82) yv82 ws angular82) 49 1 = true := by decide +kernel
theorem yc82_50 : block (columnOK true (flip 82) yv82 ws angular82) 50 1 = true := by decide +kernel
theorem yc82_51 : block (columnOK true (flip 82) yv82 ws angular82) 51 1 = true := by decide +kernel
theorem yc82_52 : block (columnOK true (flip 82) yv82 ws angular82) 52 1 = true := by decide +kernel
theorem yc82_53 : block (columnOK true (flip 82) yv82 ws angular82) 53 1 = true := by decide +kernel
theorem yc82_54 : block (columnOK true (flip 82) yv82 ws angular82) 54 1 = true := by decide +kernel
theorem yc82_55 : block (columnOK true (flip 82) yv82 ws angular82) 55 1 = true := by decide +kernel
theorem yc82_56 : block (columnOK true (flip 82) yv82 ws angular82) 56 1 = true := by decide +kernel
theorem yc82_57 : block (columnOK true (flip 82) yv82 ws angular82) 57 1 = true := by decide +kernel
theorem yc82_58 : block (columnOK true (flip 82) yv82 ws angular82) 58 1 = true := by decide +kernel
theorem yc82_59 : block (columnOK true (flip 82) yv82 ws angular82) 59 1 = true := by decide +kernel
theorem yc82_60 : block (columnOK true (flip 82) yv82 ws angular82) 60 1 = true := by decide +kernel
theorem yc82 : every (columnOK true (flip 82) yv82 ws angular82) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc82_0 yc82_1 rfl rfl) yc82_2 rfl rfl) yc82_3 rfl rfl) yc82_4 rfl rfl) yc82_5 rfl rfl) yc82_6 rfl rfl) yc82_7 rfl rfl) yc82_8 rfl rfl) yc82_9 rfl rfl) yc82_10 rfl rfl) yc82_11 rfl rfl) yc82_12 rfl rfl) yc82_13 rfl rfl) yc82_14 rfl rfl) yc82_15 rfl rfl) yc82_16 rfl rfl) yc82_17 rfl rfl) yc82_18 rfl rfl) yc82_19 rfl rfl) yc82_20 rfl rfl) yc82_21 rfl rfl) yc82_22 rfl rfl) yc82_23 rfl rfl) yc82_24 rfl rfl) yc82_25 rfl rfl) yc82_26 rfl rfl) yc82_27 rfl rfl) yc82_28 rfl rfl) yc82_29 rfl rfl) yc82_30 rfl rfl) yc82_31 rfl rfl) yc82_32 rfl rfl) yc82_33 rfl rfl) yc82_34 rfl rfl) yc82_35 rfl rfl) yc82_36 rfl rfl) yc82_37 rfl rfl) yc82_38 rfl rfl) yc82_39 rfl rfl) yc82_40 rfl rfl) yc82_41 rfl rfl) yc82_42 rfl rfl) yc82_43 rfl rfl) yc82_44 rfl rfl) yc82_45 rfl rfl) yc82_46 rfl rfl) yc82_47 rfl rfl) yc82_48 rfl rfl) yc82_49 rfl rfl) yc82_50 rfl rfl) yc82_51 rfl rfl) yc82_52 rfl rfl) yc82_53 rfl rfl) yc82_54 rfl rfl) yc82_55 rfl rfl) yc82_56 rfl rfl) yc82_57 rfl rfl) yc82_58 rfl rfl) yc82_59 rfl rfl) yc82_60 rfl rfl)
theorem yl82 : link 1026 true (flip 82) (read b82) yv82 ws angular82 = true :=
  linkFull yt82 yc82 (by decide +kernel)
theorem mid82 : intermediateOK angular82 = true := by decide +kernel
theorem yc179_0 : block (columnOK true (flip 179) yv82 ws angular179) 0 1 = true := by decide +kernel
theorem yc179_1 : block (columnOK true (flip 179) yv82 ws angular179) 1 1 = true := by decide +kernel
theorem yc179_2 : block (columnOK true (flip 179) yv82 ws angular179) 2 1 = true := by decide +kernel
theorem yc179_3 : block (columnOK true (flip 179) yv82 ws angular179) 3 1 = true := by decide +kernel
theorem yc179_4 : block (columnOK true (flip 179) yv82 ws angular179) 4 1 = true := by decide +kernel
theorem yc179_5 : block (columnOK true (flip 179) yv82 ws angular179) 5 1 = true := by decide +kernel
theorem yc179_6 : block (columnOK true (flip 179) yv82 ws angular179) 6 1 = true := by decide +kernel
theorem yc179_7 : block (columnOK true (flip 179) yv82 ws angular179) 7 1 = true := by decide +kernel
theorem yc179_8 : block (columnOK true (flip 179) yv82 ws angular179) 8 1 = true := by decide +kernel
theorem yc179_9 : block (columnOK true (flip 179) yv82 ws angular179) 9 1 = true := by decide +kernel
theorem yc179_10 : block (columnOK true (flip 179) yv82 ws angular179) 10 1 = true := by decide +kernel
theorem yc179_11 : block (columnOK true (flip 179) yv82 ws angular179) 11 1 = true := by decide +kernel
theorem yc179_12 : block (columnOK true (flip 179) yv82 ws angular179) 12 1 = true := by decide +kernel
theorem yc179_13 : block (columnOK true (flip 179) yv82 ws angular179) 13 1 = true := by decide +kernel
theorem yc179_14 : block (columnOK true (flip 179) yv82 ws angular179) 14 1 = true := by decide +kernel
theorem yc179_15 : block (columnOK true (flip 179) yv82 ws angular179) 15 1 = true := by decide +kernel
theorem yc179_16 : block (columnOK true (flip 179) yv82 ws angular179) 16 1 = true := by decide +kernel
theorem yc179_17 : block (columnOK true (flip 179) yv82 ws angular179) 17 1 = true := by decide +kernel
theorem yc179_18 : block (columnOK true (flip 179) yv82 ws angular179) 18 1 = true := by decide +kernel
theorem yc179_19 : block (columnOK true (flip 179) yv82 ws angular179) 19 1 = true := by decide +kernel
theorem yc179_20 : block (columnOK true (flip 179) yv82 ws angular179) 20 1 = true := by decide +kernel
theorem yc179_21 : block (columnOK true (flip 179) yv82 ws angular179) 21 1 = true := by decide +kernel
theorem yc179_22 : block (columnOK true (flip 179) yv82 ws angular179) 22 1 = true := by decide +kernel
theorem yc179_23 : block (columnOK true (flip 179) yv82 ws angular179) 23 1 = true := by decide +kernel
theorem yc179_24 : block (columnOK true (flip 179) yv82 ws angular179) 24 1 = true := by decide +kernel
theorem yc179_25 : block (columnOK true (flip 179) yv82 ws angular179) 25 1 = true := by decide +kernel
theorem yc179_26 : block (columnOK true (flip 179) yv82 ws angular179) 26 1 = true := by decide +kernel
theorem yc179_27 : block (columnOK true (flip 179) yv82 ws angular179) 27 1 = true := by decide +kernel
theorem yc179_28 : block (columnOK true (flip 179) yv82 ws angular179) 28 1 = true := by decide +kernel
theorem yc179_29 : block (columnOK true (flip 179) yv82 ws angular179) 29 1 = true := by decide +kernel
theorem yc179_30 : block (columnOK true (flip 179) yv82 ws angular179) 30 1 = true := by decide +kernel
theorem yc179_31 : block (columnOK true (flip 179) yv82 ws angular179) 31 1 = true := by decide +kernel
theorem yc179_32 : block (columnOK true (flip 179) yv82 ws angular179) 32 1 = true := by decide +kernel
theorem yc179_33 : block (columnOK true (flip 179) yv82 ws angular179) 33 1 = true := by decide +kernel
theorem yc179_34 : block (columnOK true (flip 179) yv82 ws angular179) 34 1 = true := by decide +kernel
theorem yc179_35 : block (columnOK true (flip 179) yv82 ws angular179) 35 1 = true := by decide +kernel
theorem yc179_36 : block (columnOK true (flip 179) yv82 ws angular179) 36 1 = true := by decide +kernel
theorem yc179_37 : block (columnOK true (flip 179) yv82 ws angular179) 37 1 = true := by decide +kernel
theorem yc179_38 : block (columnOK true (flip 179) yv82 ws angular179) 38 1 = true := by decide +kernel
theorem yc179_39 : block (columnOK true (flip 179) yv82 ws angular179) 39 1 = true := by decide +kernel
theorem yc179_40 : block (columnOK true (flip 179) yv82 ws angular179) 40 1 = true := by decide +kernel
theorem yc179_41 : block (columnOK true (flip 179) yv82 ws angular179) 41 1 = true := by decide +kernel
theorem yc179_42 : block (columnOK true (flip 179) yv82 ws angular179) 42 1 = true := by decide +kernel
theorem yc179_43 : block (columnOK true (flip 179) yv82 ws angular179) 43 1 = true := by decide +kernel
theorem yc179_44 : block (columnOK true (flip 179) yv82 ws angular179) 44 1 = true := by decide +kernel
theorem yc179_45 : block (columnOK true (flip 179) yv82 ws angular179) 45 1 = true := by decide +kernel
theorem yc179_46 : block (columnOK true (flip 179) yv82 ws angular179) 46 1 = true := by decide +kernel
theorem yc179_47 : block (columnOK true (flip 179) yv82 ws angular179) 47 1 = true := by decide +kernel
theorem yc179_48 : block (columnOK true (flip 179) yv82 ws angular179) 48 1 = true := by decide +kernel
theorem yc179_49 : block (columnOK true (flip 179) yv82 ws angular179) 49 1 = true := by decide +kernel
theorem yc179_50 : block (columnOK true (flip 179) yv82 ws angular179) 50 1 = true := by decide +kernel
theorem yc179_51 : block (columnOK true (flip 179) yv82 ws angular179) 51 1 = true := by decide +kernel
theorem yc179_52 : block (columnOK true (flip 179) yv82 ws angular179) 52 1 = true := by decide +kernel
theorem yc179_53 : block (columnOK true (flip 179) yv82 ws angular179) 53 1 = true := by decide +kernel
theorem yc179_54 : block (columnOK true (flip 179) yv82 ws angular179) 54 1 = true := by decide +kernel
theorem yc179_55 : block (columnOK true (flip 179) yv82 ws angular179) 55 1 = true := by decide +kernel
theorem yc179_56 : block (columnOK true (flip 179) yv82 ws angular179) 56 1 = true := by decide +kernel
theorem yc179_57 : block (columnOK true (flip 179) yv82 ws angular179) 57 1 = true := by decide +kernel
theorem yc179_58 : block (columnOK true (flip 179) yv82 ws angular179) 58 1 = true := by decide +kernel
theorem yc179_59 : block (columnOK true (flip 179) yv82 ws angular179) 59 1 = true := by decide +kernel
theorem yc179_60 : block (columnOK true (flip 179) yv82 ws angular179) 60 1 = true := by decide +kernel
theorem yc179 : every (columnOK true (flip 179) yv82 ws angular179) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc179_0 yc179_1 rfl rfl) yc179_2 rfl rfl) yc179_3 rfl rfl) yc179_4 rfl rfl) yc179_5 rfl rfl) yc179_6 rfl rfl) yc179_7 rfl rfl) yc179_8 rfl rfl) yc179_9 rfl rfl) yc179_10 rfl rfl) yc179_11 rfl rfl) yc179_12 rfl rfl) yc179_13 rfl rfl) yc179_14 rfl rfl) yc179_15 rfl rfl) yc179_16 rfl rfl) yc179_17 rfl rfl) yc179_18 rfl rfl) yc179_19 rfl rfl) yc179_20 rfl rfl) yc179_21 rfl rfl) yc179_22 rfl rfl) yc179_23 rfl rfl) yc179_24 rfl rfl) yc179_25 rfl rfl) yc179_26 rfl rfl) yc179_27 rfl rfl) yc179_28 rfl rfl) yc179_29 rfl rfl) yc179_30 rfl rfl) yc179_31 rfl rfl) yc179_32 rfl rfl) yc179_33 rfl rfl) yc179_34 rfl rfl) yc179_35 rfl rfl) yc179_36 rfl rfl) yc179_37 rfl rfl) yc179_38 rfl rfl) yc179_39 rfl rfl) yc179_40 rfl rfl) yc179_41 rfl rfl) yc179_42 rfl rfl) yc179_43 rfl rfl) yc179_44 rfl rfl) yc179_45 rfl rfl) yc179_46 rfl rfl) yc179_47 rfl rfl) yc179_48 rfl rfl) yc179_49 rfl rfl) yc179_50 rfl rfl) yc179_51 rfl rfl) yc179_52 rfl rfl) yc179_53 rfl rfl) yc179_54 rfl rfl) yc179_55 rfl rfl) yc179_56 rfl rfl) yc179_57 rfl rfl) yc179_58 rfl rfl) yc179_59 rfl rfl) yc179_60 rfl rfl)
theorem yl179 : link 1026 true (flip 179) (read b82) yv82 ws angular179 = true :=
  linkFull yt82 yc179 (by decide +kernel)
theorem mid179 : intermediateOK angular179 = true := by decide +kernel
