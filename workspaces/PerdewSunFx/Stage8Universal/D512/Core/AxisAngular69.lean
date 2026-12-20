import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a69 : Data := yReal 69
def b69 : Data := yImag 69
theorem yr69_0 : block (angChecks 69 a69 b69) 0 34 = true := angBlock_to_block 69 a69 b69 0 34 (by decide +kernel)
theorem yr69_1 : block (angChecks 69 a69 b69) 34 34 = true := angBlock_to_block 69 a69 b69 34 34 (by decide +kernel)
theorem yr69_2 : block (angChecks 69 a69 b69) 68 34 = true := angBlock_to_block 69 a69 b69 68 34 (by decide +kernel)
theorem yr69_3 : block (angChecks 69 a69 b69) 102 34 = true := angBlock_to_block 69 a69 b69 102 34 (by decide +kernel)
theorem yr69_4 : block (angChecks 69 a69 b69) 136 34 = true := angBlock_to_block 69 a69 b69 136 34 (by decide +kernel)
theorem yr69_5 : block (angChecks 69 a69 b69) 170 34 = true := angBlock_to_block 69 a69 b69 170 34 (by decide +kernel)
theorem yr69_6 : block (angChecks 69 a69 b69) 204 34 = true := angBlock_to_block 69 a69 b69 204 34 (by decide +kernel)
theorem yr69_7 : block (angChecks 69 a69 b69) 238 34 = true := angBlock_to_block 69 a69 b69 238 34 (by decide +kernel)
theorem yr69_8 : block (angChecks 69 a69 b69) 272 34 = true := angBlock_to_block 69 a69 b69 272 34 (by decide +kernel)
theorem yr69_9 : block (angChecks 69 a69 b69) 306 34 = true := angBlock_to_block 69 a69 b69 306 34 (by decide +kernel)
theorem yr69_10 : block (angChecks 69 a69 b69) 340 34 = true := angBlock_to_block 69 a69 b69 340 34 (by decide +kernel)
theorem yr69_11 : block (angChecks 69 a69 b69) 374 34 = true := angBlock_to_block 69 a69 b69 374 34 (by decide +kernel)
theorem yr69_12 : block (angChecks 69 a69 b69) 408 34 = true := angBlock_to_block 69 a69 b69 408 34 (by decide +kernel)
theorem yr69_13 : block (angChecks 69 a69 b69) 442 34 = true := angBlock_to_block 69 a69 b69 442 34 (by decide +kernel)
theorem yr69_14 : block (angChecks 69 a69 b69) 476 34 = true := angBlock_to_block 69 a69 b69 476 34 (by decide +kernel)
theorem yr69_15 : block (angChecks 69 a69 b69) 510 34 = true := angBlock_to_block 69 a69 b69 510 34 (by decide +kernel)
theorem yr69_16 : block (angChecks 69 a69 b69) 544 34 = true := angBlock_to_block 69 a69 b69 544 34 (by decide +kernel)
theorem yr69_17 : block (angChecks 69 a69 b69) 578 34 = true := angBlock_to_block 69 a69 b69 578 34 (by decide +kernel)
theorem yr69_18 : block (angChecks 69 a69 b69) 612 34 = true := angBlock_to_block 69 a69 b69 612 34 (by decide +kernel)
theorem yr69_19 : block (angChecks 69 a69 b69) 646 34 = true := angBlock_to_block 69 a69 b69 646 34 (by decide +kernel)
theorem yr69_20 : block (angChecks 69 a69 b69) 680 34 = true := angBlock_to_block 69 a69 b69 680 34 (by decide +kernel)
theorem yr69_21 : block (angChecks 69 a69 b69) 714 34 = true := angBlock_to_block 69 a69 b69 714 34 (by decide +kernel)
theorem yr69_22 : block (angChecks 69 a69 b69) 748 34 = true := angBlock_to_block 69 a69 b69 748 34 (by decide +kernel)
theorem yr69_23 : block (angChecks 69 a69 b69) 782 34 = true := angBlock_to_block 69 a69 b69 782 34 (by decide +kernel)
theorem yr69_24 : block (angChecks 69 a69 b69) 816 34 = true := angBlock_to_block 69 a69 b69 816 34 (by decide +kernel)
theorem yr69_25 : block (angChecks 69 a69 b69) 850 34 = true := angBlock_to_block 69 a69 b69 850 34 (by decide +kernel)
theorem yr69_26 : block (angChecks 69 a69 b69) 884 34 = true := angBlock_to_block 69 a69 b69 884 34 (by decide +kernel)
theorem yr69_27 : block (angChecks 69 a69 b69) 918 34 = true := angBlock_to_block 69 a69 b69 918 34 (by decide +kernel)
theorem yr69_28 : block (angChecks 69 a69 b69) 952 34 = true := angBlock_to_block 69 a69 b69 952 34 (by decide +kernel)
theorem yr69_29 : block (angChecks 69 a69 b69) 986 34 = true := angBlock_to_block 69 a69 b69 986 34 (by decide +kernel)
theorem yr69_30 : block (angChecks 69 a69 b69) 1020 6 = true := angBlock_to_block 69 a69 b69 1020 6 (by decide +kernel)
theorem yr69 : angularOK (ycell 69) (read a69) (read b69) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr69_0 yr69_1 rfl rfl) yr69_2 rfl rfl) yr69_3 rfl rfl) yr69_4 rfl rfl) yr69_5 rfl rfl) yr69_6 rfl rfl) yr69_7 rfl rfl) yr69_8 rfl rfl) yr69_9 rfl rfl) yr69_10 rfl rfl) yr69_11 rfl rfl) yr69_12 rfl rfl) yr69_13 rfl rfl) yr69_14 rfl rfl) yr69_15 rfl rfl) yr69_16 rfl rfl) yr69_17 rfl rfl) yr69_18 rfl rfl) yr69_19 rfl rfl) yr69_20 rfl rfl) yr69_21 rfl rfl) yr69_22 rfl rfl) yr69_23 rfl rfl) yr69_24 rfl rfl) yr69_25 rfl rfl) yr69_26 rfl rfl) yr69_27 rfl rfl) yr69_28 rfl rfl) yr69_29 rfl rfl) yr69_30 rfl rfl) (by decide +kernel)

def yv69 : PackedRows := yPacked 69
theorem yt69_0 : block (taylorOK (read b69) yv69) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 0 65 (by decide +kernel)
theorem yt69_1 : block (taylorOK (read b69) yv69) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 65 65 (by decide +kernel)
theorem yt69_2 : block (taylorOK (read b69) yv69) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 130 65 (by decide +kernel)
theorem yt69_3 : block (taylorOK (read b69) yv69) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 195 65 (by decide +kernel)
theorem yt69_4 : block (taylorOK (read b69) yv69) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 260 65 (by decide +kernel)
theorem yt69_5 : block (taylorOK (read b69) yv69) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 325 65 (by decide +kernel)
theorem yt69_6 : block (taylorOK (read b69) yv69) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 390 65 (by decide +kernel)
theorem yt69_7 : block (taylorOK (read b69) yv69) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 455 65 (by decide +kernel)
theorem yt69_8 : block (taylorOK (read b69) yv69) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 520 65 (by decide +kernel)
theorem yt69_9 : block (taylorOK (read b69) yv69) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 585 65 (by decide +kernel)
theorem yt69_10 : block (taylorOK (read b69) yv69) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 650 65 (by decide +kernel)
theorem yt69_11 : block (taylorOK (read b69) yv69) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 715 65 (by decide +kernel)
theorem yt69_12 : block (taylorOK (read b69) yv69) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 780 65 (by decide +kernel)
theorem yt69_13 : block (taylorOK (read b69) yv69) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 845 65 (by decide +kernel)
theorem yt69_14 : block (taylorOK (read b69) yv69) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 910 65 (by decide +kernel)
theorem yt69_15 : block (taylorOK (read b69) yv69) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b69 yv69 975 51 (by decide +kernel)
theorem yt69 : every (taylorOK (read b69) yv69) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt69_0 yt69_1 rfl rfl) yt69_2 rfl rfl) yt69_3 rfl rfl) yt69_4 rfl rfl) yt69_5 rfl rfl) yt69_6 rfl rfl) yt69_7 rfl rfl) yt69_8 rfl rfl) yt69_9 rfl rfl) yt69_10 rfl rfl) yt69_11 rfl rfl) yt69_12 rfl rfl) yt69_13 rfl rfl) yt69_14 rfl rfl) yt69_15 rfl rfl)
theorem yc69_0 : block (columnOK true (flip 69) yv69 ws angular69) 0 1 = true := by decide +kernel
theorem yc69_1 : block (columnOK true (flip 69) yv69 ws angular69) 1 1 = true := by decide +kernel
theorem yc69_2 : block (columnOK true (flip 69) yv69 ws angular69) 2 1 = true := by decide +kernel
theorem yc69_3 : block (columnOK true (flip 69) yv69 ws angular69) 3 1 = true := by decide +kernel
theorem yc69_4 : block (columnOK true (flip 69) yv69 ws angular69) 4 1 = true := by decide +kernel
theorem yc69_5 : block (columnOK true (flip 69) yv69 ws angular69) 5 1 = true := by decide +kernel
theorem yc69_6 : block (columnOK true (flip 69) yv69 ws angular69) 6 1 = true := by decide +kernel
theorem yc69_7 : block (columnOK true (flip 69) yv69 ws angular69) 7 1 = true := by decide +kernel
theorem yc69_8 : block (columnOK true (flip 69) yv69 ws angular69) 8 1 = true := by decide +kernel
theorem yc69_9 : block (columnOK true (flip 69) yv69 ws angular69) 9 1 = true := by decide +kernel
theorem yc69_10 : block (columnOK true (flip 69) yv69 ws angular69) 10 1 = true := by decide +kernel
theorem yc69_11 : block (columnOK true (flip 69) yv69 ws angular69) 11 1 = true := by decide +kernel
theorem yc69_12 : block (columnOK true (flip 69) yv69 ws angular69) 12 1 = true := by decide +kernel
theorem yc69_13 : block (columnOK true (flip 69) yv69 ws angular69) 13 1 = true := by decide +kernel
theorem yc69_14 : block (columnOK true (flip 69) yv69 ws angular69) 14 1 = true := by decide +kernel
theorem yc69_15 : block (columnOK true (flip 69) yv69 ws angular69) 15 1 = true := by decide +kernel
theorem yc69_16 : block (columnOK true (flip 69) yv69 ws angular69) 16 1 = true := by decide +kernel
theorem yc69_17 : block (columnOK true (flip 69) yv69 ws angular69) 17 1 = true := by decide +kernel
theorem yc69_18 : block (columnOK true (flip 69) yv69 ws angular69) 18 1 = true := by decide +kernel
theorem yc69_19 : block (columnOK true (flip 69) yv69 ws angular69) 19 1 = true := by decide +kernel
theorem yc69_20 : block (columnOK true (flip 69) yv69 ws angular69) 20 1 = true := by decide +kernel
theorem yc69_21 : block (columnOK true (flip 69) yv69 ws angular69) 21 1 = true := by decide +kernel
theorem yc69_22 : block (columnOK true (flip 69) yv69 ws angular69) 22 1 = true := by decide +kernel
theorem yc69_23 : block (columnOK true (flip 69) yv69 ws angular69) 23 1 = true := by decide +kernel
theorem yc69_24 : block (columnOK true (flip 69) yv69 ws angular69) 24 1 = true := by decide +kernel
theorem yc69_25 : block (columnOK true (flip 69) yv69 ws angular69) 25 1 = true := by decide +kernel
theorem yc69_26 : block (columnOK true (flip 69) yv69 ws angular69) 26 1 = true := by decide +kernel
theorem yc69_27 : block (columnOK true (flip 69) yv69 ws angular69) 27 1 = true := by decide +kernel
theorem yc69_28 : block (columnOK true (flip 69) yv69 ws angular69) 28 1 = true := by decide +kernel
theorem yc69_29 : block (columnOK true (flip 69) yv69 ws angular69) 29 1 = true := by decide +kernel
theorem yc69_30 : block (columnOK true (flip 69) yv69 ws angular69) 30 1 = true := by decide +kernel
theorem yc69_31 : block (columnOK true (flip 69) yv69 ws angular69) 31 1 = true := by decide +kernel
theorem yc69_32 : block (columnOK true (flip 69) yv69 ws angular69) 32 1 = true := by decide +kernel
theorem yc69_33 : block (columnOK true (flip 69) yv69 ws angular69) 33 1 = true := by decide +kernel
theorem yc69_34 : block (columnOK true (flip 69) yv69 ws angular69) 34 1 = true := by decide +kernel
theorem yc69_35 : block (columnOK true (flip 69) yv69 ws angular69) 35 1 = true := by decide +kernel
theorem yc69_36 : block (columnOK true (flip 69) yv69 ws angular69) 36 1 = true := by decide +kernel
theorem yc69_37 : block (columnOK true (flip 69) yv69 ws angular69) 37 1 = true := by decide +kernel
theorem yc69_38 : block (columnOK true (flip 69) yv69 ws angular69) 38 1 = true := by decide +kernel
theorem yc69_39 : block (columnOK true (flip 69) yv69 ws angular69) 39 1 = true := by decide +kernel
theorem yc69_40 : block (columnOK true (flip 69) yv69 ws angular69) 40 1 = true := by decide +kernel
theorem yc69_41 : block (columnOK true (flip 69) yv69 ws angular69) 41 1 = true := by decide +kernel
theorem yc69_42 : block (columnOK true (flip 69) yv69 ws angular69) 42 1 = true := by decide +kernel
theorem yc69_43 : block (columnOK true (flip 69) yv69 ws angular69) 43 1 = true := by decide +kernel
theorem yc69_44 : block (columnOK true (flip 69) yv69 ws angular69) 44 1 = true := by decide +kernel
theorem yc69_45 : block (columnOK true (flip 69) yv69 ws angular69) 45 1 = true := by decide +kernel
theorem yc69_46 : block (columnOK true (flip 69) yv69 ws angular69) 46 1 = true := by decide +kernel
theorem yc69_47 : block (columnOK true (flip 69) yv69 ws angular69) 47 1 = true := by decide +kernel
theorem yc69_48 : block (columnOK true (flip 69) yv69 ws angular69) 48 1 = true := by decide +kernel
theorem yc69_49 : block (columnOK true (flip 69) yv69 ws angular69) 49 1 = true := by decide +kernel
theorem yc69_50 : block (columnOK true (flip 69) yv69 ws angular69) 50 1 = true := by decide +kernel
theorem yc69_51 : block (columnOK true (flip 69) yv69 ws angular69) 51 1 = true := by decide +kernel
theorem yc69_52 : block (columnOK true (flip 69) yv69 ws angular69) 52 1 = true := by decide +kernel
theorem yc69_53 : block (columnOK true (flip 69) yv69 ws angular69) 53 1 = true := by decide +kernel
theorem yc69_54 : block (columnOK true (flip 69) yv69 ws angular69) 54 1 = true := by decide +kernel
theorem yc69_55 : block (columnOK true (flip 69) yv69 ws angular69) 55 1 = true := by decide +kernel
theorem yc69_56 : block (columnOK true (flip 69) yv69 ws angular69) 56 1 = true := by decide +kernel
theorem yc69_57 : block (columnOK true (flip 69) yv69 ws angular69) 57 1 = true := by decide +kernel
theorem yc69_58 : block (columnOK true (flip 69) yv69 ws angular69) 58 1 = true := by decide +kernel
theorem yc69_59 : block (columnOK true (flip 69) yv69 ws angular69) 59 1 = true := by decide +kernel
theorem yc69_60 : block (columnOK true (flip 69) yv69 ws angular69) 60 1 = true := by decide +kernel
theorem yc69 : every (columnOK true (flip 69) yv69 ws angular69) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc69_0 yc69_1 rfl rfl) yc69_2 rfl rfl) yc69_3 rfl rfl) yc69_4 rfl rfl) yc69_5 rfl rfl) yc69_6 rfl rfl) yc69_7 rfl rfl) yc69_8 rfl rfl) yc69_9 rfl rfl) yc69_10 rfl rfl) yc69_11 rfl rfl) yc69_12 rfl rfl) yc69_13 rfl rfl) yc69_14 rfl rfl) yc69_15 rfl rfl) yc69_16 rfl rfl) yc69_17 rfl rfl) yc69_18 rfl rfl) yc69_19 rfl rfl) yc69_20 rfl rfl) yc69_21 rfl rfl) yc69_22 rfl rfl) yc69_23 rfl rfl) yc69_24 rfl rfl) yc69_25 rfl rfl) yc69_26 rfl rfl) yc69_27 rfl rfl) yc69_28 rfl rfl) yc69_29 rfl rfl) yc69_30 rfl rfl) yc69_31 rfl rfl) yc69_32 rfl rfl) yc69_33 rfl rfl) yc69_34 rfl rfl) yc69_35 rfl rfl) yc69_36 rfl rfl) yc69_37 rfl rfl) yc69_38 rfl rfl) yc69_39 rfl rfl) yc69_40 rfl rfl) yc69_41 rfl rfl) yc69_42 rfl rfl) yc69_43 rfl rfl) yc69_44 rfl rfl) yc69_45 rfl rfl) yc69_46 rfl rfl) yc69_47 rfl rfl) yc69_48 rfl rfl) yc69_49 rfl rfl) yc69_50 rfl rfl) yc69_51 rfl rfl) yc69_52 rfl rfl) yc69_53 rfl rfl) yc69_54 rfl rfl) yc69_55 rfl rfl) yc69_56 rfl rfl) yc69_57 rfl rfl) yc69_58 rfl rfl) yc69_59 rfl rfl) yc69_60 rfl rfl)
theorem yl69 : link 1026 true (flip 69) (read b69) yv69 ws angular69 = true :=
  linkFull yt69 yc69 (by decide +kernel)
theorem mid69 : intermediateOK angular69 = true := by decide +kernel
theorem yc166_0 : block (columnOK true (flip 166) yv69 ws angular166) 0 1 = true := by decide +kernel
theorem yc166_1 : block (columnOK true (flip 166) yv69 ws angular166) 1 1 = true := by decide +kernel
theorem yc166_2 : block (columnOK true (flip 166) yv69 ws angular166) 2 1 = true := by decide +kernel
theorem yc166_3 : block (columnOK true (flip 166) yv69 ws angular166) 3 1 = true := by decide +kernel
theorem yc166_4 : block (columnOK true (flip 166) yv69 ws angular166) 4 1 = true := by decide +kernel
theorem yc166_5 : block (columnOK true (flip 166) yv69 ws angular166) 5 1 = true := by decide +kernel
theorem yc166_6 : block (columnOK true (flip 166) yv69 ws angular166) 6 1 = true := by decide +kernel
theorem yc166_7 : block (columnOK true (flip 166) yv69 ws angular166) 7 1 = true := by decide +kernel
theorem yc166_8 : block (columnOK true (flip 166) yv69 ws angular166) 8 1 = true := by decide +kernel
theorem yc166_9 : block (columnOK true (flip 166) yv69 ws angular166) 9 1 = true := by decide +kernel
theorem yc166_10 : block (columnOK true (flip 166) yv69 ws angular166) 10 1 = true := by decide +kernel
theorem yc166_11 : block (columnOK true (flip 166) yv69 ws angular166) 11 1 = true := by decide +kernel
theorem yc166_12 : block (columnOK true (flip 166) yv69 ws angular166) 12 1 = true := by decide +kernel
theorem yc166_13 : block (columnOK true (flip 166) yv69 ws angular166) 13 1 = true := by decide +kernel
theorem yc166_14 : block (columnOK true (flip 166) yv69 ws angular166) 14 1 = true := by decide +kernel
theorem yc166_15 : block (columnOK true (flip 166) yv69 ws angular166) 15 1 = true := by decide +kernel
theorem yc166_16 : block (columnOK true (flip 166) yv69 ws angular166) 16 1 = true := by decide +kernel
theorem yc166_17 : block (columnOK true (flip 166) yv69 ws angular166) 17 1 = true := by decide +kernel
theorem yc166_18 : block (columnOK true (flip 166) yv69 ws angular166) 18 1 = true := by decide +kernel
theorem yc166_19 : block (columnOK true (flip 166) yv69 ws angular166) 19 1 = true := by decide +kernel
theorem yc166_20 : block (columnOK true (flip 166) yv69 ws angular166) 20 1 = true := by decide +kernel
theorem yc166_21 : block (columnOK true (flip 166) yv69 ws angular166) 21 1 = true := by decide +kernel
theorem yc166_22 : block (columnOK true (flip 166) yv69 ws angular166) 22 1 = true := by decide +kernel
theorem yc166_23 : block (columnOK true (flip 166) yv69 ws angular166) 23 1 = true := by decide +kernel
theorem yc166_24 : block (columnOK true (flip 166) yv69 ws angular166) 24 1 = true := by decide +kernel
theorem yc166_25 : block (columnOK true (flip 166) yv69 ws angular166) 25 1 = true := by decide +kernel
theorem yc166_26 : block (columnOK true (flip 166) yv69 ws angular166) 26 1 = true := by decide +kernel
theorem yc166_27 : block (columnOK true (flip 166) yv69 ws angular166) 27 1 = true := by decide +kernel
theorem yc166_28 : block (columnOK true (flip 166) yv69 ws angular166) 28 1 = true := by decide +kernel
theorem yc166_29 : block (columnOK true (flip 166) yv69 ws angular166) 29 1 = true := by decide +kernel
theorem yc166_30 : block (columnOK true (flip 166) yv69 ws angular166) 30 1 = true := by decide +kernel
theorem yc166_31 : block (columnOK true (flip 166) yv69 ws angular166) 31 1 = true := by decide +kernel
theorem yc166_32 : block (columnOK true (flip 166) yv69 ws angular166) 32 1 = true := by decide +kernel
theorem yc166_33 : block (columnOK true (flip 166) yv69 ws angular166) 33 1 = true := by decide +kernel
theorem yc166_34 : block (columnOK true (flip 166) yv69 ws angular166) 34 1 = true := by decide +kernel
theorem yc166_35 : block (columnOK true (flip 166) yv69 ws angular166) 35 1 = true := by decide +kernel
theorem yc166_36 : block (columnOK true (flip 166) yv69 ws angular166) 36 1 = true := by decide +kernel
theorem yc166_37 : block (columnOK true (flip 166) yv69 ws angular166) 37 1 = true := by decide +kernel
theorem yc166_38 : block (columnOK true (flip 166) yv69 ws angular166) 38 1 = true := by decide +kernel
theorem yc166_39 : block (columnOK true (flip 166) yv69 ws angular166) 39 1 = true := by decide +kernel
theorem yc166_40 : block (columnOK true (flip 166) yv69 ws angular166) 40 1 = true := by decide +kernel
theorem yc166_41 : block (columnOK true (flip 166) yv69 ws angular166) 41 1 = true := by decide +kernel
theorem yc166_42 : block (columnOK true (flip 166) yv69 ws angular166) 42 1 = true := by decide +kernel
theorem yc166_43 : block (columnOK true (flip 166) yv69 ws angular166) 43 1 = true := by decide +kernel
theorem yc166_44 : block (columnOK true (flip 166) yv69 ws angular166) 44 1 = true := by decide +kernel
theorem yc166_45 : block (columnOK true (flip 166) yv69 ws angular166) 45 1 = true := by decide +kernel
theorem yc166_46 : block (columnOK true (flip 166) yv69 ws angular166) 46 1 = true := by decide +kernel
theorem yc166_47 : block (columnOK true (flip 166) yv69 ws angular166) 47 1 = true := by decide +kernel
theorem yc166_48 : block (columnOK true (flip 166) yv69 ws angular166) 48 1 = true := by decide +kernel
theorem yc166_49 : block (columnOK true (flip 166) yv69 ws angular166) 49 1 = true := by decide +kernel
theorem yc166_50 : block (columnOK true (flip 166) yv69 ws angular166) 50 1 = true := by decide +kernel
theorem yc166_51 : block (columnOK true (flip 166) yv69 ws angular166) 51 1 = true := by decide +kernel
theorem yc166_52 : block (columnOK true (flip 166) yv69 ws angular166) 52 1 = true := by decide +kernel
theorem yc166_53 : block (columnOK true (flip 166) yv69 ws angular166) 53 1 = true := by decide +kernel
theorem yc166_54 : block (columnOK true (flip 166) yv69 ws angular166) 54 1 = true := by decide +kernel
theorem yc166_55 : block (columnOK true (flip 166) yv69 ws angular166) 55 1 = true := by decide +kernel
theorem yc166_56 : block (columnOK true (flip 166) yv69 ws angular166) 56 1 = true := by decide +kernel
theorem yc166_57 : block (columnOK true (flip 166) yv69 ws angular166) 57 1 = true := by decide +kernel
theorem yc166_58 : block (columnOK true (flip 166) yv69 ws angular166) 58 1 = true := by decide +kernel
theorem yc166_59 : block (columnOK true (flip 166) yv69 ws angular166) 59 1 = true := by decide +kernel
theorem yc166_60 : block (columnOK true (flip 166) yv69 ws angular166) 60 1 = true := by decide +kernel
theorem yc166 : every (columnOK true (flip 166) yv69 ws angular166) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc166_0 yc166_1 rfl rfl) yc166_2 rfl rfl) yc166_3 rfl rfl) yc166_4 rfl rfl) yc166_5 rfl rfl) yc166_6 rfl rfl) yc166_7 rfl rfl) yc166_8 rfl rfl) yc166_9 rfl rfl) yc166_10 rfl rfl) yc166_11 rfl rfl) yc166_12 rfl rfl) yc166_13 rfl rfl) yc166_14 rfl rfl) yc166_15 rfl rfl) yc166_16 rfl rfl) yc166_17 rfl rfl) yc166_18 rfl rfl) yc166_19 rfl rfl) yc166_20 rfl rfl) yc166_21 rfl rfl) yc166_22 rfl rfl) yc166_23 rfl rfl) yc166_24 rfl rfl) yc166_25 rfl rfl) yc166_26 rfl rfl) yc166_27 rfl rfl) yc166_28 rfl rfl) yc166_29 rfl rfl) yc166_30 rfl rfl) yc166_31 rfl rfl) yc166_32 rfl rfl) yc166_33 rfl rfl) yc166_34 rfl rfl) yc166_35 rfl rfl) yc166_36 rfl rfl) yc166_37 rfl rfl) yc166_38 rfl rfl) yc166_39 rfl rfl) yc166_40 rfl rfl) yc166_41 rfl rfl) yc166_42 rfl rfl) yc166_43 rfl rfl) yc166_44 rfl rfl) yc166_45 rfl rfl) yc166_46 rfl rfl) yc166_47 rfl rfl) yc166_48 rfl rfl) yc166_49 rfl rfl) yc166_50 rfl rfl) yc166_51 rfl rfl) yc166_52 rfl rfl) yc166_53 rfl rfl) yc166_54 rfl rfl) yc166_55 rfl rfl) yc166_56 rfl rfl) yc166_57 rfl rfl) yc166_58 rfl rfl) yc166_59 rfl rfl) yc166_60 rfl rfl)
theorem yl166 : link 1026 true (flip 166) (read b69) yv69 ws angular166 = true :=
  linkFull yt69 yc166 (by decide +kernel)
theorem mid166 : intermediateOK angular166 = true := by decide +kernel
