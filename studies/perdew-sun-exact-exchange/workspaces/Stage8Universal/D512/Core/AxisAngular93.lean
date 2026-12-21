import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a93 : Data := yReal 93
def b93 : Data := yImag 93
theorem yr93_0 : block (angChecks 93 a93 b93) 0 34 = true := angBlock_to_block 93 a93 b93 0 34 (by decide +kernel)
theorem yr93_1 : block (angChecks 93 a93 b93) 34 34 = true := angBlock_to_block 93 a93 b93 34 34 (by decide +kernel)
theorem yr93_2 : block (angChecks 93 a93 b93) 68 34 = true := angBlock_to_block 93 a93 b93 68 34 (by decide +kernel)
theorem yr93_3 : block (angChecks 93 a93 b93) 102 34 = true := angBlock_to_block 93 a93 b93 102 34 (by decide +kernel)
theorem yr93_4 : block (angChecks 93 a93 b93) 136 34 = true := angBlock_to_block 93 a93 b93 136 34 (by decide +kernel)
theorem yr93_5 : block (angChecks 93 a93 b93) 170 34 = true := angBlock_to_block 93 a93 b93 170 34 (by decide +kernel)
theorem yr93_6 : block (angChecks 93 a93 b93) 204 34 = true := angBlock_to_block 93 a93 b93 204 34 (by decide +kernel)
theorem yr93_7 : block (angChecks 93 a93 b93) 238 34 = true := angBlock_to_block 93 a93 b93 238 34 (by decide +kernel)
theorem yr93_8 : block (angChecks 93 a93 b93) 272 34 = true := angBlock_to_block 93 a93 b93 272 34 (by decide +kernel)
theorem yr93_9 : block (angChecks 93 a93 b93) 306 34 = true := angBlock_to_block 93 a93 b93 306 34 (by decide +kernel)
theorem yr93_10 : block (angChecks 93 a93 b93) 340 34 = true := angBlock_to_block 93 a93 b93 340 34 (by decide +kernel)
theorem yr93_11 : block (angChecks 93 a93 b93) 374 34 = true := angBlock_to_block 93 a93 b93 374 34 (by decide +kernel)
theorem yr93_12 : block (angChecks 93 a93 b93) 408 34 = true := angBlock_to_block 93 a93 b93 408 34 (by decide +kernel)
theorem yr93_13 : block (angChecks 93 a93 b93) 442 34 = true := angBlock_to_block 93 a93 b93 442 34 (by decide +kernel)
theorem yr93_14 : block (angChecks 93 a93 b93) 476 34 = true := angBlock_to_block 93 a93 b93 476 34 (by decide +kernel)
theorem yr93_15 : block (angChecks 93 a93 b93) 510 34 = true := angBlock_to_block 93 a93 b93 510 34 (by decide +kernel)
theorem yr93_16 : block (angChecks 93 a93 b93) 544 34 = true := angBlock_to_block 93 a93 b93 544 34 (by decide +kernel)
theorem yr93_17 : block (angChecks 93 a93 b93) 578 34 = true := angBlock_to_block 93 a93 b93 578 34 (by decide +kernel)
theorem yr93_18 : block (angChecks 93 a93 b93) 612 34 = true := angBlock_to_block 93 a93 b93 612 34 (by decide +kernel)
theorem yr93_19 : block (angChecks 93 a93 b93) 646 34 = true := angBlock_to_block 93 a93 b93 646 34 (by decide +kernel)
theorem yr93_20 : block (angChecks 93 a93 b93) 680 34 = true := angBlock_to_block 93 a93 b93 680 34 (by decide +kernel)
theorem yr93_21 : block (angChecks 93 a93 b93) 714 34 = true := angBlock_to_block 93 a93 b93 714 34 (by decide +kernel)
theorem yr93_22 : block (angChecks 93 a93 b93) 748 34 = true := angBlock_to_block 93 a93 b93 748 34 (by decide +kernel)
theorem yr93_23 : block (angChecks 93 a93 b93) 782 34 = true := angBlock_to_block 93 a93 b93 782 34 (by decide +kernel)
theorem yr93_24 : block (angChecks 93 a93 b93) 816 34 = true := angBlock_to_block 93 a93 b93 816 34 (by decide +kernel)
theorem yr93_25 : block (angChecks 93 a93 b93) 850 34 = true := angBlock_to_block 93 a93 b93 850 34 (by decide +kernel)
theorem yr93_26 : block (angChecks 93 a93 b93) 884 34 = true := angBlock_to_block 93 a93 b93 884 34 (by decide +kernel)
theorem yr93_27 : block (angChecks 93 a93 b93) 918 34 = true := angBlock_to_block 93 a93 b93 918 34 (by decide +kernel)
theorem yr93_28 : block (angChecks 93 a93 b93) 952 34 = true := angBlock_to_block 93 a93 b93 952 34 (by decide +kernel)
theorem yr93_29 : block (angChecks 93 a93 b93) 986 34 = true := angBlock_to_block 93 a93 b93 986 34 (by decide +kernel)
theorem yr93_30 : block (angChecks 93 a93 b93) 1020 6 = true := angBlock_to_block 93 a93 b93 1020 6 (by decide +kernel)
theorem yr93 : angularOK (ycell 93) (read a93) (read b93) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr93_0 yr93_1 rfl rfl) yr93_2 rfl rfl) yr93_3 rfl rfl) yr93_4 rfl rfl) yr93_5 rfl rfl) yr93_6 rfl rfl) yr93_7 rfl rfl) yr93_8 rfl rfl) yr93_9 rfl rfl) yr93_10 rfl rfl) yr93_11 rfl rfl) yr93_12 rfl rfl) yr93_13 rfl rfl) yr93_14 rfl rfl) yr93_15 rfl rfl) yr93_16 rfl rfl) yr93_17 rfl rfl) yr93_18 rfl rfl) yr93_19 rfl rfl) yr93_20 rfl rfl) yr93_21 rfl rfl) yr93_22 rfl rfl) yr93_23 rfl rfl) yr93_24 rfl rfl) yr93_25 rfl rfl) yr93_26 rfl rfl) yr93_27 rfl rfl) yr93_28 rfl rfl) yr93_29 rfl rfl) yr93_30 rfl rfl) (by decide +kernel)

def yv93 : PackedRows := yPacked 93
theorem yt93_0 : block (taylorOK (read b93) yv93) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 0 65 (by decide +kernel)
theorem yt93_1 : block (taylorOK (read b93) yv93) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 65 65 (by decide +kernel)
theorem yt93_2 : block (taylorOK (read b93) yv93) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 130 65 (by decide +kernel)
theorem yt93_3 : block (taylorOK (read b93) yv93) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 195 65 (by decide +kernel)
theorem yt93_4 : block (taylorOK (read b93) yv93) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 260 65 (by decide +kernel)
theorem yt93_5 : block (taylorOK (read b93) yv93) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 325 65 (by decide +kernel)
theorem yt93_6 : block (taylorOK (read b93) yv93) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 390 65 (by decide +kernel)
theorem yt93_7 : block (taylorOK (read b93) yv93) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 455 65 (by decide +kernel)
theorem yt93_8 : block (taylorOK (read b93) yv93) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 520 65 (by decide +kernel)
theorem yt93_9 : block (taylorOK (read b93) yv93) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 585 65 (by decide +kernel)
theorem yt93_10 : block (taylorOK (read b93) yv93) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 650 65 (by decide +kernel)
theorem yt93_11 : block (taylorOK (read b93) yv93) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 715 65 (by decide +kernel)
theorem yt93_12 : block (taylorOK (read b93) yv93) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 780 65 (by decide +kernel)
theorem yt93_13 : block (taylorOK (read b93) yv93) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 845 65 (by decide +kernel)
theorem yt93_14 : block (taylorOK (read b93) yv93) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 910 65 (by decide +kernel)
theorem yt93_15 : block (taylorOK (read b93) yv93) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b93 yv93 975 51 (by decide +kernel)
theorem yt93 : every (taylorOK (read b93) yv93) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt93_0 yt93_1 rfl rfl) yt93_2 rfl rfl) yt93_3 rfl rfl) yt93_4 rfl rfl) yt93_5 rfl rfl) yt93_6 rfl rfl) yt93_7 rfl rfl) yt93_8 rfl rfl) yt93_9 rfl rfl) yt93_10 rfl rfl) yt93_11 rfl rfl) yt93_12 rfl rfl) yt93_13 rfl rfl) yt93_14 rfl rfl) yt93_15 rfl rfl)
theorem yc93_0 : block (columnOK true (flip 93) yv93 ws angular93) 0 1 = true := by decide +kernel
theorem yc93_1 : block (columnOK true (flip 93) yv93 ws angular93) 1 1 = true := by decide +kernel
theorem yc93_2 : block (columnOK true (flip 93) yv93 ws angular93) 2 1 = true := by decide +kernel
theorem yc93_3 : block (columnOK true (flip 93) yv93 ws angular93) 3 1 = true := by decide +kernel
theorem yc93_4 : block (columnOK true (flip 93) yv93 ws angular93) 4 1 = true := by decide +kernel
theorem yc93_5 : block (columnOK true (flip 93) yv93 ws angular93) 5 1 = true := by decide +kernel
theorem yc93_6 : block (columnOK true (flip 93) yv93 ws angular93) 6 1 = true := by decide +kernel
theorem yc93_7 : block (columnOK true (flip 93) yv93 ws angular93) 7 1 = true := by decide +kernel
theorem yc93_8 : block (columnOK true (flip 93) yv93 ws angular93) 8 1 = true := by decide +kernel
theorem yc93_9 : block (columnOK true (flip 93) yv93 ws angular93) 9 1 = true := by decide +kernel
theorem yc93_10 : block (columnOK true (flip 93) yv93 ws angular93) 10 1 = true := by decide +kernel
theorem yc93_11 : block (columnOK true (flip 93) yv93 ws angular93) 11 1 = true := by decide +kernel
theorem yc93_12 : block (columnOK true (flip 93) yv93 ws angular93) 12 1 = true := by decide +kernel
theorem yc93_13 : block (columnOK true (flip 93) yv93 ws angular93) 13 1 = true := by decide +kernel
theorem yc93_14 : block (columnOK true (flip 93) yv93 ws angular93) 14 1 = true := by decide +kernel
theorem yc93_15 : block (columnOK true (flip 93) yv93 ws angular93) 15 1 = true := by decide +kernel
theorem yc93_16 : block (columnOK true (flip 93) yv93 ws angular93) 16 1 = true := by decide +kernel
theorem yc93_17 : block (columnOK true (flip 93) yv93 ws angular93) 17 1 = true := by decide +kernel
theorem yc93_18 : block (columnOK true (flip 93) yv93 ws angular93) 18 1 = true := by decide +kernel
theorem yc93_19 : block (columnOK true (flip 93) yv93 ws angular93) 19 1 = true := by decide +kernel
theorem yc93_20 : block (columnOK true (flip 93) yv93 ws angular93) 20 1 = true := by decide +kernel
theorem yc93_21 : block (columnOK true (flip 93) yv93 ws angular93) 21 1 = true := by decide +kernel
theorem yc93_22 : block (columnOK true (flip 93) yv93 ws angular93) 22 1 = true := by decide +kernel
theorem yc93_23 : block (columnOK true (flip 93) yv93 ws angular93) 23 1 = true := by decide +kernel
theorem yc93_24 : block (columnOK true (flip 93) yv93 ws angular93) 24 1 = true := by decide +kernel
theorem yc93_25 : block (columnOK true (flip 93) yv93 ws angular93) 25 1 = true := by decide +kernel
theorem yc93_26 : block (columnOK true (flip 93) yv93 ws angular93) 26 1 = true := by decide +kernel
theorem yc93_27 : block (columnOK true (flip 93) yv93 ws angular93) 27 1 = true := by decide +kernel
theorem yc93_28 : block (columnOK true (flip 93) yv93 ws angular93) 28 1 = true := by decide +kernel
theorem yc93_29 : block (columnOK true (flip 93) yv93 ws angular93) 29 1 = true := by decide +kernel
theorem yc93_30 : block (columnOK true (flip 93) yv93 ws angular93) 30 1 = true := by decide +kernel
theorem yc93_31 : block (columnOK true (flip 93) yv93 ws angular93) 31 1 = true := by decide +kernel
theorem yc93_32 : block (columnOK true (flip 93) yv93 ws angular93) 32 1 = true := by decide +kernel
theorem yc93_33 : block (columnOK true (flip 93) yv93 ws angular93) 33 1 = true := by decide +kernel
theorem yc93_34 : block (columnOK true (flip 93) yv93 ws angular93) 34 1 = true := by decide +kernel
theorem yc93_35 : block (columnOK true (flip 93) yv93 ws angular93) 35 1 = true := by decide +kernel
theorem yc93_36 : block (columnOK true (flip 93) yv93 ws angular93) 36 1 = true := by decide +kernel
theorem yc93_37 : block (columnOK true (flip 93) yv93 ws angular93) 37 1 = true := by decide +kernel
theorem yc93_38 : block (columnOK true (flip 93) yv93 ws angular93) 38 1 = true := by decide +kernel
theorem yc93_39 : block (columnOK true (flip 93) yv93 ws angular93) 39 1 = true := by decide +kernel
theorem yc93_40 : block (columnOK true (flip 93) yv93 ws angular93) 40 1 = true := by decide +kernel
theorem yc93_41 : block (columnOK true (flip 93) yv93 ws angular93) 41 1 = true := by decide +kernel
theorem yc93_42 : block (columnOK true (flip 93) yv93 ws angular93) 42 1 = true := by decide +kernel
theorem yc93_43 : block (columnOK true (flip 93) yv93 ws angular93) 43 1 = true := by decide +kernel
theorem yc93_44 : block (columnOK true (flip 93) yv93 ws angular93) 44 1 = true := by decide +kernel
theorem yc93_45 : block (columnOK true (flip 93) yv93 ws angular93) 45 1 = true := by decide +kernel
theorem yc93_46 : block (columnOK true (flip 93) yv93 ws angular93) 46 1 = true := by decide +kernel
theorem yc93_47 : block (columnOK true (flip 93) yv93 ws angular93) 47 1 = true := by decide +kernel
theorem yc93_48 : block (columnOK true (flip 93) yv93 ws angular93) 48 1 = true := by decide +kernel
theorem yc93_49 : block (columnOK true (flip 93) yv93 ws angular93) 49 1 = true := by decide +kernel
theorem yc93_50 : block (columnOK true (flip 93) yv93 ws angular93) 50 1 = true := by decide +kernel
theorem yc93_51 : block (columnOK true (flip 93) yv93 ws angular93) 51 1 = true := by decide +kernel
theorem yc93_52 : block (columnOK true (flip 93) yv93 ws angular93) 52 1 = true := by decide +kernel
theorem yc93_53 : block (columnOK true (flip 93) yv93 ws angular93) 53 1 = true := by decide +kernel
theorem yc93_54 : block (columnOK true (flip 93) yv93 ws angular93) 54 1 = true := by decide +kernel
theorem yc93_55 : block (columnOK true (flip 93) yv93 ws angular93) 55 1 = true := by decide +kernel
theorem yc93_56 : block (columnOK true (flip 93) yv93 ws angular93) 56 1 = true := by decide +kernel
theorem yc93_57 : block (columnOK true (flip 93) yv93 ws angular93) 57 1 = true := by decide +kernel
theorem yc93_58 : block (columnOK true (flip 93) yv93 ws angular93) 58 1 = true := by decide +kernel
theorem yc93_59 : block (columnOK true (flip 93) yv93 ws angular93) 59 1 = true := by decide +kernel
theorem yc93_60 : block (columnOK true (flip 93) yv93 ws angular93) 60 1 = true := by decide +kernel
theorem yc93 : every (columnOK true (flip 93) yv93 ws angular93) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc93_0 yc93_1 rfl rfl) yc93_2 rfl rfl) yc93_3 rfl rfl) yc93_4 rfl rfl) yc93_5 rfl rfl) yc93_6 rfl rfl) yc93_7 rfl rfl) yc93_8 rfl rfl) yc93_9 rfl rfl) yc93_10 rfl rfl) yc93_11 rfl rfl) yc93_12 rfl rfl) yc93_13 rfl rfl) yc93_14 rfl rfl) yc93_15 rfl rfl) yc93_16 rfl rfl) yc93_17 rfl rfl) yc93_18 rfl rfl) yc93_19 rfl rfl) yc93_20 rfl rfl) yc93_21 rfl rfl) yc93_22 rfl rfl) yc93_23 rfl rfl) yc93_24 rfl rfl) yc93_25 rfl rfl) yc93_26 rfl rfl) yc93_27 rfl rfl) yc93_28 rfl rfl) yc93_29 rfl rfl) yc93_30 rfl rfl) yc93_31 rfl rfl) yc93_32 rfl rfl) yc93_33 rfl rfl) yc93_34 rfl rfl) yc93_35 rfl rfl) yc93_36 rfl rfl) yc93_37 rfl rfl) yc93_38 rfl rfl) yc93_39 rfl rfl) yc93_40 rfl rfl) yc93_41 rfl rfl) yc93_42 rfl rfl) yc93_43 rfl rfl) yc93_44 rfl rfl) yc93_45 rfl rfl) yc93_46 rfl rfl) yc93_47 rfl rfl) yc93_48 rfl rfl) yc93_49 rfl rfl) yc93_50 rfl rfl) yc93_51 rfl rfl) yc93_52 rfl rfl) yc93_53 rfl rfl) yc93_54 rfl rfl) yc93_55 rfl rfl) yc93_56 rfl rfl) yc93_57 rfl rfl) yc93_58 rfl rfl) yc93_59 rfl rfl) yc93_60 rfl rfl)
theorem yl93 : link 1026 true (flip 93) (read b93) yv93 ws angular93 = true :=
  linkFull yt93 yc93 (by decide +kernel)
theorem mid93 : intermediateOK angular93 = true := by decide +kernel
theorem yc190_0 : block (columnOK true (flip 190) yv93 ws angular190) 0 1 = true := by decide +kernel
theorem yc190_1 : block (columnOK true (flip 190) yv93 ws angular190) 1 1 = true := by decide +kernel
theorem yc190_2 : block (columnOK true (flip 190) yv93 ws angular190) 2 1 = true := by decide +kernel
theorem yc190_3 : block (columnOK true (flip 190) yv93 ws angular190) 3 1 = true := by decide +kernel
theorem yc190_4 : block (columnOK true (flip 190) yv93 ws angular190) 4 1 = true := by decide +kernel
theorem yc190_5 : block (columnOK true (flip 190) yv93 ws angular190) 5 1 = true := by decide +kernel
theorem yc190_6 : block (columnOK true (flip 190) yv93 ws angular190) 6 1 = true := by decide +kernel
theorem yc190_7 : block (columnOK true (flip 190) yv93 ws angular190) 7 1 = true := by decide +kernel
theorem yc190_8 : block (columnOK true (flip 190) yv93 ws angular190) 8 1 = true := by decide +kernel
theorem yc190_9 : block (columnOK true (flip 190) yv93 ws angular190) 9 1 = true := by decide +kernel
theorem yc190_10 : block (columnOK true (flip 190) yv93 ws angular190) 10 1 = true := by decide +kernel
theorem yc190_11 : block (columnOK true (flip 190) yv93 ws angular190) 11 1 = true := by decide +kernel
theorem yc190_12 : block (columnOK true (flip 190) yv93 ws angular190) 12 1 = true := by decide +kernel
theorem yc190_13 : block (columnOK true (flip 190) yv93 ws angular190) 13 1 = true := by decide +kernel
theorem yc190_14 : block (columnOK true (flip 190) yv93 ws angular190) 14 1 = true := by decide +kernel
theorem yc190_15 : block (columnOK true (flip 190) yv93 ws angular190) 15 1 = true := by decide +kernel
theorem yc190_16 : block (columnOK true (flip 190) yv93 ws angular190) 16 1 = true := by decide +kernel
theorem yc190_17 : block (columnOK true (flip 190) yv93 ws angular190) 17 1 = true := by decide +kernel
theorem yc190_18 : block (columnOK true (flip 190) yv93 ws angular190) 18 1 = true := by decide +kernel
theorem yc190_19 : block (columnOK true (flip 190) yv93 ws angular190) 19 1 = true := by decide +kernel
theorem yc190_20 : block (columnOK true (flip 190) yv93 ws angular190) 20 1 = true := by decide +kernel
theorem yc190_21 : block (columnOK true (flip 190) yv93 ws angular190) 21 1 = true := by decide +kernel
theorem yc190_22 : block (columnOK true (flip 190) yv93 ws angular190) 22 1 = true := by decide +kernel
theorem yc190_23 : block (columnOK true (flip 190) yv93 ws angular190) 23 1 = true := by decide +kernel
theorem yc190_24 : block (columnOK true (flip 190) yv93 ws angular190) 24 1 = true := by decide +kernel
theorem yc190_25 : block (columnOK true (flip 190) yv93 ws angular190) 25 1 = true := by decide +kernel
theorem yc190_26 : block (columnOK true (flip 190) yv93 ws angular190) 26 1 = true := by decide +kernel
theorem yc190_27 : block (columnOK true (flip 190) yv93 ws angular190) 27 1 = true := by decide +kernel
theorem yc190_28 : block (columnOK true (flip 190) yv93 ws angular190) 28 1 = true := by decide +kernel
theorem yc190_29 : block (columnOK true (flip 190) yv93 ws angular190) 29 1 = true := by decide +kernel
theorem yc190_30 : block (columnOK true (flip 190) yv93 ws angular190) 30 1 = true := by decide +kernel
theorem yc190_31 : block (columnOK true (flip 190) yv93 ws angular190) 31 1 = true := by decide +kernel
theorem yc190_32 : block (columnOK true (flip 190) yv93 ws angular190) 32 1 = true := by decide +kernel
theorem yc190_33 : block (columnOK true (flip 190) yv93 ws angular190) 33 1 = true := by decide +kernel
theorem yc190_34 : block (columnOK true (flip 190) yv93 ws angular190) 34 1 = true := by decide +kernel
theorem yc190_35 : block (columnOK true (flip 190) yv93 ws angular190) 35 1 = true := by decide +kernel
theorem yc190_36 : block (columnOK true (flip 190) yv93 ws angular190) 36 1 = true := by decide +kernel
theorem yc190_37 : block (columnOK true (flip 190) yv93 ws angular190) 37 1 = true := by decide +kernel
theorem yc190_38 : block (columnOK true (flip 190) yv93 ws angular190) 38 1 = true := by decide +kernel
theorem yc190_39 : block (columnOK true (flip 190) yv93 ws angular190) 39 1 = true := by decide +kernel
theorem yc190_40 : block (columnOK true (flip 190) yv93 ws angular190) 40 1 = true := by decide +kernel
theorem yc190_41 : block (columnOK true (flip 190) yv93 ws angular190) 41 1 = true := by decide +kernel
theorem yc190_42 : block (columnOK true (flip 190) yv93 ws angular190) 42 1 = true := by decide +kernel
theorem yc190_43 : block (columnOK true (flip 190) yv93 ws angular190) 43 1 = true := by decide +kernel
theorem yc190_44 : block (columnOK true (flip 190) yv93 ws angular190) 44 1 = true := by decide +kernel
theorem yc190_45 : block (columnOK true (flip 190) yv93 ws angular190) 45 1 = true := by decide +kernel
theorem yc190_46 : block (columnOK true (flip 190) yv93 ws angular190) 46 1 = true := by decide +kernel
theorem yc190_47 : block (columnOK true (flip 190) yv93 ws angular190) 47 1 = true := by decide +kernel
theorem yc190_48 : block (columnOK true (flip 190) yv93 ws angular190) 48 1 = true := by decide +kernel
theorem yc190_49 : block (columnOK true (flip 190) yv93 ws angular190) 49 1 = true := by decide +kernel
theorem yc190_50 : block (columnOK true (flip 190) yv93 ws angular190) 50 1 = true := by decide +kernel
theorem yc190_51 : block (columnOK true (flip 190) yv93 ws angular190) 51 1 = true := by decide +kernel
theorem yc190_52 : block (columnOK true (flip 190) yv93 ws angular190) 52 1 = true := by decide +kernel
theorem yc190_53 : block (columnOK true (flip 190) yv93 ws angular190) 53 1 = true := by decide +kernel
theorem yc190_54 : block (columnOK true (flip 190) yv93 ws angular190) 54 1 = true := by decide +kernel
theorem yc190_55 : block (columnOK true (flip 190) yv93 ws angular190) 55 1 = true := by decide +kernel
theorem yc190_56 : block (columnOK true (flip 190) yv93 ws angular190) 56 1 = true := by decide +kernel
theorem yc190_57 : block (columnOK true (flip 190) yv93 ws angular190) 57 1 = true := by decide +kernel
theorem yc190_58 : block (columnOK true (flip 190) yv93 ws angular190) 58 1 = true := by decide +kernel
theorem yc190_59 : block (columnOK true (flip 190) yv93 ws angular190) 59 1 = true := by decide +kernel
theorem yc190_60 : block (columnOK true (flip 190) yv93 ws angular190) 60 1 = true := by decide +kernel
theorem yc190 : every (columnOK true (flip 190) yv93 ws angular190) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc190_0 yc190_1 rfl rfl) yc190_2 rfl rfl) yc190_3 rfl rfl) yc190_4 rfl rfl) yc190_5 rfl rfl) yc190_6 rfl rfl) yc190_7 rfl rfl) yc190_8 rfl rfl) yc190_9 rfl rfl) yc190_10 rfl rfl) yc190_11 rfl rfl) yc190_12 rfl rfl) yc190_13 rfl rfl) yc190_14 rfl rfl) yc190_15 rfl rfl) yc190_16 rfl rfl) yc190_17 rfl rfl) yc190_18 rfl rfl) yc190_19 rfl rfl) yc190_20 rfl rfl) yc190_21 rfl rfl) yc190_22 rfl rfl) yc190_23 rfl rfl) yc190_24 rfl rfl) yc190_25 rfl rfl) yc190_26 rfl rfl) yc190_27 rfl rfl) yc190_28 rfl rfl) yc190_29 rfl rfl) yc190_30 rfl rfl) yc190_31 rfl rfl) yc190_32 rfl rfl) yc190_33 rfl rfl) yc190_34 rfl rfl) yc190_35 rfl rfl) yc190_36 rfl rfl) yc190_37 rfl rfl) yc190_38 rfl rfl) yc190_39 rfl rfl) yc190_40 rfl rfl) yc190_41 rfl rfl) yc190_42 rfl rfl) yc190_43 rfl rfl) yc190_44 rfl rfl) yc190_45 rfl rfl) yc190_46 rfl rfl) yc190_47 rfl rfl) yc190_48 rfl rfl) yc190_49 rfl rfl) yc190_50 rfl rfl) yc190_51 rfl rfl) yc190_52 rfl rfl) yc190_53 rfl rfl) yc190_54 rfl rfl) yc190_55 rfl rfl) yc190_56 rfl rfl) yc190_57 rfl rfl) yc190_58 rfl rfl) yc190_59 rfl rfl) yc190_60 rfl rfl)
theorem yl190 : link 1026 true (flip 190) (read b93) yv93 ws angular190 = true :=
  linkFull yt93 yc190 (by decide +kernel)
theorem mid190 : intermediateOK angular190 = true := by decide +kernel
