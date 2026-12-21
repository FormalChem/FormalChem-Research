import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a81 : Data := yReal 81
def b81 : Data := yImag 81
theorem yr81_0 : block (angChecks 81 a81 b81) 0 34 = true := angBlock_to_block 81 a81 b81 0 34 (by decide +kernel)
theorem yr81_1 : block (angChecks 81 a81 b81) 34 34 = true := angBlock_to_block 81 a81 b81 34 34 (by decide +kernel)
theorem yr81_2 : block (angChecks 81 a81 b81) 68 34 = true := angBlock_to_block 81 a81 b81 68 34 (by decide +kernel)
theorem yr81_3 : block (angChecks 81 a81 b81) 102 34 = true := angBlock_to_block 81 a81 b81 102 34 (by decide +kernel)
theorem yr81_4 : block (angChecks 81 a81 b81) 136 34 = true := angBlock_to_block 81 a81 b81 136 34 (by decide +kernel)
theorem yr81_5 : block (angChecks 81 a81 b81) 170 34 = true := angBlock_to_block 81 a81 b81 170 34 (by decide +kernel)
theorem yr81_6 : block (angChecks 81 a81 b81) 204 34 = true := angBlock_to_block 81 a81 b81 204 34 (by decide +kernel)
theorem yr81_7 : block (angChecks 81 a81 b81) 238 34 = true := angBlock_to_block 81 a81 b81 238 34 (by decide +kernel)
theorem yr81_8 : block (angChecks 81 a81 b81) 272 34 = true := angBlock_to_block 81 a81 b81 272 34 (by decide +kernel)
theorem yr81_9 : block (angChecks 81 a81 b81) 306 34 = true := angBlock_to_block 81 a81 b81 306 34 (by decide +kernel)
theorem yr81_10 : block (angChecks 81 a81 b81) 340 34 = true := angBlock_to_block 81 a81 b81 340 34 (by decide +kernel)
theorem yr81_11 : block (angChecks 81 a81 b81) 374 34 = true := angBlock_to_block 81 a81 b81 374 34 (by decide +kernel)
theorem yr81_12 : block (angChecks 81 a81 b81) 408 34 = true := angBlock_to_block 81 a81 b81 408 34 (by decide +kernel)
theorem yr81_13 : block (angChecks 81 a81 b81) 442 34 = true := angBlock_to_block 81 a81 b81 442 34 (by decide +kernel)
theorem yr81_14 : block (angChecks 81 a81 b81) 476 34 = true := angBlock_to_block 81 a81 b81 476 34 (by decide +kernel)
theorem yr81_15 : block (angChecks 81 a81 b81) 510 34 = true := angBlock_to_block 81 a81 b81 510 34 (by decide +kernel)
theorem yr81_16 : block (angChecks 81 a81 b81) 544 34 = true := angBlock_to_block 81 a81 b81 544 34 (by decide +kernel)
theorem yr81_17 : block (angChecks 81 a81 b81) 578 34 = true := angBlock_to_block 81 a81 b81 578 34 (by decide +kernel)
theorem yr81_18 : block (angChecks 81 a81 b81) 612 34 = true := angBlock_to_block 81 a81 b81 612 34 (by decide +kernel)
theorem yr81_19 : block (angChecks 81 a81 b81) 646 34 = true := angBlock_to_block 81 a81 b81 646 34 (by decide +kernel)
theorem yr81_20 : block (angChecks 81 a81 b81) 680 34 = true := angBlock_to_block 81 a81 b81 680 34 (by decide +kernel)
theorem yr81_21 : block (angChecks 81 a81 b81) 714 34 = true := angBlock_to_block 81 a81 b81 714 34 (by decide +kernel)
theorem yr81_22 : block (angChecks 81 a81 b81) 748 34 = true := angBlock_to_block 81 a81 b81 748 34 (by decide +kernel)
theorem yr81_23 : block (angChecks 81 a81 b81) 782 34 = true := angBlock_to_block 81 a81 b81 782 34 (by decide +kernel)
theorem yr81_24 : block (angChecks 81 a81 b81) 816 34 = true := angBlock_to_block 81 a81 b81 816 34 (by decide +kernel)
theorem yr81_25 : block (angChecks 81 a81 b81) 850 34 = true := angBlock_to_block 81 a81 b81 850 34 (by decide +kernel)
theorem yr81_26 : block (angChecks 81 a81 b81) 884 34 = true := angBlock_to_block 81 a81 b81 884 34 (by decide +kernel)
theorem yr81_27 : block (angChecks 81 a81 b81) 918 34 = true := angBlock_to_block 81 a81 b81 918 34 (by decide +kernel)
theorem yr81_28 : block (angChecks 81 a81 b81) 952 34 = true := angBlock_to_block 81 a81 b81 952 34 (by decide +kernel)
theorem yr81_29 : block (angChecks 81 a81 b81) 986 34 = true := angBlock_to_block 81 a81 b81 986 34 (by decide +kernel)
theorem yr81_30 : block (angChecks 81 a81 b81) 1020 6 = true := angBlock_to_block 81 a81 b81 1020 6 (by decide +kernel)
theorem yr81 : angularOK (ycell 81) (read a81) (read b81) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr81_0 yr81_1 rfl rfl) yr81_2 rfl rfl) yr81_3 rfl rfl) yr81_4 rfl rfl) yr81_5 rfl rfl) yr81_6 rfl rfl) yr81_7 rfl rfl) yr81_8 rfl rfl) yr81_9 rfl rfl) yr81_10 rfl rfl) yr81_11 rfl rfl) yr81_12 rfl rfl) yr81_13 rfl rfl) yr81_14 rfl rfl) yr81_15 rfl rfl) yr81_16 rfl rfl) yr81_17 rfl rfl) yr81_18 rfl rfl) yr81_19 rfl rfl) yr81_20 rfl rfl) yr81_21 rfl rfl) yr81_22 rfl rfl) yr81_23 rfl rfl) yr81_24 rfl rfl) yr81_25 rfl rfl) yr81_26 rfl rfl) yr81_27 rfl rfl) yr81_28 rfl rfl) yr81_29 rfl rfl) yr81_30 rfl rfl) (by decide +kernel)

def yv81 : PackedRows := yPacked 81
theorem yt81_0 : block (taylorOK (read b81) yv81) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 0 65 (by decide +kernel)
theorem yt81_1 : block (taylorOK (read b81) yv81) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 65 65 (by decide +kernel)
theorem yt81_2 : block (taylorOK (read b81) yv81) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 130 65 (by decide +kernel)
theorem yt81_3 : block (taylorOK (read b81) yv81) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 195 65 (by decide +kernel)
theorem yt81_4 : block (taylorOK (read b81) yv81) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 260 65 (by decide +kernel)
theorem yt81_5 : block (taylorOK (read b81) yv81) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 325 65 (by decide +kernel)
theorem yt81_6 : block (taylorOK (read b81) yv81) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 390 65 (by decide +kernel)
theorem yt81_7 : block (taylorOK (read b81) yv81) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 455 65 (by decide +kernel)
theorem yt81_8 : block (taylorOK (read b81) yv81) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 520 65 (by decide +kernel)
theorem yt81_9 : block (taylorOK (read b81) yv81) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 585 65 (by decide +kernel)
theorem yt81_10 : block (taylorOK (read b81) yv81) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 650 65 (by decide +kernel)
theorem yt81_11 : block (taylorOK (read b81) yv81) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 715 65 (by decide +kernel)
theorem yt81_12 : block (taylorOK (read b81) yv81) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 780 65 (by decide +kernel)
theorem yt81_13 : block (taylorOK (read b81) yv81) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 845 65 (by decide +kernel)
theorem yt81_14 : block (taylorOK (read b81) yv81) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 910 65 (by decide +kernel)
theorem yt81_15 : block (taylorOK (read b81) yv81) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b81 yv81 975 51 (by decide +kernel)
theorem yt81 : every (taylorOK (read b81) yv81) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt81_0 yt81_1 rfl rfl) yt81_2 rfl rfl) yt81_3 rfl rfl) yt81_4 rfl rfl) yt81_5 rfl rfl) yt81_6 rfl rfl) yt81_7 rfl rfl) yt81_8 rfl rfl) yt81_9 rfl rfl) yt81_10 rfl rfl) yt81_11 rfl rfl) yt81_12 rfl rfl) yt81_13 rfl rfl) yt81_14 rfl rfl) yt81_15 rfl rfl)
theorem yc81_0 : block (columnOK true (flip 81) yv81 ws angular81) 0 1 = true := by decide +kernel
theorem yc81_1 : block (columnOK true (flip 81) yv81 ws angular81) 1 1 = true := by decide +kernel
theorem yc81_2 : block (columnOK true (flip 81) yv81 ws angular81) 2 1 = true := by decide +kernel
theorem yc81_3 : block (columnOK true (flip 81) yv81 ws angular81) 3 1 = true := by decide +kernel
theorem yc81_4 : block (columnOK true (flip 81) yv81 ws angular81) 4 1 = true := by decide +kernel
theorem yc81_5 : block (columnOK true (flip 81) yv81 ws angular81) 5 1 = true := by decide +kernel
theorem yc81_6 : block (columnOK true (flip 81) yv81 ws angular81) 6 1 = true := by decide +kernel
theorem yc81_7 : block (columnOK true (flip 81) yv81 ws angular81) 7 1 = true := by decide +kernel
theorem yc81_8 : block (columnOK true (flip 81) yv81 ws angular81) 8 1 = true := by decide +kernel
theorem yc81_9 : block (columnOK true (flip 81) yv81 ws angular81) 9 1 = true := by decide +kernel
theorem yc81_10 : block (columnOK true (flip 81) yv81 ws angular81) 10 1 = true := by decide +kernel
theorem yc81_11 : block (columnOK true (flip 81) yv81 ws angular81) 11 1 = true := by decide +kernel
theorem yc81_12 : block (columnOK true (flip 81) yv81 ws angular81) 12 1 = true := by decide +kernel
theorem yc81_13 : block (columnOK true (flip 81) yv81 ws angular81) 13 1 = true := by decide +kernel
theorem yc81_14 : block (columnOK true (flip 81) yv81 ws angular81) 14 1 = true := by decide +kernel
theorem yc81_15 : block (columnOK true (flip 81) yv81 ws angular81) 15 1 = true := by decide +kernel
theorem yc81_16 : block (columnOK true (flip 81) yv81 ws angular81) 16 1 = true := by decide +kernel
theorem yc81_17 : block (columnOK true (flip 81) yv81 ws angular81) 17 1 = true := by decide +kernel
theorem yc81_18 : block (columnOK true (flip 81) yv81 ws angular81) 18 1 = true := by decide +kernel
theorem yc81_19 : block (columnOK true (flip 81) yv81 ws angular81) 19 1 = true := by decide +kernel
theorem yc81_20 : block (columnOK true (flip 81) yv81 ws angular81) 20 1 = true := by decide +kernel
theorem yc81_21 : block (columnOK true (flip 81) yv81 ws angular81) 21 1 = true := by decide +kernel
theorem yc81_22 : block (columnOK true (flip 81) yv81 ws angular81) 22 1 = true := by decide +kernel
theorem yc81_23 : block (columnOK true (flip 81) yv81 ws angular81) 23 1 = true := by decide +kernel
theorem yc81_24 : block (columnOK true (flip 81) yv81 ws angular81) 24 1 = true := by decide +kernel
theorem yc81_25 : block (columnOK true (flip 81) yv81 ws angular81) 25 1 = true := by decide +kernel
theorem yc81_26 : block (columnOK true (flip 81) yv81 ws angular81) 26 1 = true := by decide +kernel
theorem yc81_27 : block (columnOK true (flip 81) yv81 ws angular81) 27 1 = true := by decide +kernel
theorem yc81_28 : block (columnOK true (flip 81) yv81 ws angular81) 28 1 = true := by decide +kernel
theorem yc81_29 : block (columnOK true (flip 81) yv81 ws angular81) 29 1 = true := by decide +kernel
theorem yc81_30 : block (columnOK true (flip 81) yv81 ws angular81) 30 1 = true := by decide +kernel
theorem yc81_31 : block (columnOK true (flip 81) yv81 ws angular81) 31 1 = true := by decide +kernel
theorem yc81_32 : block (columnOK true (flip 81) yv81 ws angular81) 32 1 = true := by decide +kernel
theorem yc81_33 : block (columnOK true (flip 81) yv81 ws angular81) 33 1 = true := by decide +kernel
theorem yc81_34 : block (columnOK true (flip 81) yv81 ws angular81) 34 1 = true := by decide +kernel
theorem yc81_35 : block (columnOK true (flip 81) yv81 ws angular81) 35 1 = true := by decide +kernel
theorem yc81_36 : block (columnOK true (flip 81) yv81 ws angular81) 36 1 = true := by decide +kernel
theorem yc81_37 : block (columnOK true (flip 81) yv81 ws angular81) 37 1 = true := by decide +kernel
theorem yc81_38 : block (columnOK true (flip 81) yv81 ws angular81) 38 1 = true := by decide +kernel
theorem yc81_39 : block (columnOK true (flip 81) yv81 ws angular81) 39 1 = true := by decide +kernel
theorem yc81_40 : block (columnOK true (flip 81) yv81 ws angular81) 40 1 = true := by decide +kernel
theorem yc81_41 : block (columnOK true (flip 81) yv81 ws angular81) 41 1 = true := by decide +kernel
theorem yc81_42 : block (columnOK true (flip 81) yv81 ws angular81) 42 1 = true := by decide +kernel
theorem yc81_43 : block (columnOK true (flip 81) yv81 ws angular81) 43 1 = true := by decide +kernel
theorem yc81_44 : block (columnOK true (flip 81) yv81 ws angular81) 44 1 = true := by decide +kernel
theorem yc81_45 : block (columnOK true (flip 81) yv81 ws angular81) 45 1 = true := by decide +kernel
theorem yc81_46 : block (columnOK true (flip 81) yv81 ws angular81) 46 1 = true := by decide +kernel
theorem yc81_47 : block (columnOK true (flip 81) yv81 ws angular81) 47 1 = true := by decide +kernel
theorem yc81_48 : block (columnOK true (flip 81) yv81 ws angular81) 48 1 = true := by decide +kernel
theorem yc81_49 : block (columnOK true (flip 81) yv81 ws angular81) 49 1 = true := by decide +kernel
theorem yc81_50 : block (columnOK true (flip 81) yv81 ws angular81) 50 1 = true := by decide +kernel
theorem yc81_51 : block (columnOK true (flip 81) yv81 ws angular81) 51 1 = true := by decide +kernel
theorem yc81_52 : block (columnOK true (flip 81) yv81 ws angular81) 52 1 = true := by decide +kernel
theorem yc81_53 : block (columnOK true (flip 81) yv81 ws angular81) 53 1 = true := by decide +kernel
theorem yc81_54 : block (columnOK true (flip 81) yv81 ws angular81) 54 1 = true := by decide +kernel
theorem yc81_55 : block (columnOK true (flip 81) yv81 ws angular81) 55 1 = true := by decide +kernel
theorem yc81_56 : block (columnOK true (flip 81) yv81 ws angular81) 56 1 = true := by decide +kernel
theorem yc81_57 : block (columnOK true (flip 81) yv81 ws angular81) 57 1 = true := by decide +kernel
theorem yc81_58 : block (columnOK true (flip 81) yv81 ws angular81) 58 1 = true := by decide +kernel
theorem yc81_59 : block (columnOK true (flip 81) yv81 ws angular81) 59 1 = true := by decide +kernel
theorem yc81_60 : block (columnOK true (flip 81) yv81 ws angular81) 60 1 = true := by decide +kernel
theorem yc81 : every (columnOK true (flip 81) yv81 ws angular81) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc81_0 yc81_1 rfl rfl) yc81_2 rfl rfl) yc81_3 rfl rfl) yc81_4 rfl rfl) yc81_5 rfl rfl) yc81_6 rfl rfl) yc81_7 rfl rfl) yc81_8 rfl rfl) yc81_9 rfl rfl) yc81_10 rfl rfl) yc81_11 rfl rfl) yc81_12 rfl rfl) yc81_13 rfl rfl) yc81_14 rfl rfl) yc81_15 rfl rfl) yc81_16 rfl rfl) yc81_17 rfl rfl) yc81_18 rfl rfl) yc81_19 rfl rfl) yc81_20 rfl rfl) yc81_21 rfl rfl) yc81_22 rfl rfl) yc81_23 rfl rfl) yc81_24 rfl rfl) yc81_25 rfl rfl) yc81_26 rfl rfl) yc81_27 rfl rfl) yc81_28 rfl rfl) yc81_29 rfl rfl) yc81_30 rfl rfl) yc81_31 rfl rfl) yc81_32 rfl rfl) yc81_33 rfl rfl) yc81_34 rfl rfl) yc81_35 rfl rfl) yc81_36 rfl rfl) yc81_37 rfl rfl) yc81_38 rfl rfl) yc81_39 rfl rfl) yc81_40 rfl rfl) yc81_41 rfl rfl) yc81_42 rfl rfl) yc81_43 rfl rfl) yc81_44 rfl rfl) yc81_45 rfl rfl) yc81_46 rfl rfl) yc81_47 rfl rfl) yc81_48 rfl rfl) yc81_49 rfl rfl) yc81_50 rfl rfl) yc81_51 rfl rfl) yc81_52 rfl rfl) yc81_53 rfl rfl) yc81_54 rfl rfl) yc81_55 rfl rfl) yc81_56 rfl rfl) yc81_57 rfl rfl) yc81_58 rfl rfl) yc81_59 rfl rfl) yc81_60 rfl rfl)
theorem yl81 : link 1026 true (flip 81) (read b81) yv81 ws angular81 = true :=
  linkFull yt81 yc81 (by decide +kernel)
theorem mid81 : intermediateOK angular81 = true := by decide +kernel
theorem yc178_0 : block (columnOK true (flip 178) yv81 ws angular178) 0 1 = true := by decide +kernel
theorem yc178_1 : block (columnOK true (flip 178) yv81 ws angular178) 1 1 = true := by decide +kernel
theorem yc178_2 : block (columnOK true (flip 178) yv81 ws angular178) 2 1 = true := by decide +kernel
theorem yc178_3 : block (columnOK true (flip 178) yv81 ws angular178) 3 1 = true := by decide +kernel
theorem yc178_4 : block (columnOK true (flip 178) yv81 ws angular178) 4 1 = true := by decide +kernel
theorem yc178_5 : block (columnOK true (flip 178) yv81 ws angular178) 5 1 = true := by decide +kernel
theorem yc178_6 : block (columnOK true (flip 178) yv81 ws angular178) 6 1 = true := by decide +kernel
theorem yc178_7 : block (columnOK true (flip 178) yv81 ws angular178) 7 1 = true := by decide +kernel
theorem yc178_8 : block (columnOK true (flip 178) yv81 ws angular178) 8 1 = true := by decide +kernel
theorem yc178_9 : block (columnOK true (flip 178) yv81 ws angular178) 9 1 = true := by decide +kernel
theorem yc178_10 : block (columnOK true (flip 178) yv81 ws angular178) 10 1 = true := by decide +kernel
theorem yc178_11 : block (columnOK true (flip 178) yv81 ws angular178) 11 1 = true := by decide +kernel
theorem yc178_12 : block (columnOK true (flip 178) yv81 ws angular178) 12 1 = true := by decide +kernel
theorem yc178_13 : block (columnOK true (flip 178) yv81 ws angular178) 13 1 = true := by decide +kernel
theorem yc178_14 : block (columnOK true (flip 178) yv81 ws angular178) 14 1 = true := by decide +kernel
theorem yc178_15 : block (columnOK true (flip 178) yv81 ws angular178) 15 1 = true := by decide +kernel
theorem yc178_16 : block (columnOK true (flip 178) yv81 ws angular178) 16 1 = true := by decide +kernel
theorem yc178_17 : block (columnOK true (flip 178) yv81 ws angular178) 17 1 = true := by decide +kernel
theorem yc178_18 : block (columnOK true (flip 178) yv81 ws angular178) 18 1 = true := by decide +kernel
theorem yc178_19 : block (columnOK true (flip 178) yv81 ws angular178) 19 1 = true := by decide +kernel
theorem yc178_20 : block (columnOK true (flip 178) yv81 ws angular178) 20 1 = true := by decide +kernel
theorem yc178_21 : block (columnOK true (flip 178) yv81 ws angular178) 21 1 = true := by decide +kernel
theorem yc178_22 : block (columnOK true (flip 178) yv81 ws angular178) 22 1 = true := by decide +kernel
theorem yc178_23 : block (columnOK true (flip 178) yv81 ws angular178) 23 1 = true := by decide +kernel
theorem yc178_24 : block (columnOK true (flip 178) yv81 ws angular178) 24 1 = true := by decide +kernel
theorem yc178_25 : block (columnOK true (flip 178) yv81 ws angular178) 25 1 = true := by decide +kernel
theorem yc178_26 : block (columnOK true (flip 178) yv81 ws angular178) 26 1 = true := by decide +kernel
theorem yc178_27 : block (columnOK true (flip 178) yv81 ws angular178) 27 1 = true := by decide +kernel
theorem yc178_28 : block (columnOK true (flip 178) yv81 ws angular178) 28 1 = true := by decide +kernel
theorem yc178_29 : block (columnOK true (flip 178) yv81 ws angular178) 29 1 = true := by decide +kernel
theorem yc178_30 : block (columnOK true (flip 178) yv81 ws angular178) 30 1 = true := by decide +kernel
theorem yc178_31 : block (columnOK true (flip 178) yv81 ws angular178) 31 1 = true := by decide +kernel
theorem yc178_32 : block (columnOK true (flip 178) yv81 ws angular178) 32 1 = true := by decide +kernel
theorem yc178_33 : block (columnOK true (flip 178) yv81 ws angular178) 33 1 = true := by decide +kernel
theorem yc178_34 : block (columnOK true (flip 178) yv81 ws angular178) 34 1 = true := by decide +kernel
theorem yc178_35 : block (columnOK true (flip 178) yv81 ws angular178) 35 1 = true := by decide +kernel
theorem yc178_36 : block (columnOK true (flip 178) yv81 ws angular178) 36 1 = true := by decide +kernel
theorem yc178_37 : block (columnOK true (flip 178) yv81 ws angular178) 37 1 = true := by decide +kernel
theorem yc178_38 : block (columnOK true (flip 178) yv81 ws angular178) 38 1 = true := by decide +kernel
theorem yc178_39 : block (columnOK true (flip 178) yv81 ws angular178) 39 1 = true := by decide +kernel
theorem yc178_40 : block (columnOK true (flip 178) yv81 ws angular178) 40 1 = true := by decide +kernel
theorem yc178_41 : block (columnOK true (flip 178) yv81 ws angular178) 41 1 = true := by decide +kernel
theorem yc178_42 : block (columnOK true (flip 178) yv81 ws angular178) 42 1 = true := by decide +kernel
theorem yc178_43 : block (columnOK true (flip 178) yv81 ws angular178) 43 1 = true := by decide +kernel
theorem yc178_44 : block (columnOK true (flip 178) yv81 ws angular178) 44 1 = true := by decide +kernel
theorem yc178_45 : block (columnOK true (flip 178) yv81 ws angular178) 45 1 = true := by decide +kernel
theorem yc178_46 : block (columnOK true (flip 178) yv81 ws angular178) 46 1 = true := by decide +kernel
theorem yc178_47 : block (columnOK true (flip 178) yv81 ws angular178) 47 1 = true := by decide +kernel
theorem yc178_48 : block (columnOK true (flip 178) yv81 ws angular178) 48 1 = true := by decide +kernel
theorem yc178_49 : block (columnOK true (flip 178) yv81 ws angular178) 49 1 = true := by decide +kernel
theorem yc178_50 : block (columnOK true (flip 178) yv81 ws angular178) 50 1 = true := by decide +kernel
theorem yc178_51 : block (columnOK true (flip 178) yv81 ws angular178) 51 1 = true := by decide +kernel
theorem yc178_52 : block (columnOK true (flip 178) yv81 ws angular178) 52 1 = true := by decide +kernel
theorem yc178_53 : block (columnOK true (flip 178) yv81 ws angular178) 53 1 = true := by decide +kernel
theorem yc178_54 : block (columnOK true (flip 178) yv81 ws angular178) 54 1 = true := by decide +kernel
theorem yc178_55 : block (columnOK true (flip 178) yv81 ws angular178) 55 1 = true := by decide +kernel
theorem yc178_56 : block (columnOK true (flip 178) yv81 ws angular178) 56 1 = true := by decide +kernel
theorem yc178_57 : block (columnOK true (flip 178) yv81 ws angular178) 57 1 = true := by decide +kernel
theorem yc178_58 : block (columnOK true (flip 178) yv81 ws angular178) 58 1 = true := by decide +kernel
theorem yc178_59 : block (columnOK true (flip 178) yv81 ws angular178) 59 1 = true := by decide +kernel
theorem yc178_60 : block (columnOK true (flip 178) yv81 ws angular178) 60 1 = true := by decide +kernel
theorem yc178 : every (columnOK true (flip 178) yv81 ws angular178) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc178_0 yc178_1 rfl rfl) yc178_2 rfl rfl) yc178_3 rfl rfl) yc178_4 rfl rfl) yc178_5 rfl rfl) yc178_6 rfl rfl) yc178_7 rfl rfl) yc178_8 rfl rfl) yc178_9 rfl rfl) yc178_10 rfl rfl) yc178_11 rfl rfl) yc178_12 rfl rfl) yc178_13 rfl rfl) yc178_14 rfl rfl) yc178_15 rfl rfl) yc178_16 rfl rfl) yc178_17 rfl rfl) yc178_18 rfl rfl) yc178_19 rfl rfl) yc178_20 rfl rfl) yc178_21 rfl rfl) yc178_22 rfl rfl) yc178_23 rfl rfl) yc178_24 rfl rfl) yc178_25 rfl rfl) yc178_26 rfl rfl) yc178_27 rfl rfl) yc178_28 rfl rfl) yc178_29 rfl rfl) yc178_30 rfl rfl) yc178_31 rfl rfl) yc178_32 rfl rfl) yc178_33 rfl rfl) yc178_34 rfl rfl) yc178_35 rfl rfl) yc178_36 rfl rfl) yc178_37 rfl rfl) yc178_38 rfl rfl) yc178_39 rfl rfl) yc178_40 rfl rfl) yc178_41 rfl rfl) yc178_42 rfl rfl) yc178_43 rfl rfl) yc178_44 rfl rfl) yc178_45 rfl rfl) yc178_46 rfl rfl) yc178_47 rfl rfl) yc178_48 rfl rfl) yc178_49 rfl rfl) yc178_50 rfl rfl) yc178_51 rfl rfl) yc178_52 rfl rfl) yc178_53 rfl rfl) yc178_54 rfl rfl) yc178_55 rfl rfl) yc178_56 rfl rfl) yc178_57 rfl rfl) yc178_58 rfl rfl) yc178_59 rfl rfl) yc178_60 rfl rfl)
theorem yl178 : link 1026 true (flip 178) (read b81) yv81 ws angular178 = true :=
  linkFull yt81 yc178 (by decide +kernel)
theorem mid178 : intermediateOK angular178 = true := by decide +kernel
