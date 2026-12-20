import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a51 : Data := yReal 51
def b51 : Data := yImag 51
theorem yr51_0 : block (angChecks 51 a51 b51) 0 34 = true := angBlock_to_block 51 a51 b51 0 34 (by decide +kernel)
theorem yr51_1 : block (angChecks 51 a51 b51) 34 34 = true := angBlock_to_block 51 a51 b51 34 34 (by decide +kernel)
theorem yr51_2 : block (angChecks 51 a51 b51) 68 34 = true := angBlock_to_block 51 a51 b51 68 34 (by decide +kernel)
theorem yr51_3 : block (angChecks 51 a51 b51) 102 34 = true := angBlock_to_block 51 a51 b51 102 34 (by decide +kernel)
theorem yr51_4 : block (angChecks 51 a51 b51) 136 34 = true := angBlock_to_block 51 a51 b51 136 34 (by decide +kernel)
theorem yr51_5 : block (angChecks 51 a51 b51) 170 34 = true := angBlock_to_block 51 a51 b51 170 34 (by decide +kernel)
theorem yr51_6 : block (angChecks 51 a51 b51) 204 34 = true := angBlock_to_block 51 a51 b51 204 34 (by decide +kernel)
theorem yr51_7 : block (angChecks 51 a51 b51) 238 34 = true := angBlock_to_block 51 a51 b51 238 34 (by decide +kernel)
theorem yr51_8 : block (angChecks 51 a51 b51) 272 34 = true := angBlock_to_block 51 a51 b51 272 34 (by decide +kernel)
theorem yr51_9 : block (angChecks 51 a51 b51) 306 34 = true := angBlock_to_block 51 a51 b51 306 34 (by decide +kernel)
theorem yr51_10 : block (angChecks 51 a51 b51) 340 34 = true := angBlock_to_block 51 a51 b51 340 34 (by decide +kernel)
theorem yr51_11 : block (angChecks 51 a51 b51) 374 34 = true := angBlock_to_block 51 a51 b51 374 34 (by decide +kernel)
theorem yr51_12 : block (angChecks 51 a51 b51) 408 34 = true := angBlock_to_block 51 a51 b51 408 34 (by decide +kernel)
theorem yr51_13 : block (angChecks 51 a51 b51) 442 34 = true := angBlock_to_block 51 a51 b51 442 34 (by decide +kernel)
theorem yr51_14 : block (angChecks 51 a51 b51) 476 34 = true := angBlock_to_block 51 a51 b51 476 34 (by decide +kernel)
theorem yr51_15 : block (angChecks 51 a51 b51) 510 34 = true := angBlock_to_block 51 a51 b51 510 34 (by decide +kernel)
theorem yr51_16 : block (angChecks 51 a51 b51) 544 34 = true := angBlock_to_block 51 a51 b51 544 34 (by decide +kernel)
theorem yr51_17 : block (angChecks 51 a51 b51) 578 34 = true := angBlock_to_block 51 a51 b51 578 34 (by decide +kernel)
theorem yr51_18 : block (angChecks 51 a51 b51) 612 34 = true := angBlock_to_block 51 a51 b51 612 34 (by decide +kernel)
theorem yr51_19 : block (angChecks 51 a51 b51) 646 34 = true := angBlock_to_block 51 a51 b51 646 34 (by decide +kernel)
theorem yr51_20 : block (angChecks 51 a51 b51) 680 34 = true := angBlock_to_block 51 a51 b51 680 34 (by decide +kernel)
theorem yr51_21 : block (angChecks 51 a51 b51) 714 34 = true := angBlock_to_block 51 a51 b51 714 34 (by decide +kernel)
theorem yr51_22 : block (angChecks 51 a51 b51) 748 34 = true := angBlock_to_block 51 a51 b51 748 34 (by decide +kernel)
theorem yr51_23 : block (angChecks 51 a51 b51) 782 34 = true := angBlock_to_block 51 a51 b51 782 34 (by decide +kernel)
theorem yr51_24 : block (angChecks 51 a51 b51) 816 34 = true := angBlock_to_block 51 a51 b51 816 34 (by decide +kernel)
theorem yr51_25 : block (angChecks 51 a51 b51) 850 34 = true := angBlock_to_block 51 a51 b51 850 34 (by decide +kernel)
theorem yr51_26 : block (angChecks 51 a51 b51) 884 34 = true := angBlock_to_block 51 a51 b51 884 34 (by decide +kernel)
theorem yr51_27 : block (angChecks 51 a51 b51) 918 34 = true := angBlock_to_block 51 a51 b51 918 34 (by decide +kernel)
theorem yr51_28 : block (angChecks 51 a51 b51) 952 34 = true := angBlock_to_block 51 a51 b51 952 34 (by decide +kernel)
theorem yr51_29 : block (angChecks 51 a51 b51) 986 34 = true := angBlock_to_block 51 a51 b51 986 34 (by decide +kernel)
theorem yr51_30 : block (angChecks 51 a51 b51) 1020 6 = true := angBlock_to_block 51 a51 b51 1020 6 (by decide +kernel)
theorem yr51 : angularOK (ycell 51) (read a51) (read b51) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr51_0 yr51_1 rfl rfl) yr51_2 rfl rfl) yr51_3 rfl rfl) yr51_4 rfl rfl) yr51_5 rfl rfl) yr51_6 rfl rfl) yr51_7 rfl rfl) yr51_8 rfl rfl) yr51_9 rfl rfl) yr51_10 rfl rfl) yr51_11 rfl rfl) yr51_12 rfl rfl) yr51_13 rfl rfl) yr51_14 rfl rfl) yr51_15 rfl rfl) yr51_16 rfl rfl) yr51_17 rfl rfl) yr51_18 rfl rfl) yr51_19 rfl rfl) yr51_20 rfl rfl) yr51_21 rfl rfl) yr51_22 rfl rfl) yr51_23 rfl rfl) yr51_24 rfl rfl) yr51_25 rfl rfl) yr51_26 rfl rfl) yr51_27 rfl rfl) yr51_28 rfl rfl) yr51_29 rfl rfl) yr51_30 rfl rfl) (by decide +kernel)

def yv51 : PackedRows := yPacked 51
theorem yt51_0 : block (taylorOK (read b51) yv51) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 0 65 (by decide +kernel)
theorem yt51_1 : block (taylorOK (read b51) yv51) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 65 65 (by decide +kernel)
theorem yt51_2 : block (taylorOK (read b51) yv51) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 130 65 (by decide +kernel)
theorem yt51_3 : block (taylorOK (read b51) yv51) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 195 65 (by decide +kernel)
theorem yt51_4 : block (taylorOK (read b51) yv51) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 260 65 (by decide +kernel)
theorem yt51_5 : block (taylorOK (read b51) yv51) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 325 65 (by decide +kernel)
theorem yt51_6 : block (taylorOK (read b51) yv51) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 390 65 (by decide +kernel)
theorem yt51_7 : block (taylorOK (read b51) yv51) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 455 65 (by decide +kernel)
theorem yt51_8 : block (taylorOK (read b51) yv51) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 520 65 (by decide +kernel)
theorem yt51_9 : block (taylorOK (read b51) yv51) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 585 65 (by decide +kernel)
theorem yt51_10 : block (taylorOK (read b51) yv51) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 650 65 (by decide +kernel)
theorem yt51_11 : block (taylorOK (read b51) yv51) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 715 65 (by decide +kernel)
theorem yt51_12 : block (taylorOK (read b51) yv51) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 780 65 (by decide +kernel)
theorem yt51_13 : block (taylorOK (read b51) yv51) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 845 65 (by decide +kernel)
theorem yt51_14 : block (taylorOK (read b51) yv51) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 910 65 (by decide +kernel)
theorem yt51_15 : block (taylorOK (read b51) yv51) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b51 yv51 975 51 (by decide +kernel)
theorem yt51 : every (taylorOK (read b51) yv51) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt51_0 yt51_1 rfl rfl) yt51_2 rfl rfl) yt51_3 rfl rfl) yt51_4 rfl rfl) yt51_5 rfl rfl) yt51_6 rfl rfl) yt51_7 rfl rfl) yt51_8 rfl rfl) yt51_9 rfl rfl) yt51_10 rfl rfl) yt51_11 rfl rfl) yt51_12 rfl rfl) yt51_13 rfl rfl) yt51_14 rfl rfl) yt51_15 rfl rfl)
theorem yc51_0 : block (columnOK true (flip 51) yv51 ws angular51) 0 1 = true := by decide +kernel
theorem yc51_1 : block (columnOK true (flip 51) yv51 ws angular51) 1 1 = true := by decide +kernel
theorem yc51_2 : block (columnOK true (flip 51) yv51 ws angular51) 2 1 = true := by decide +kernel
theorem yc51_3 : block (columnOK true (flip 51) yv51 ws angular51) 3 1 = true := by decide +kernel
theorem yc51_4 : block (columnOK true (flip 51) yv51 ws angular51) 4 1 = true := by decide +kernel
theorem yc51_5 : block (columnOK true (flip 51) yv51 ws angular51) 5 1 = true := by decide +kernel
theorem yc51_6 : block (columnOK true (flip 51) yv51 ws angular51) 6 1 = true := by decide +kernel
theorem yc51_7 : block (columnOK true (flip 51) yv51 ws angular51) 7 1 = true := by decide +kernel
theorem yc51_8 : block (columnOK true (flip 51) yv51 ws angular51) 8 1 = true := by decide +kernel
theorem yc51_9 : block (columnOK true (flip 51) yv51 ws angular51) 9 1 = true := by decide +kernel
theorem yc51_10 : block (columnOK true (flip 51) yv51 ws angular51) 10 1 = true := by decide +kernel
theorem yc51_11 : block (columnOK true (flip 51) yv51 ws angular51) 11 1 = true := by decide +kernel
theorem yc51_12 : block (columnOK true (flip 51) yv51 ws angular51) 12 1 = true := by decide +kernel
theorem yc51_13 : block (columnOK true (flip 51) yv51 ws angular51) 13 1 = true := by decide +kernel
theorem yc51_14 : block (columnOK true (flip 51) yv51 ws angular51) 14 1 = true := by decide +kernel
theorem yc51_15 : block (columnOK true (flip 51) yv51 ws angular51) 15 1 = true := by decide +kernel
theorem yc51_16 : block (columnOK true (flip 51) yv51 ws angular51) 16 1 = true := by decide +kernel
theorem yc51_17 : block (columnOK true (flip 51) yv51 ws angular51) 17 1 = true := by decide +kernel
theorem yc51_18 : block (columnOK true (flip 51) yv51 ws angular51) 18 1 = true := by decide +kernel
theorem yc51_19 : block (columnOK true (flip 51) yv51 ws angular51) 19 1 = true := by decide +kernel
theorem yc51_20 : block (columnOK true (flip 51) yv51 ws angular51) 20 1 = true := by decide +kernel
theorem yc51_21 : block (columnOK true (flip 51) yv51 ws angular51) 21 1 = true := by decide +kernel
theorem yc51_22 : block (columnOK true (flip 51) yv51 ws angular51) 22 1 = true := by decide +kernel
theorem yc51_23 : block (columnOK true (flip 51) yv51 ws angular51) 23 1 = true := by decide +kernel
theorem yc51_24 : block (columnOK true (flip 51) yv51 ws angular51) 24 1 = true := by decide +kernel
theorem yc51_25 : block (columnOK true (flip 51) yv51 ws angular51) 25 1 = true := by decide +kernel
theorem yc51_26 : block (columnOK true (flip 51) yv51 ws angular51) 26 1 = true := by decide +kernel
theorem yc51_27 : block (columnOK true (flip 51) yv51 ws angular51) 27 1 = true := by decide +kernel
theorem yc51_28 : block (columnOK true (flip 51) yv51 ws angular51) 28 1 = true := by decide +kernel
theorem yc51_29 : block (columnOK true (flip 51) yv51 ws angular51) 29 1 = true := by decide +kernel
theorem yc51_30 : block (columnOK true (flip 51) yv51 ws angular51) 30 1 = true := by decide +kernel
theorem yc51_31 : block (columnOK true (flip 51) yv51 ws angular51) 31 1 = true := by decide +kernel
theorem yc51_32 : block (columnOK true (flip 51) yv51 ws angular51) 32 1 = true := by decide +kernel
theorem yc51_33 : block (columnOK true (flip 51) yv51 ws angular51) 33 1 = true := by decide +kernel
theorem yc51_34 : block (columnOK true (flip 51) yv51 ws angular51) 34 1 = true := by decide +kernel
theorem yc51_35 : block (columnOK true (flip 51) yv51 ws angular51) 35 1 = true := by decide +kernel
theorem yc51_36 : block (columnOK true (flip 51) yv51 ws angular51) 36 1 = true := by decide +kernel
theorem yc51_37 : block (columnOK true (flip 51) yv51 ws angular51) 37 1 = true := by decide +kernel
theorem yc51_38 : block (columnOK true (flip 51) yv51 ws angular51) 38 1 = true := by decide +kernel
theorem yc51_39 : block (columnOK true (flip 51) yv51 ws angular51) 39 1 = true := by decide +kernel
theorem yc51_40 : block (columnOK true (flip 51) yv51 ws angular51) 40 1 = true := by decide +kernel
theorem yc51_41 : block (columnOK true (flip 51) yv51 ws angular51) 41 1 = true := by decide +kernel
theorem yc51_42 : block (columnOK true (flip 51) yv51 ws angular51) 42 1 = true := by decide +kernel
theorem yc51_43 : block (columnOK true (flip 51) yv51 ws angular51) 43 1 = true := by decide +kernel
theorem yc51_44 : block (columnOK true (flip 51) yv51 ws angular51) 44 1 = true := by decide +kernel
theorem yc51_45 : block (columnOK true (flip 51) yv51 ws angular51) 45 1 = true := by decide +kernel
theorem yc51_46 : block (columnOK true (flip 51) yv51 ws angular51) 46 1 = true := by decide +kernel
theorem yc51_47 : block (columnOK true (flip 51) yv51 ws angular51) 47 1 = true := by decide +kernel
theorem yc51_48 : block (columnOK true (flip 51) yv51 ws angular51) 48 1 = true := by decide +kernel
theorem yc51_49 : block (columnOK true (flip 51) yv51 ws angular51) 49 1 = true := by decide +kernel
theorem yc51_50 : block (columnOK true (flip 51) yv51 ws angular51) 50 1 = true := by decide +kernel
theorem yc51_51 : block (columnOK true (flip 51) yv51 ws angular51) 51 1 = true := by decide +kernel
theorem yc51_52 : block (columnOK true (flip 51) yv51 ws angular51) 52 1 = true := by decide +kernel
theorem yc51_53 : block (columnOK true (flip 51) yv51 ws angular51) 53 1 = true := by decide +kernel
theorem yc51_54 : block (columnOK true (flip 51) yv51 ws angular51) 54 1 = true := by decide +kernel
theorem yc51_55 : block (columnOK true (flip 51) yv51 ws angular51) 55 1 = true := by decide +kernel
theorem yc51_56 : block (columnOK true (flip 51) yv51 ws angular51) 56 1 = true := by decide +kernel
theorem yc51_57 : block (columnOK true (flip 51) yv51 ws angular51) 57 1 = true := by decide +kernel
theorem yc51_58 : block (columnOK true (flip 51) yv51 ws angular51) 58 1 = true := by decide +kernel
theorem yc51_59 : block (columnOK true (flip 51) yv51 ws angular51) 59 1 = true := by decide +kernel
theorem yc51_60 : block (columnOK true (flip 51) yv51 ws angular51) 60 1 = true := by decide +kernel
theorem yc51 : every (columnOK true (flip 51) yv51 ws angular51) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc51_0 yc51_1 rfl rfl) yc51_2 rfl rfl) yc51_3 rfl rfl) yc51_4 rfl rfl) yc51_5 rfl rfl) yc51_6 rfl rfl) yc51_7 rfl rfl) yc51_8 rfl rfl) yc51_9 rfl rfl) yc51_10 rfl rfl) yc51_11 rfl rfl) yc51_12 rfl rfl) yc51_13 rfl rfl) yc51_14 rfl rfl) yc51_15 rfl rfl) yc51_16 rfl rfl) yc51_17 rfl rfl) yc51_18 rfl rfl) yc51_19 rfl rfl) yc51_20 rfl rfl) yc51_21 rfl rfl) yc51_22 rfl rfl) yc51_23 rfl rfl) yc51_24 rfl rfl) yc51_25 rfl rfl) yc51_26 rfl rfl) yc51_27 rfl rfl) yc51_28 rfl rfl) yc51_29 rfl rfl) yc51_30 rfl rfl) yc51_31 rfl rfl) yc51_32 rfl rfl) yc51_33 rfl rfl) yc51_34 rfl rfl) yc51_35 rfl rfl) yc51_36 rfl rfl) yc51_37 rfl rfl) yc51_38 rfl rfl) yc51_39 rfl rfl) yc51_40 rfl rfl) yc51_41 rfl rfl) yc51_42 rfl rfl) yc51_43 rfl rfl) yc51_44 rfl rfl) yc51_45 rfl rfl) yc51_46 rfl rfl) yc51_47 rfl rfl) yc51_48 rfl rfl) yc51_49 rfl rfl) yc51_50 rfl rfl) yc51_51 rfl rfl) yc51_52 rfl rfl) yc51_53 rfl rfl) yc51_54 rfl rfl) yc51_55 rfl rfl) yc51_56 rfl rfl) yc51_57 rfl rfl) yc51_58 rfl rfl) yc51_59 rfl rfl) yc51_60 rfl rfl)
theorem yl51 : link 1026 true (flip 51) (read b51) yv51 ws angular51 = true :=
  linkFull yt51 yc51 (by decide +kernel)
theorem mid51 : intermediateOK angular51 = true := by decide +kernel
theorem yc148_0 : block (columnOK true (flip 148) yv51 ws angular148) 0 1 = true := by decide +kernel
theorem yc148_1 : block (columnOK true (flip 148) yv51 ws angular148) 1 1 = true := by decide +kernel
theorem yc148_2 : block (columnOK true (flip 148) yv51 ws angular148) 2 1 = true := by decide +kernel
theorem yc148_3 : block (columnOK true (flip 148) yv51 ws angular148) 3 1 = true := by decide +kernel
theorem yc148_4 : block (columnOK true (flip 148) yv51 ws angular148) 4 1 = true := by decide +kernel
theorem yc148_5 : block (columnOK true (flip 148) yv51 ws angular148) 5 1 = true := by decide +kernel
theorem yc148_6 : block (columnOK true (flip 148) yv51 ws angular148) 6 1 = true := by decide +kernel
theorem yc148_7 : block (columnOK true (flip 148) yv51 ws angular148) 7 1 = true := by decide +kernel
theorem yc148_8 : block (columnOK true (flip 148) yv51 ws angular148) 8 1 = true := by decide +kernel
theorem yc148_9 : block (columnOK true (flip 148) yv51 ws angular148) 9 1 = true := by decide +kernel
theorem yc148_10 : block (columnOK true (flip 148) yv51 ws angular148) 10 1 = true := by decide +kernel
theorem yc148_11 : block (columnOK true (flip 148) yv51 ws angular148) 11 1 = true := by decide +kernel
theorem yc148_12 : block (columnOK true (flip 148) yv51 ws angular148) 12 1 = true := by decide +kernel
theorem yc148_13 : block (columnOK true (flip 148) yv51 ws angular148) 13 1 = true := by decide +kernel
theorem yc148_14 : block (columnOK true (flip 148) yv51 ws angular148) 14 1 = true := by decide +kernel
theorem yc148_15 : block (columnOK true (flip 148) yv51 ws angular148) 15 1 = true := by decide +kernel
theorem yc148_16 : block (columnOK true (flip 148) yv51 ws angular148) 16 1 = true := by decide +kernel
theorem yc148_17 : block (columnOK true (flip 148) yv51 ws angular148) 17 1 = true := by decide +kernel
theorem yc148_18 : block (columnOK true (flip 148) yv51 ws angular148) 18 1 = true := by decide +kernel
theorem yc148_19 : block (columnOK true (flip 148) yv51 ws angular148) 19 1 = true := by decide +kernel
theorem yc148_20 : block (columnOK true (flip 148) yv51 ws angular148) 20 1 = true := by decide +kernel
theorem yc148_21 : block (columnOK true (flip 148) yv51 ws angular148) 21 1 = true := by decide +kernel
theorem yc148_22 : block (columnOK true (flip 148) yv51 ws angular148) 22 1 = true := by decide +kernel
theorem yc148_23 : block (columnOK true (flip 148) yv51 ws angular148) 23 1 = true := by decide +kernel
theorem yc148_24 : block (columnOK true (flip 148) yv51 ws angular148) 24 1 = true := by decide +kernel
theorem yc148_25 : block (columnOK true (flip 148) yv51 ws angular148) 25 1 = true := by decide +kernel
theorem yc148_26 : block (columnOK true (flip 148) yv51 ws angular148) 26 1 = true := by decide +kernel
theorem yc148_27 : block (columnOK true (flip 148) yv51 ws angular148) 27 1 = true := by decide +kernel
theorem yc148_28 : block (columnOK true (flip 148) yv51 ws angular148) 28 1 = true := by decide +kernel
theorem yc148_29 : block (columnOK true (flip 148) yv51 ws angular148) 29 1 = true := by decide +kernel
theorem yc148_30 : block (columnOK true (flip 148) yv51 ws angular148) 30 1 = true := by decide +kernel
theorem yc148_31 : block (columnOK true (flip 148) yv51 ws angular148) 31 1 = true := by decide +kernel
theorem yc148_32 : block (columnOK true (flip 148) yv51 ws angular148) 32 1 = true := by decide +kernel
theorem yc148_33 : block (columnOK true (flip 148) yv51 ws angular148) 33 1 = true := by decide +kernel
theorem yc148_34 : block (columnOK true (flip 148) yv51 ws angular148) 34 1 = true := by decide +kernel
theorem yc148_35 : block (columnOK true (flip 148) yv51 ws angular148) 35 1 = true := by decide +kernel
theorem yc148_36 : block (columnOK true (flip 148) yv51 ws angular148) 36 1 = true := by decide +kernel
theorem yc148_37 : block (columnOK true (flip 148) yv51 ws angular148) 37 1 = true := by decide +kernel
theorem yc148_38 : block (columnOK true (flip 148) yv51 ws angular148) 38 1 = true := by decide +kernel
theorem yc148_39 : block (columnOK true (flip 148) yv51 ws angular148) 39 1 = true := by decide +kernel
theorem yc148_40 : block (columnOK true (flip 148) yv51 ws angular148) 40 1 = true := by decide +kernel
theorem yc148_41 : block (columnOK true (flip 148) yv51 ws angular148) 41 1 = true := by decide +kernel
theorem yc148_42 : block (columnOK true (flip 148) yv51 ws angular148) 42 1 = true := by decide +kernel
theorem yc148_43 : block (columnOK true (flip 148) yv51 ws angular148) 43 1 = true := by decide +kernel
theorem yc148_44 : block (columnOK true (flip 148) yv51 ws angular148) 44 1 = true := by decide +kernel
theorem yc148_45 : block (columnOK true (flip 148) yv51 ws angular148) 45 1 = true := by decide +kernel
theorem yc148_46 : block (columnOK true (flip 148) yv51 ws angular148) 46 1 = true := by decide +kernel
theorem yc148_47 : block (columnOK true (flip 148) yv51 ws angular148) 47 1 = true := by decide +kernel
theorem yc148_48 : block (columnOK true (flip 148) yv51 ws angular148) 48 1 = true := by decide +kernel
theorem yc148_49 : block (columnOK true (flip 148) yv51 ws angular148) 49 1 = true := by decide +kernel
theorem yc148_50 : block (columnOK true (flip 148) yv51 ws angular148) 50 1 = true := by decide +kernel
theorem yc148_51 : block (columnOK true (flip 148) yv51 ws angular148) 51 1 = true := by decide +kernel
theorem yc148_52 : block (columnOK true (flip 148) yv51 ws angular148) 52 1 = true := by decide +kernel
theorem yc148_53 : block (columnOK true (flip 148) yv51 ws angular148) 53 1 = true := by decide +kernel
theorem yc148_54 : block (columnOK true (flip 148) yv51 ws angular148) 54 1 = true := by decide +kernel
theorem yc148_55 : block (columnOK true (flip 148) yv51 ws angular148) 55 1 = true := by decide +kernel
theorem yc148_56 : block (columnOK true (flip 148) yv51 ws angular148) 56 1 = true := by decide +kernel
theorem yc148_57 : block (columnOK true (flip 148) yv51 ws angular148) 57 1 = true := by decide +kernel
theorem yc148_58 : block (columnOK true (flip 148) yv51 ws angular148) 58 1 = true := by decide +kernel
theorem yc148_59 : block (columnOK true (flip 148) yv51 ws angular148) 59 1 = true := by decide +kernel
theorem yc148_60 : block (columnOK true (flip 148) yv51 ws angular148) 60 1 = true := by decide +kernel
theorem yc148 : every (columnOK true (flip 148) yv51 ws angular148) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc148_0 yc148_1 rfl rfl) yc148_2 rfl rfl) yc148_3 rfl rfl) yc148_4 rfl rfl) yc148_5 rfl rfl) yc148_6 rfl rfl) yc148_7 rfl rfl) yc148_8 rfl rfl) yc148_9 rfl rfl) yc148_10 rfl rfl) yc148_11 rfl rfl) yc148_12 rfl rfl) yc148_13 rfl rfl) yc148_14 rfl rfl) yc148_15 rfl rfl) yc148_16 rfl rfl) yc148_17 rfl rfl) yc148_18 rfl rfl) yc148_19 rfl rfl) yc148_20 rfl rfl) yc148_21 rfl rfl) yc148_22 rfl rfl) yc148_23 rfl rfl) yc148_24 rfl rfl) yc148_25 rfl rfl) yc148_26 rfl rfl) yc148_27 rfl rfl) yc148_28 rfl rfl) yc148_29 rfl rfl) yc148_30 rfl rfl) yc148_31 rfl rfl) yc148_32 rfl rfl) yc148_33 rfl rfl) yc148_34 rfl rfl) yc148_35 rfl rfl) yc148_36 rfl rfl) yc148_37 rfl rfl) yc148_38 rfl rfl) yc148_39 rfl rfl) yc148_40 rfl rfl) yc148_41 rfl rfl) yc148_42 rfl rfl) yc148_43 rfl rfl) yc148_44 rfl rfl) yc148_45 rfl rfl) yc148_46 rfl rfl) yc148_47 rfl rfl) yc148_48 rfl rfl) yc148_49 rfl rfl) yc148_50 rfl rfl) yc148_51 rfl rfl) yc148_52 rfl rfl) yc148_53 rfl rfl) yc148_54 rfl rfl) yc148_55 rfl rfl) yc148_56 rfl rfl) yc148_57 rfl rfl) yc148_58 rfl rfl) yc148_59 rfl rfl) yc148_60 rfl rfl)
theorem yl148 : link 1026 true (flip 148) (read b51) yv51 ws angular148 = true :=
  linkFull yt51 yc148 (by decide +kernel)
theorem mid148 : intermediateOK angular148 = true := by decide +kernel
