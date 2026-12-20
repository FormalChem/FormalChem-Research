import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a38 : Data := yReal 38
def b38 : Data := yImag 38
theorem yr38_0 : block (angChecks 38 a38 b38) 0 34 = true := angBlock_to_block 38 a38 b38 0 34 (by decide +kernel)
theorem yr38_1 : block (angChecks 38 a38 b38) 34 34 = true := angBlock_to_block 38 a38 b38 34 34 (by decide +kernel)
theorem yr38_2 : block (angChecks 38 a38 b38) 68 34 = true := angBlock_to_block 38 a38 b38 68 34 (by decide +kernel)
theorem yr38_3 : block (angChecks 38 a38 b38) 102 34 = true := angBlock_to_block 38 a38 b38 102 34 (by decide +kernel)
theorem yr38_4 : block (angChecks 38 a38 b38) 136 34 = true := angBlock_to_block 38 a38 b38 136 34 (by decide +kernel)
theorem yr38_5 : block (angChecks 38 a38 b38) 170 34 = true := angBlock_to_block 38 a38 b38 170 34 (by decide +kernel)
theorem yr38_6 : block (angChecks 38 a38 b38) 204 34 = true := angBlock_to_block 38 a38 b38 204 34 (by decide +kernel)
theorem yr38_7 : block (angChecks 38 a38 b38) 238 34 = true := angBlock_to_block 38 a38 b38 238 34 (by decide +kernel)
theorem yr38_8 : block (angChecks 38 a38 b38) 272 34 = true := angBlock_to_block 38 a38 b38 272 34 (by decide +kernel)
theorem yr38_9 : block (angChecks 38 a38 b38) 306 34 = true := angBlock_to_block 38 a38 b38 306 34 (by decide +kernel)
theorem yr38_10 : block (angChecks 38 a38 b38) 340 34 = true := angBlock_to_block 38 a38 b38 340 34 (by decide +kernel)
theorem yr38_11 : block (angChecks 38 a38 b38) 374 34 = true := angBlock_to_block 38 a38 b38 374 34 (by decide +kernel)
theorem yr38_12 : block (angChecks 38 a38 b38) 408 34 = true := angBlock_to_block 38 a38 b38 408 34 (by decide +kernel)
theorem yr38_13 : block (angChecks 38 a38 b38) 442 34 = true := angBlock_to_block 38 a38 b38 442 34 (by decide +kernel)
theorem yr38_14 : block (angChecks 38 a38 b38) 476 34 = true := angBlock_to_block 38 a38 b38 476 34 (by decide +kernel)
theorem yr38_15 : block (angChecks 38 a38 b38) 510 34 = true := angBlock_to_block 38 a38 b38 510 34 (by decide +kernel)
theorem yr38_16 : block (angChecks 38 a38 b38) 544 34 = true := angBlock_to_block 38 a38 b38 544 34 (by decide +kernel)
theorem yr38_17 : block (angChecks 38 a38 b38) 578 34 = true := angBlock_to_block 38 a38 b38 578 34 (by decide +kernel)
theorem yr38_18 : block (angChecks 38 a38 b38) 612 34 = true := angBlock_to_block 38 a38 b38 612 34 (by decide +kernel)
theorem yr38_19 : block (angChecks 38 a38 b38) 646 34 = true := angBlock_to_block 38 a38 b38 646 34 (by decide +kernel)
theorem yr38_20 : block (angChecks 38 a38 b38) 680 34 = true := angBlock_to_block 38 a38 b38 680 34 (by decide +kernel)
theorem yr38_21 : block (angChecks 38 a38 b38) 714 34 = true := angBlock_to_block 38 a38 b38 714 34 (by decide +kernel)
theorem yr38_22 : block (angChecks 38 a38 b38) 748 34 = true := angBlock_to_block 38 a38 b38 748 34 (by decide +kernel)
theorem yr38_23 : block (angChecks 38 a38 b38) 782 34 = true := angBlock_to_block 38 a38 b38 782 34 (by decide +kernel)
theorem yr38_24 : block (angChecks 38 a38 b38) 816 34 = true := angBlock_to_block 38 a38 b38 816 34 (by decide +kernel)
theorem yr38_25 : block (angChecks 38 a38 b38) 850 34 = true := angBlock_to_block 38 a38 b38 850 34 (by decide +kernel)
theorem yr38_26 : block (angChecks 38 a38 b38) 884 34 = true := angBlock_to_block 38 a38 b38 884 34 (by decide +kernel)
theorem yr38_27 : block (angChecks 38 a38 b38) 918 34 = true := angBlock_to_block 38 a38 b38 918 34 (by decide +kernel)
theorem yr38_28 : block (angChecks 38 a38 b38) 952 34 = true := angBlock_to_block 38 a38 b38 952 34 (by decide +kernel)
theorem yr38_29 : block (angChecks 38 a38 b38) 986 34 = true := angBlock_to_block 38 a38 b38 986 34 (by decide +kernel)
theorem yr38_30 : block (angChecks 38 a38 b38) 1020 6 = true := angBlock_to_block 38 a38 b38 1020 6 (by decide +kernel)
theorem yr38 : angularOK (ycell 38) (read a38) (read b38) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr38_0 yr38_1 rfl rfl) yr38_2 rfl rfl) yr38_3 rfl rfl) yr38_4 rfl rfl) yr38_5 rfl rfl) yr38_6 rfl rfl) yr38_7 rfl rfl) yr38_8 rfl rfl) yr38_9 rfl rfl) yr38_10 rfl rfl) yr38_11 rfl rfl) yr38_12 rfl rfl) yr38_13 rfl rfl) yr38_14 rfl rfl) yr38_15 rfl rfl) yr38_16 rfl rfl) yr38_17 rfl rfl) yr38_18 rfl rfl) yr38_19 rfl rfl) yr38_20 rfl rfl) yr38_21 rfl rfl) yr38_22 rfl rfl) yr38_23 rfl rfl) yr38_24 rfl rfl) yr38_25 rfl rfl) yr38_26 rfl rfl) yr38_27 rfl rfl) yr38_28 rfl rfl) yr38_29 rfl rfl) yr38_30 rfl rfl) (by decide +kernel)

def yv38 : PackedRows := yPacked 38
theorem yt38_0 : block (taylorOK (read b38) yv38) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 0 65 (by decide +kernel)
theorem yt38_1 : block (taylorOK (read b38) yv38) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 65 65 (by decide +kernel)
theorem yt38_2 : block (taylorOK (read b38) yv38) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 130 65 (by decide +kernel)
theorem yt38_3 : block (taylorOK (read b38) yv38) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 195 65 (by decide +kernel)
theorem yt38_4 : block (taylorOK (read b38) yv38) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 260 65 (by decide +kernel)
theorem yt38_5 : block (taylorOK (read b38) yv38) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 325 65 (by decide +kernel)
theorem yt38_6 : block (taylorOK (read b38) yv38) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 390 65 (by decide +kernel)
theorem yt38_7 : block (taylorOK (read b38) yv38) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 455 65 (by decide +kernel)
theorem yt38_8 : block (taylorOK (read b38) yv38) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 520 65 (by decide +kernel)
theorem yt38_9 : block (taylorOK (read b38) yv38) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 585 65 (by decide +kernel)
theorem yt38_10 : block (taylorOK (read b38) yv38) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 650 65 (by decide +kernel)
theorem yt38_11 : block (taylorOK (read b38) yv38) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 715 65 (by decide +kernel)
theorem yt38_12 : block (taylorOK (read b38) yv38) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 780 65 (by decide +kernel)
theorem yt38_13 : block (taylorOK (read b38) yv38) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 845 65 (by decide +kernel)
theorem yt38_14 : block (taylorOK (read b38) yv38) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 910 65 (by decide +kernel)
theorem yt38_15 : block (taylorOK (read b38) yv38) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b38 yv38 975 51 (by decide +kernel)
theorem yt38 : every (taylorOK (read b38) yv38) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt38_0 yt38_1 rfl rfl) yt38_2 rfl rfl) yt38_3 rfl rfl) yt38_4 rfl rfl) yt38_5 rfl rfl) yt38_6 rfl rfl) yt38_7 rfl rfl) yt38_8 rfl rfl) yt38_9 rfl rfl) yt38_10 rfl rfl) yt38_11 rfl rfl) yt38_12 rfl rfl) yt38_13 rfl rfl) yt38_14 rfl rfl) yt38_15 rfl rfl)
theorem yc38_0 : block (columnOK true (flip 38) yv38 ws angular38) 0 1 = true := by decide +kernel
theorem yc38_1 : block (columnOK true (flip 38) yv38 ws angular38) 1 1 = true := by decide +kernel
theorem yc38_2 : block (columnOK true (flip 38) yv38 ws angular38) 2 1 = true := by decide +kernel
theorem yc38_3 : block (columnOK true (flip 38) yv38 ws angular38) 3 1 = true := by decide +kernel
theorem yc38_4 : block (columnOK true (flip 38) yv38 ws angular38) 4 1 = true := by decide +kernel
theorem yc38_5 : block (columnOK true (flip 38) yv38 ws angular38) 5 1 = true := by decide +kernel
theorem yc38_6 : block (columnOK true (flip 38) yv38 ws angular38) 6 1 = true := by decide +kernel
theorem yc38_7 : block (columnOK true (flip 38) yv38 ws angular38) 7 1 = true := by decide +kernel
theorem yc38_8 : block (columnOK true (flip 38) yv38 ws angular38) 8 1 = true := by decide +kernel
theorem yc38_9 : block (columnOK true (flip 38) yv38 ws angular38) 9 1 = true := by decide +kernel
theorem yc38_10 : block (columnOK true (flip 38) yv38 ws angular38) 10 1 = true := by decide +kernel
theorem yc38_11 : block (columnOK true (flip 38) yv38 ws angular38) 11 1 = true := by decide +kernel
theorem yc38_12 : block (columnOK true (flip 38) yv38 ws angular38) 12 1 = true := by decide +kernel
theorem yc38_13 : block (columnOK true (flip 38) yv38 ws angular38) 13 1 = true := by decide +kernel
theorem yc38_14 : block (columnOK true (flip 38) yv38 ws angular38) 14 1 = true := by decide +kernel
theorem yc38_15 : block (columnOK true (flip 38) yv38 ws angular38) 15 1 = true := by decide +kernel
theorem yc38_16 : block (columnOK true (flip 38) yv38 ws angular38) 16 1 = true := by decide +kernel
theorem yc38_17 : block (columnOK true (flip 38) yv38 ws angular38) 17 1 = true := by decide +kernel
theorem yc38_18 : block (columnOK true (flip 38) yv38 ws angular38) 18 1 = true := by decide +kernel
theorem yc38_19 : block (columnOK true (flip 38) yv38 ws angular38) 19 1 = true := by decide +kernel
theorem yc38_20 : block (columnOK true (flip 38) yv38 ws angular38) 20 1 = true := by decide +kernel
theorem yc38_21 : block (columnOK true (flip 38) yv38 ws angular38) 21 1 = true := by decide +kernel
theorem yc38_22 : block (columnOK true (flip 38) yv38 ws angular38) 22 1 = true := by decide +kernel
theorem yc38_23 : block (columnOK true (flip 38) yv38 ws angular38) 23 1 = true := by decide +kernel
theorem yc38_24 : block (columnOK true (flip 38) yv38 ws angular38) 24 1 = true := by decide +kernel
theorem yc38_25 : block (columnOK true (flip 38) yv38 ws angular38) 25 1 = true := by decide +kernel
theorem yc38_26 : block (columnOK true (flip 38) yv38 ws angular38) 26 1 = true := by decide +kernel
theorem yc38_27 : block (columnOK true (flip 38) yv38 ws angular38) 27 1 = true := by decide +kernel
theorem yc38_28 : block (columnOK true (flip 38) yv38 ws angular38) 28 1 = true := by decide +kernel
theorem yc38_29 : block (columnOK true (flip 38) yv38 ws angular38) 29 1 = true := by decide +kernel
theorem yc38_30 : block (columnOK true (flip 38) yv38 ws angular38) 30 1 = true := by decide +kernel
theorem yc38_31 : block (columnOK true (flip 38) yv38 ws angular38) 31 1 = true := by decide +kernel
theorem yc38_32 : block (columnOK true (flip 38) yv38 ws angular38) 32 1 = true := by decide +kernel
theorem yc38_33 : block (columnOK true (flip 38) yv38 ws angular38) 33 1 = true := by decide +kernel
theorem yc38_34 : block (columnOK true (flip 38) yv38 ws angular38) 34 1 = true := by decide +kernel
theorem yc38_35 : block (columnOK true (flip 38) yv38 ws angular38) 35 1 = true := by decide +kernel
theorem yc38_36 : block (columnOK true (flip 38) yv38 ws angular38) 36 1 = true := by decide +kernel
theorem yc38_37 : block (columnOK true (flip 38) yv38 ws angular38) 37 1 = true := by decide +kernel
theorem yc38_38 : block (columnOK true (flip 38) yv38 ws angular38) 38 1 = true := by decide +kernel
theorem yc38_39 : block (columnOK true (flip 38) yv38 ws angular38) 39 1 = true := by decide +kernel
theorem yc38_40 : block (columnOK true (flip 38) yv38 ws angular38) 40 1 = true := by decide +kernel
theorem yc38_41 : block (columnOK true (flip 38) yv38 ws angular38) 41 1 = true := by decide +kernel
theorem yc38_42 : block (columnOK true (flip 38) yv38 ws angular38) 42 1 = true := by decide +kernel
theorem yc38_43 : block (columnOK true (flip 38) yv38 ws angular38) 43 1 = true := by decide +kernel
theorem yc38_44 : block (columnOK true (flip 38) yv38 ws angular38) 44 1 = true := by decide +kernel
theorem yc38_45 : block (columnOK true (flip 38) yv38 ws angular38) 45 1 = true := by decide +kernel
theorem yc38_46 : block (columnOK true (flip 38) yv38 ws angular38) 46 1 = true := by decide +kernel
theorem yc38_47 : block (columnOK true (flip 38) yv38 ws angular38) 47 1 = true := by decide +kernel
theorem yc38_48 : block (columnOK true (flip 38) yv38 ws angular38) 48 1 = true := by decide +kernel
theorem yc38_49 : block (columnOK true (flip 38) yv38 ws angular38) 49 1 = true := by decide +kernel
theorem yc38_50 : block (columnOK true (flip 38) yv38 ws angular38) 50 1 = true := by decide +kernel
theorem yc38_51 : block (columnOK true (flip 38) yv38 ws angular38) 51 1 = true := by decide +kernel
theorem yc38_52 : block (columnOK true (flip 38) yv38 ws angular38) 52 1 = true := by decide +kernel
theorem yc38_53 : block (columnOK true (flip 38) yv38 ws angular38) 53 1 = true := by decide +kernel
theorem yc38_54 : block (columnOK true (flip 38) yv38 ws angular38) 54 1 = true := by decide +kernel
theorem yc38_55 : block (columnOK true (flip 38) yv38 ws angular38) 55 1 = true := by decide +kernel
theorem yc38_56 : block (columnOK true (flip 38) yv38 ws angular38) 56 1 = true := by decide +kernel
theorem yc38_57 : block (columnOK true (flip 38) yv38 ws angular38) 57 1 = true := by decide +kernel
theorem yc38_58 : block (columnOK true (flip 38) yv38 ws angular38) 58 1 = true := by decide +kernel
theorem yc38_59 : block (columnOK true (flip 38) yv38 ws angular38) 59 1 = true := by decide +kernel
theorem yc38_60 : block (columnOK true (flip 38) yv38 ws angular38) 60 1 = true := by decide +kernel
theorem yc38 : every (columnOK true (flip 38) yv38 ws angular38) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc38_0 yc38_1 rfl rfl) yc38_2 rfl rfl) yc38_3 rfl rfl) yc38_4 rfl rfl) yc38_5 rfl rfl) yc38_6 rfl rfl) yc38_7 rfl rfl) yc38_8 rfl rfl) yc38_9 rfl rfl) yc38_10 rfl rfl) yc38_11 rfl rfl) yc38_12 rfl rfl) yc38_13 rfl rfl) yc38_14 rfl rfl) yc38_15 rfl rfl) yc38_16 rfl rfl) yc38_17 rfl rfl) yc38_18 rfl rfl) yc38_19 rfl rfl) yc38_20 rfl rfl) yc38_21 rfl rfl) yc38_22 rfl rfl) yc38_23 rfl rfl) yc38_24 rfl rfl) yc38_25 rfl rfl) yc38_26 rfl rfl) yc38_27 rfl rfl) yc38_28 rfl rfl) yc38_29 rfl rfl) yc38_30 rfl rfl) yc38_31 rfl rfl) yc38_32 rfl rfl) yc38_33 rfl rfl) yc38_34 rfl rfl) yc38_35 rfl rfl) yc38_36 rfl rfl) yc38_37 rfl rfl) yc38_38 rfl rfl) yc38_39 rfl rfl) yc38_40 rfl rfl) yc38_41 rfl rfl) yc38_42 rfl rfl) yc38_43 rfl rfl) yc38_44 rfl rfl) yc38_45 rfl rfl) yc38_46 rfl rfl) yc38_47 rfl rfl) yc38_48 rfl rfl) yc38_49 rfl rfl) yc38_50 rfl rfl) yc38_51 rfl rfl) yc38_52 rfl rfl) yc38_53 rfl rfl) yc38_54 rfl rfl) yc38_55 rfl rfl) yc38_56 rfl rfl) yc38_57 rfl rfl) yc38_58 rfl rfl) yc38_59 rfl rfl) yc38_60 rfl rfl)
theorem yl38 : link 1026 true (flip 38) (read b38) yv38 ws angular38 = true :=
  linkFull yt38 yc38 (by decide +kernel)
theorem mid38 : intermediateOK angular38 = true := by decide +kernel
theorem yc135_0 : block (columnOK true (flip 135) yv38 ws angular135) 0 1 = true := by decide +kernel
theorem yc135_1 : block (columnOK true (flip 135) yv38 ws angular135) 1 1 = true := by decide +kernel
theorem yc135_2 : block (columnOK true (flip 135) yv38 ws angular135) 2 1 = true := by decide +kernel
theorem yc135_3 : block (columnOK true (flip 135) yv38 ws angular135) 3 1 = true := by decide +kernel
theorem yc135_4 : block (columnOK true (flip 135) yv38 ws angular135) 4 1 = true := by decide +kernel
theorem yc135_5 : block (columnOK true (flip 135) yv38 ws angular135) 5 1 = true := by decide +kernel
theorem yc135_6 : block (columnOK true (flip 135) yv38 ws angular135) 6 1 = true := by decide +kernel
theorem yc135_7 : block (columnOK true (flip 135) yv38 ws angular135) 7 1 = true := by decide +kernel
theorem yc135_8 : block (columnOK true (flip 135) yv38 ws angular135) 8 1 = true := by decide +kernel
theorem yc135_9 : block (columnOK true (flip 135) yv38 ws angular135) 9 1 = true := by decide +kernel
theorem yc135_10 : block (columnOK true (flip 135) yv38 ws angular135) 10 1 = true := by decide +kernel
theorem yc135_11 : block (columnOK true (flip 135) yv38 ws angular135) 11 1 = true := by decide +kernel
theorem yc135_12 : block (columnOK true (flip 135) yv38 ws angular135) 12 1 = true := by decide +kernel
theorem yc135_13 : block (columnOK true (flip 135) yv38 ws angular135) 13 1 = true := by decide +kernel
theorem yc135_14 : block (columnOK true (flip 135) yv38 ws angular135) 14 1 = true := by decide +kernel
theorem yc135_15 : block (columnOK true (flip 135) yv38 ws angular135) 15 1 = true := by decide +kernel
theorem yc135_16 : block (columnOK true (flip 135) yv38 ws angular135) 16 1 = true := by decide +kernel
theorem yc135_17 : block (columnOK true (flip 135) yv38 ws angular135) 17 1 = true := by decide +kernel
theorem yc135_18 : block (columnOK true (flip 135) yv38 ws angular135) 18 1 = true := by decide +kernel
theorem yc135_19 : block (columnOK true (flip 135) yv38 ws angular135) 19 1 = true := by decide +kernel
theorem yc135_20 : block (columnOK true (flip 135) yv38 ws angular135) 20 1 = true := by decide +kernel
theorem yc135_21 : block (columnOK true (flip 135) yv38 ws angular135) 21 1 = true := by decide +kernel
theorem yc135_22 : block (columnOK true (flip 135) yv38 ws angular135) 22 1 = true := by decide +kernel
theorem yc135_23 : block (columnOK true (flip 135) yv38 ws angular135) 23 1 = true := by decide +kernel
theorem yc135_24 : block (columnOK true (flip 135) yv38 ws angular135) 24 1 = true := by decide +kernel
theorem yc135_25 : block (columnOK true (flip 135) yv38 ws angular135) 25 1 = true := by decide +kernel
theorem yc135_26 : block (columnOK true (flip 135) yv38 ws angular135) 26 1 = true := by decide +kernel
theorem yc135_27 : block (columnOK true (flip 135) yv38 ws angular135) 27 1 = true := by decide +kernel
theorem yc135_28 : block (columnOK true (flip 135) yv38 ws angular135) 28 1 = true := by decide +kernel
theorem yc135_29 : block (columnOK true (flip 135) yv38 ws angular135) 29 1 = true := by decide +kernel
theorem yc135_30 : block (columnOK true (flip 135) yv38 ws angular135) 30 1 = true := by decide +kernel
theorem yc135_31 : block (columnOK true (flip 135) yv38 ws angular135) 31 1 = true := by decide +kernel
theorem yc135_32 : block (columnOK true (flip 135) yv38 ws angular135) 32 1 = true := by decide +kernel
theorem yc135_33 : block (columnOK true (flip 135) yv38 ws angular135) 33 1 = true := by decide +kernel
theorem yc135_34 : block (columnOK true (flip 135) yv38 ws angular135) 34 1 = true := by decide +kernel
theorem yc135_35 : block (columnOK true (flip 135) yv38 ws angular135) 35 1 = true := by decide +kernel
theorem yc135_36 : block (columnOK true (flip 135) yv38 ws angular135) 36 1 = true := by decide +kernel
theorem yc135_37 : block (columnOK true (flip 135) yv38 ws angular135) 37 1 = true := by decide +kernel
theorem yc135_38 : block (columnOK true (flip 135) yv38 ws angular135) 38 1 = true := by decide +kernel
theorem yc135_39 : block (columnOK true (flip 135) yv38 ws angular135) 39 1 = true := by decide +kernel
theorem yc135_40 : block (columnOK true (flip 135) yv38 ws angular135) 40 1 = true := by decide +kernel
theorem yc135_41 : block (columnOK true (flip 135) yv38 ws angular135) 41 1 = true := by decide +kernel
theorem yc135_42 : block (columnOK true (flip 135) yv38 ws angular135) 42 1 = true := by decide +kernel
theorem yc135_43 : block (columnOK true (flip 135) yv38 ws angular135) 43 1 = true := by decide +kernel
theorem yc135_44 : block (columnOK true (flip 135) yv38 ws angular135) 44 1 = true := by decide +kernel
theorem yc135_45 : block (columnOK true (flip 135) yv38 ws angular135) 45 1 = true := by decide +kernel
theorem yc135_46 : block (columnOK true (flip 135) yv38 ws angular135) 46 1 = true := by decide +kernel
theorem yc135_47 : block (columnOK true (flip 135) yv38 ws angular135) 47 1 = true := by decide +kernel
theorem yc135_48 : block (columnOK true (flip 135) yv38 ws angular135) 48 1 = true := by decide +kernel
theorem yc135_49 : block (columnOK true (flip 135) yv38 ws angular135) 49 1 = true := by decide +kernel
theorem yc135_50 : block (columnOK true (flip 135) yv38 ws angular135) 50 1 = true := by decide +kernel
theorem yc135_51 : block (columnOK true (flip 135) yv38 ws angular135) 51 1 = true := by decide +kernel
theorem yc135_52 : block (columnOK true (flip 135) yv38 ws angular135) 52 1 = true := by decide +kernel
theorem yc135_53 : block (columnOK true (flip 135) yv38 ws angular135) 53 1 = true := by decide +kernel
theorem yc135_54 : block (columnOK true (flip 135) yv38 ws angular135) 54 1 = true := by decide +kernel
theorem yc135_55 : block (columnOK true (flip 135) yv38 ws angular135) 55 1 = true := by decide +kernel
theorem yc135_56 : block (columnOK true (flip 135) yv38 ws angular135) 56 1 = true := by decide +kernel
theorem yc135_57 : block (columnOK true (flip 135) yv38 ws angular135) 57 1 = true := by decide +kernel
theorem yc135_58 : block (columnOK true (flip 135) yv38 ws angular135) 58 1 = true := by decide +kernel
theorem yc135_59 : block (columnOK true (flip 135) yv38 ws angular135) 59 1 = true := by decide +kernel
theorem yc135_60 : block (columnOK true (flip 135) yv38 ws angular135) 60 1 = true := by decide +kernel
theorem yc135 : every (columnOK true (flip 135) yv38 ws angular135) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc135_0 yc135_1 rfl rfl) yc135_2 rfl rfl) yc135_3 rfl rfl) yc135_4 rfl rfl) yc135_5 rfl rfl) yc135_6 rfl rfl) yc135_7 rfl rfl) yc135_8 rfl rfl) yc135_9 rfl rfl) yc135_10 rfl rfl) yc135_11 rfl rfl) yc135_12 rfl rfl) yc135_13 rfl rfl) yc135_14 rfl rfl) yc135_15 rfl rfl) yc135_16 rfl rfl) yc135_17 rfl rfl) yc135_18 rfl rfl) yc135_19 rfl rfl) yc135_20 rfl rfl) yc135_21 rfl rfl) yc135_22 rfl rfl) yc135_23 rfl rfl) yc135_24 rfl rfl) yc135_25 rfl rfl) yc135_26 rfl rfl) yc135_27 rfl rfl) yc135_28 rfl rfl) yc135_29 rfl rfl) yc135_30 rfl rfl) yc135_31 rfl rfl) yc135_32 rfl rfl) yc135_33 rfl rfl) yc135_34 rfl rfl) yc135_35 rfl rfl) yc135_36 rfl rfl) yc135_37 rfl rfl) yc135_38 rfl rfl) yc135_39 rfl rfl) yc135_40 rfl rfl) yc135_41 rfl rfl) yc135_42 rfl rfl) yc135_43 rfl rfl) yc135_44 rfl rfl) yc135_45 rfl rfl) yc135_46 rfl rfl) yc135_47 rfl rfl) yc135_48 rfl rfl) yc135_49 rfl rfl) yc135_50 rfl rfl) yc135_51 rfl rfl) yc135_52 rfl rfl) yc135_53 rfl rfl) yc135_54 rfl rfl) yc135_55 rfl rfl) yc135_56 rfl rfl) yc135_57 rfl rfl) yc135_58 rfl rfl) yc135_59 rfl rfl) yc135_60 rfl rfl)
theorem yl135 : link 1026 true (flip 135) (read b38) yv38 ws angular135 = true :=
  linkFull yt38 yc135 (by decide +kernel)
theorem mid135 : intermediateOK angular135 = true := by decide +kernel
