import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a44 : Data := yReal 44
def b44 : Data := yImag 44
theorem yr44_0 : block (angChecks 44 a44 b44) 0 34 = true := angBlock_to_block 44 a44 b44 0 34 (by decide +kernel)
theorem yr44_1 : block (angChecks 44 a44 b44) 34 34 = true := angBlock_to_block 44 a44 b44 34 34 (by decide +kernel)
theorem yr44_2 : block (angChecks 44 a44 b44) 68 34 = true := angBlock_to_block 44 a44 b44 68 34 (by decide +kernel)
theorem yr44_3 : block (angChecks 44 a44 b44) 102 34 = true := angBlock_to_block 44 a44 b44 102 34 (by decide +kernel)
theorem yr44_4 : block (angChecks 44 a44 b44) 136 34 = true := angBlock_to_block 44 a44 b44 136 34 (by decide +kernel)
theorem yr44_5 : block (angChecks 44 a44 b44) 170 34 = true := angBlock_to_block 44 a44 b44 170 34 (by decide +kernel)
theorem yr44_6 : block (angChecks 44 a44 b44) 204 34 = true := angBlock_to_block 44 a44 b44 204 34 (by decide +kernel)
theorem yr44_7 : block (angChecks 44 a44 b44) 238 34 = true := angBlock_to_block 44 a44 b44 238 34 (by decide +kernel)
theorem yr44_8 : block (angChecks 44 a44 b44) 272 34 = true := angBlock_to_block 44 a44 b44 272 34 (by decide +kernel)
theorem yr44_9 : block (angChecks 44 a44 b44) 306 34 = true := angBlock_to_block 44 a44 b44 306 34 (by decide +kernel)
theorem yr44_10 : block (angChecks 44 a44 b44) 340 34 = true := angBlock_to_block 44 a44 b44 340 34 (by decide +kernel)
theorem yr44_11 : block (angChecks 44 a44 b44) 374 34 = true := angBlock_to_block 44 a44 b44 374 34 (by decide +kernel)
theorem yr44_12 : block (angChecks 44 a44 b44) 408 34 = true := angBlock_to_block 44 a44 b44 408 34 (by decide +kernel)
theorem yr44_13 : block (angChecks 44 a44 b44) 442 34 = true := angBlock_to_block 44 a44 b44 442 34 (by decide +kernel)
theorem yr44_14 : block (angChecks 44 a44 b44) 476 34 = true := angBlock_to_block 44 a44 b44 476 34 (by decide +kernel)
theorem yr44_15 : block (angChecks 44 a44 b44) 510 34 = true := angBlock_to_block 44 a44 b44 510 34 (by decide +kernel)
theorem yr44_16 : block (angChecks 44 a44 b44) 544 34 = true := angBlock_to_block 44 a44 b44 544 34 (by decide +kernel)
theorem yr44_17 : block (angChecks 44 a44 b44) 578 34 = true := angBlock_to_block 44 a44 b44 578 34 (by decide +kernel)
theorem yr44_18 : block (angChecks 44 a44 b44) 612 34 = true := angBlock_to_block 44 a44 b44 612 34 (by decide +kernel)
theorem yr44_19 : block (angChecks 44 a44 b44) 646 34 = true := angBlock_to_block 44 a44 b44 646 34 (by decide +kernel)
theorem yr44_20 : block (angChecks 44 a44 b44) 680 34 = true := angBlock_to_block 44 a44 b44 680 34 (by decide +kernel)
theorem yr44_21 : block (angChecks 44 a44 b44) 714 34 = true := angBlock_to_block 44 a44 b44 714 34 (by decide +kernel)
theorem yr44_22 : block (angChecks 44 a44 b44) 748 34 = true := angBlock_to_block 44 a44 b44 748 34 (by decide +kernel)
theorem yr44_23 : block (angChecks 44 a44 b44) 782 34 = true := angBlock_to_block 44 a44 b44 782 34 (by decide +kernel)
theorem yr44_24 : block (angChecks 44 a44 b44) 816 34 = true := angBlock_to_block 44 a44 b44 816 34 (by decide +kernel)
theorem yr44_25 : block (angChecks 44 a44 b44) 850 34 = true := angBlock_to_block 44 a44 b44 850 34 (by decide +kernel)
theorem yr44_26 : block (angChecks 44 a44 b44) 884 34 = true := angBlock_to_block 44 a44 b44 884 34 (by decide +kernel)
theorem yr44_27 : block (angChecks 44 a44 b44) 918 34 = true := angBlock_to_block 44 a44 b44 918 34 (by decide +kernel)
theorem yr44_28 : block (angChecks 44 a44 b44) 952 34 = true := angBlock_to_block 44 a44 b44 952 34 (by decide +kernel)
theorem yr44_29 : block (angChecks 44 a44 b44) 986 34 = true := angBlock_to_block 44 a44 b44 986 34 (by decide +kernel)
theorem yr44_30 : block (angChecks 44 a44 b44) 1020 6 = true := angBlock_to_block 44 a44 b44 1020 6 (by decide +kernel)
theorem yr44 : angularOK (ycell 44) (read a44) (read b44) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr44_0 yr44_1 rfl rfl) yr44_2 rfl rfl) yr44_3 rfl rfl) yr44_4 rfl rfl) yr44_5 rfl rfl) yr44_6 rfl rfl) yr44_7 rfl rfl) yr44_8 rfl rfl) yr44_9 rfl rfl) yr44_10 rfl rfl) yr44_11 rfl rfl) yr44_12 rfl rfl) yr44_13 rfl rfl) yr44_14 rfl rfl) yr44_15 rfl rfl) yr44_16 rfl rfl) yr44_17 rfl rfl) yr44_18 rfl rfl) yr44_19 rfl rfl) yr44_20 rfl rfl) yr44_21 rfl rfl) yr44_22 rfl rfl) yr44_23 rfl rfl) yr44_24 rfl rfl) yr44_25 rfl rfl) yr44_26 rfl rfl) yr44_27 rfl rfl) yr44_28 rfl rfl) yr44_29 rfl rfl) yr44_30 rfl rfl) (by decide +kernel)

def yv44 : PackedRows := yPacked 44
theorem yt44_0 : block (taylorOK (read b44) yv44) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 0 65 (by decide +kernel)
theorem yt44_1 : block (taylorOK (read b44) yv44) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 65 65 (by decide +kernel)
theorem yt44_2 : block (taylorOK (read b44) yv44) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 130 65 (by decide +kernel)
theorem yt44_3 : block (taylorOK (read b44) yv44) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 195 65 (by decide +kernel)
theorem yt44_4 : block (taylorOK (read b44) yv44) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 260 65 (by decide +kernel)
theorem yt44_5 : block (taylorOK (read b44) yv44) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 325 65 (by decide +kernel)
theorem yt44_6 : block (taylorOK (read b44) yv44) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 390 65 (by decide +kernel)
theorem yt44_7 : block (taylorOK (read b44) yv44) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 455 65 (by decide +kernel)
theorem yt44_8 : block (taylorOK (read b44) yv44) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 520 65 (by decide +kernel)
theorem yt44_9 : block (taylorOK (read b44) yv44) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 585 65 (by decide +kernel)
theorem yt44_10 : block (taylorOK (read b44) yv44) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 650 65 (by decide +kernel)
theorem yt44_11 : block (taylorOK (read b44) yv44) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 715 65 (by decide +kernel)
theorem yt44_12 : block (taylorOK (read b44) yv44) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 780 65 (by decide +kernel)
theorem yt44_13 : block (taylorOK (read b44) yv44) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 845 65 (by decide +kernel)
theorem yt44_14 : block (taylorOK (read b44) yv44) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 910 65 (by decide +kernel)
theorem yt44_15 : block (taylorOK (read b44) yv44) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b44 yv44 975 51 (by decide +kernel)
theorem yt44 : every (taylorOK (read b44) yv44) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt44_0 yt44_1 rfl rfl) yt44_2 rfl rfl) yt44_3 rfl rfl) yt44_4 rfl rfl) yt44_5 rfl rfl) yt44_6 rfl rfl) yt44_7 rfl rfl) yt44_8 rfl rfl) yt44_9 rfl rfl) yt44_10 rfl rfl) yt44_11 rfl rfl) yt44_12 rfl rfl) yt44_13 rfl rfl) yt44_14 rfl rfl) yt44_15 rfl rfl)
theorem yc44_0 : block (columnOK true (flip 44) yv44 ws angular44) 0 1 = true := by decide +kernel
theorem yc44_1 : block (columnOK true (flip 44) yv44 ws angular44) 1 1 = true := by decide +kernel
theorem yc44_2 : block (columnOK true (flip 44) yv44 ws angular44) 2 1 = true := by decide +kernel
theorem yc44_3 : block (columnOK true (flip 44) yv44 ws angular44) 3 1 = true := by decide +kernel
theorem yc44_4 : block (columnOK true (flip 44) yv44 ws angular44) 4 1 = true := by decide +kernel
theorem yc44_5 : block (columnOK true (flip 44) yv44 ws angular44) 5 1 = true := by decide +kernel
theorem yc44_6 : block (columnOK true (flip 44) yv44 ws angular44) 6 1 = true := by decide +kernel
theorem yc44_7 : block (columnOK true (flip 44) yv44 ws angular44) 7 1 = true := by decide +kernel
theorem yc44_8 : block (columnOK true (flip 44) yv44 ws angular44) 8 1 = true := by decide +kernel
theorem yc44_9 : block (columnOK true (flip 44) yv44 ws angular44) 9 1 = true := by decide +kernel
theorem yc44_10 : block (columnOK true (flip 44) yv44 ws angular44) 10 1 = true := by decide +kernel
theorem yc44_11 : block (columnOK true (flip 44) yv44 ws angular44) 11 1 = true := by decide +kernel
theorem yc44_12 : block (columnOK true (flip 44) yv44 ws angular44) 12 1 = true := by decide +kernel
theorem yc44_13 : block (columnOK true (flip 44) yv44 ws angular44) 13 1 = true := by decide +kernel
theorem yc44_14 : block (columnOK true (flip 44) yv44 ws angular44) 14 1 = true := by decide +kernel
theorem yc44_15 : block (columnOK true (flip 44) yv44 ws angular44) 15 1 = true := by decide +kernel
theorem yc44_16 : block (columnOK true (flip 44) yv44 ws angular44) 16 1 = true := by decide +kernel
theorem yc44_17 : block (columnOK true (flip 44) yv44 ws angular44) 17 1 = true := by decide +kernel
theorem yc44_18 : block (columnOK true (flip 44) yv44 ws angular44) 18 1 = true := by decide +kernel
theorem yc44_19 : block (columnOK true (flip 44) yv44 ws angular44) 19 1 = true := by decide +kernel
theorem yc44_20 : block (columnOK true (flip 44) yv44 ws angular44) 20 1 = true := by decide +kernel
theorem yc44_21 : block (columnOK true (flip 44) yv44 ws angular44) 21 1 = true := by decide +kernel
theorem yc44_22 : block (columnOK true (flip 44) yv44 ws angular44) 22 1 = true := by decide +kernel
theorem yc44_23 : block (columnOK true (flip 44) yv44 ws angular44) 23 1 = true := by decide +kernel
theorem yc44_24 : block (columnOK true (flip 44) yv44 ws angular44) 24 1 = true := by decide +kernel
theorem yc44_25 : block (columnOK true (flip 44) yv44 ws angular44) 25 1 = true := by decide +kernel
theorem yc44_26 : block (columnOK true (flip 44) yv44 ws angular44) 26 1 = true := by decide +kernel
theorem yc44_27 : block (columnOK true (flip 44) yv44 ws angular44) 27 1 = true := by decide +kernel
theorem yc44_28 : block (columnOK true (flip 44) yv44 ws angular44) 28 1 = true := by decide +kernel
theorem yc44_29 : block (columnOK true (flip 44) yv44 ws angular44) 29 1 = true := by decide +kernel
theorem yc44_30 : block (columnOK true (flip 44) yv44 ws angular44) 30 1 = true := by decide +kernel
theorem yc44_31 : block (columnOK true (flip 44) yv44 ws angular44) 31 1 = true := by decide +kernel
theorem yc44_32 : block (columnOK true (flip 44) yv44 ws angular44) 32 1 = true := by decide +kernel
theorem yc44_33 : block (columnOK true (flip 44) yv44 ws angular44) 33 1 = true := by decide +kernel
theorem yc44_34 : block (columnOK true (flip 44) yv44 ws angular44) 34 1 = true := by decide +kernel
theorem yc44_35 : block (columnOK true (flip 44) yv44 ws angular44) 35 1 = true := by decide +kernel
theorem yc44_36 : block (columnOK true (flip 44) yv44 ws angular44) 36 1 = true := by decide +kernel
theorem yc44_37 : block (columnOK true (flip 44) yv44 ws angular44) 37 1 = true := by decide +kernel
theorem yc44_38 : block (columnOK true (flip 44) yv44 ws angular44) 38 1 = true := by decide +kernel
theorem yc44_39 : block (columnOK true (flip 44) yv44 ws angular44) 39 1 = true := by decide +kernel
theorem yc44_40 : block (columnOK true (flip 44) yv44 ws angular44) 40 1 = true := by decide +kernel
theorem yc44_41 : block (columnOK true (flip 44) yv44 ws angular44) 41 1 = true := by decide +kernel
theorem yc44_42 : block (columnOK true (flip 44) yv44 ws angular44) 42 1 = true := by decide +kernel
theorem yc44_43 : block (columnOK true (flip 44) yv44 ws angular44) 43 1 = true := by decide +kernel
theorem yc44_44 : block (columnOK true (flip 44) yv44 ws angular44) 44 1 = true := by decide +kernel
theorem yc44_45 : block (columnOK true (flip 44) yv44 ws angular44) 45 1 = true := by decide +kernel
theorem yc44_46 : block (columnOK true (flip 44) yv44 ws angular44) 46 1 = true := by decide +kernel
theorem yc44_47 : block (columnOK true (flip 44) yv44 ws angular44) 47 1 = true := by decide +kernel
theorem yc44_48 : block (columnOK true (flip 44) yv44 ws angular44) 48 1 = true := by decide +kernel
theorem yc44_49 : block (columnOK true (flip 44) yv44 ws angular44) 49 1 = true := by decide +kernel
theorem yc44_50 : block (columnOK true (flip 44) yv44 ws angular44) 50 1 = true := by decide +kernel
theorem yc44_51 : block (columnOK true (flip 44) yv44 ws angular44) 51 1 = true := by decide +kernel
theorem yc44_52 : block (columnOK true (flip 44) yv44 ws angular44) 52 1 = true := by decide +kernel
theorem yc44_53 : block (columnOK true (flip 44) yv44 ws angular44) 53 1 = true := by decide +kernel
theorem yc44_54 : block (columnOK true (flip 44) yv44 ws angular44) 54 1 = true := by decide +kernel
theorem yc44_55 : block (columnOK true (flip 44) yv44 ws angular44) 55 1 = true := by decide +kernel
theorem yc44_56 : block (columnOK true (flip 44) yv44 ws angular44) 56 1 = true := by decide +kernel
theorem yc44_57 : block (columnOK true (flip 44) yv44 ws angular44) 57 1 = true := by decide +kernel
theorem yc44_58 : block (columnOK true (flip 44) yv44 ws angular44) 58 1 = true := by decide +kernel
theorem yc44_59 : block (columnOK true (flip 44) yv44 ws angular44) 59 1 = true := by decide +kernel
theorem yc44_60 : block (columnOK true (flip 44) yv44 ws angular44) 60 1 = true := by decide +kernel
theorem yc44 : every (columnOK true (flip 44) yv44 ws angular44) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc44_0 yc44_1 rfl rfl) yc44_2 rfl rfl) yc44_3 rfl rfl) yc44_4 rfl rfl) yc44_5 rfl rfl) yc44_6 rfl rfl) yc44_7 rfl rfl) yc44_8 rfl rfl) yc44_9 rfl rfl) yc44_10 rfl rfl) yc44_11 rfl rfl) yc44_12 rfl rfl) yc44_13 rfl rfl) yc44_14 rfl rfl) yc44_15 rfl rfl) yc44_16 rfl rfl) yc44_17 rfl rfl) yc44_18 rfl rfl) yc44_19 rfl rfl) yc44_20 rfl rfl) yc44_21 rfl rfl) yc44_22 rfl rfl) yc44_23 rfl rfl) yc44_24 rfl rfl) yc44_25 rfl rfl) yc44_26 rfl rfl) yc44_27 rfl rfl) yc44_28 rfl rfl) yc44_29 rfl rfl) yc44_30 rfl rfl) yc44_31 rfl rfl) yc44_32 rfl rfl) yc44_33 rfl rfl) yc44_34 rfl rfl) yc44_35 rfl rfl) yc44_36 rfl rfl) yc44_37 rfl rfl) yc44_38 rfl rfl) yc44_39 rfl rfl) yc44_40 rfl rfl) yc44_41 rfl rfl) yc44_42 rfl rfl) yc44_43 rfl rfl) yc44_44 rfl rfl) yc44_45 rfl rfl) yc44_46 rfl rfl) yc44_47 rfl rfl) yc44_48 rfl rfl) yc44_49 rfl rfl) yc44_50 rfl rfl) yc44_51 rfl rfl) yc44_52 rfl rfl) yc44_53 rfl rfl) yc44_54 rfl rfl) yc44_55 rfl rfl) yc44_56 rfl rfl) yc44_57 rfl rfl) yc44_58 rfl rfl) yc44_59 rfl rfl) yc44_60 rfl rfl)
theorem yl44 : link 1026 true (flip 44) (read b44) yv44 ws angular44 = true :=
  linkFull yt44 yc44 (by decide +kernel)
theorem mid44 : intermediateOK angular44 = true := by decide +kernel
theorem yc141_0 : block (columnOK true (flip 141) yv44 ws angular141) 0 1 = true := by decide +kernel
theorem yc141_1 : block (columnOK true (flip 141) yv44 ws angular141) 1 1 = true := by decide +kernel
theorem yc141_2 : block (columnOK true (flip 141) yv44 ws angular141) 2 1 = true := by decide +kernel
theorem yc141_3 : block (columnOK true (flip 141) yv44 ws angular141) 3 1 = true := by decide +kernel
theorem yc141_4 : block (columnOK true (flip 141) yv44 ws angular141) 4 1 = true := by decide +kernel
theorem yc141_5 : block (columnOK true (flip 141) yv44 ws angular141) 5 1 = true := by decide +kernel
theorem yc141_6 : block (columnOK true (flip 141) yv44 ws angular141) 6 1 = true := by decide +kernel
theorem yc141_7 : block (columnOK true (flip 141) yv44 ws angular141) 7 1 = true := by decide +kernel
theorem yc141_8 : block (columnOK true (flip 141) yv44 ws angular141) 8 1 = true := by decide +kernel
theorem yc141_9 : block (columnOK true (flip 141) yv44 ws angular141) 9 1 = true := by decide +kernel
theorem yc141_10 : block (columnOK true (flip 141) yv44 ws angular141) 10 1 = true := by decide +kernel
theorem yc141_11 : block (columnOK true (flip 141) yv44 ws angular141) 11 1 = true := by decide +kernel
theorem yc141_12 : block (columnOK true (flip 141) yv44 ws angular141) 12 1 = true := by decide +kernel
theorem yc141_13 : block (columnOK true (flip 141) yv44 ws angular141) 13 1 = true := by decide +kernel
theorem yc141_14 : block (columnOK true (flip 141) yv44 ws angular141) 14 1 = true := by decide +kernel
theorem yc141_15 : block (columnOK true (flip 141) yv44 ws angular141) 15 1 = true := by decide +kernel
theorem yc141_16 : block (columnOK true (flip 141) yv44 ws angular141) 16 1 = true := by decide +kernel
theorem yc141_17 : block (columnOK true (flip 141) yv44 ws angular141) 17 1 = true := by decide +kernel
theorem yc141_18 : block (columnOK true (flip 141) yv44 ws angular141) 18 1 = true := by decide +kernel
theorem yc141_19 : block (columnOK true (flip 141) yv44 ws angular141) 19 1 = true := by decide +kernel
theorem yc141_20 : block (columnOK true (flip 141) yv44 ws angular141) 20 1 = true := by decide +kernel
theorem yc141_21 : block (columnOK true (flip 141) yv44 ws angular141) 21 1 = true := by decide +kernel
theorem yc141_22 : block (columnOK true (flip 141) yv44 ws angular141) 22 1 = true := by decide +kernel
theorem yc141_23 : block (columnOK true (flip 141) yv44 ws angular141) 23 1 = true := by decide +kernel
theorem yc141_24 : block (columnOK true (flip 141) yv44 ws angular141) 24 1 = true := by decide +kernel
theorem yc141_25 : block (columnOK true (flip 141) yv44 ws angular141) 25 1 = true := by decide +kernel
theorem yc141_26 : block (columnOK true (flip 141) yv44 ws angular141) 26 1 = true := by decide +kernel
theorem yc141_27 : block (columnOK true (flip 141) yv44 ws angular141) 27 1 = true := by decide +kernel
theorem yc141_28 : block (columnOK true (flip 141) yv44 ws angular141) 28 1 = true := by decide +kernel
theorem yc141_29 : block (columnOK true (flip 141) yv44 ws angular141) 29 1 = true := by decide +kernel
theorem yc141_30 : block (columnOK true (flip 141) yv44 ws angular141) 30 1 = true := by decide +kernel
theorem yc141_31 : block (columnOK true (flip 141) yv44 ws angular141) 31 1 = true := by decide +kernel
theorem yc141_32 : block (columnOK true (flip 141) yv44 ws angular141) 32 1 = true := by decide +kernel
theorem yc141_33 : block (columnOK true (flip 141) yv44 ws angular141) 33 1 = true := by decide +kernel
theorem yc141_34 : block (columnOK true (flip 141) yv44 ws angular141) 34 1 = true := by decide +kernel
theorem yc141_35 : block (columnOK true (flip 141) yv44 ws angular141) 35 1 = true := by decide +kernel
theorem yc141_36 : block (columnOK true (flip 141) yv44 ws angular141) 36 1 = true := by decide +kernel
theorem yc141_37 : block (columnOK true (flip 141) yv44 ws angular141) 37 1 = true := by decide +kernel
theorem yc141_38 : block (columnOK true (flip 141) yv44 ws angular141) 38 1 = true := by decide +kernel
theorem yc141_39 : block (columnOK true (flip 141) yv44 ws angular141) 39 1 = true := by decide +kernel
theorem yc141_40 : block (columnOK true (flip 141) yv44 ws angular141) 40 1 = true := by decide +kernel
theorem yc141_41 : block (columnOK true (flip 141) yv44 ws angular141) 41 1 = true := by decide +kernel
theorem yc141_42 : block (columnOK true (flip 141) yv44 ws angular141) 42 1 = true := by decide +kernel
theorem yc141_43 : block (columnOK true (flip 141) yv44 ws angular141) 43 1 = true := by decide +kernel
theorem yc141_44 : block (columnOK true (flip 141) yv44 ws angular141) 44 1 = true := by decide +kernel
theorem yc141_45 : block (columnOK true (flip 141) yv44 ws angular141) 45 1 = true := by decide +kernel
theorem yc141_46 : block (columnOK true (flip 141) yv44 ws angular141) 46 1 = true := by decide +kernel
theorem yc141_47 : block (columnOK true (flip 141) yv44 ws angular141) 47 1 = true := by decide +kernel
theorem yc141_48 : block (columnOK true (flip 141) yv44 ws angular141) 48 1 = true := by decide +kernel
theorem yc141_49 : block (columnOK true (flip 141) yv44 ws angular141) 49 1 = true := by decide +kernel
theorem yc141_50 : block (columnOK true (flip 141) yv44 ws angular141) 50 1 = true := by decide +kernel
theorem yc141_51 : block (columnOK true (flip 141) yv44 ws angular141) 51 1 = true := by decide +kernel
theorem yc141_52 : block (columnOK true (flip 141) yv44 ws angular141) 52 1 = true := by decide +kernel
theorem yc141_53 : block (columnOK true (flip 141) yv44 ws angular141) 53 1 = true := by decide +kernel
theorem yc141_54 : block (columnOK true (flip 141) yv44 ws angular141) 54 1 = true := by decide +kernel
theorem yc141_55 : block (columnOK true (flip 141) yv44 ws angular141) 55 1 = true := by decide +kernel
theorem yc141_56 : block (columnOK true (flip 141) yv44 ws angular141) 56 1 = true := by decide +kernel
theorem yc141_57 : block (columnOK true (flip 141) yv44 ws angular141) 57 1 = true := by decide +kernel
theorem yc141_58 : block (columnOK true (flip 141) yv44 ws angular141) 58 1 = true := by decide +kernel
theorem yc141_59 : block (columnOK true (flip 141) yv44 ws angular141) 59 1 = true := by decide +kernel
theorem yc141_60 : block (columnOK true (flip 141) yv44 ws angular141) 60 1 = true := by decide +kernel
theorem yc141 : every (columnOK true (flip 141) yv44 ws angular141) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc141_0 yc141_1 rfl rfl) yc141_2 rfl rfl) yc141_3 rfl rfl) yc141_4 rfl rfl) yc141_5 rfl rfl) yc141_6 rfl rfl) yc141_7 rfl rfl) yc141_8 rfl rfl) yc141_9 rfl rfl) yc141_10 rfl rfl) yc141_11 rfl rfl) yc141_12 rfl rfl) yc141_13 rfl rfl) yc141_14 rfl rfl) yc141_15 rfl rfl) yc141_16 rfl rfl) yc141_17 rfl rfl) yc141_18 rfl rfl) yc141_19 rfl rfl) yc141_20 rfl rfl) yc141_21 rfl rfl) yc141_22 rfl rfl) yc141_23 rfl rfl) yc141_24 rfl rfl) yc141_25 rfl rfl) yc141_26 rfl rfl) yc141_27 rfl rfl) yc141_28 rfl rfl) yc141_29 rfl rfl) yc141_30 rfl rfl) yc141_31 rfl rfl) yc141_32 rfl rfl) yc141_33 rfl rfl) yc141_34 rfl rfl) yc141_35 rfl rfl) yc141_36 rfl rfl) yc141_37 rfl rfl) yc141_38 rfl rfl) yc141_39 rfl rfl) yc141_40 rfl rfl) yc141_41 rfl rfl) yc141_42 rfl rfl) yc141_43 rfl rfl) yc141_44 rfl rfl) yc141_45 rfl rfl) yc141_46 rfl rfl) yc141_47 rfl rfl) yc141_48 rfl rfl) yc141_49 rfl rfl) yc141_50 rfl rfl) yc141_51 rfl rfl) yc141_52 rfl rfl) yc141_53 rfl rfl) yc141_54 rfl rfl) yc141_55 rfl rfl) yc141_56 rfl rfl) yc141_57 rfl rfl) yc141_58 rfl rfl) yc141_59 rfl rfl) yc141_60 rfl rfl)
theorem yl141 : link 1026 true (flip 141) (read b44) yv44 ws angular141 = true :=
  linkFull yt44 yc141 (by decide +kernel)
theorem mid141 : intermediateOK angular141 = true := by decide +kernel
