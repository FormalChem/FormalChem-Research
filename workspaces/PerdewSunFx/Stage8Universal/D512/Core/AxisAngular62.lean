import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a62 : Data := yReal 62
def b62 : Data := yImag 62
theorem yr62_0 : block (angChecks 62 a62 b62) 0 34 = true := angBlock_to_block 62 a62 b62 0 34 (by decide +kernel)
theorem yr62_1 : block (angChecks 62 a62 b62) 34 34 = true := angBlock_to_block 62 a62 b62 34 34 (by decide +kernel)
theorem yr62_2 : block (angChecks 62 a62 b62) 68 34 = true := angBlock_to_block 62 a62 b62 68 34 (by decide +kernel)
theorem yr62_3 : block (angChecks 62 a62 b62) 102 34 = true := angBlock_to_block 62 a62 b62 102 34 (by decide +kernel)
theorem yr62_4 : block (angChecks 62 a62 b62) 136 34 = true := angBlock_to_block 62 a62 b62 136 34 (by decide +kernel)
theorem yr62_5 : block (angChecks 62 a62 b62) 170 34 = true := angBlock_to_block 62 a62 b62 170 34 (by decide +kernel)
theorem yr62_6 : block (angChecks 62 a62 b62) 204 34 = true := angBlock_to_block 62 a62 b62 204 34 (by decide +kernel)
theorem yr62_7 : block (angChecks 62 a62 b62) 238 34 = true := angBlock_to_block 62 a62 b62 238 34 (by decide +kernel)
theorem yr62_8 : block (angChecks 62 a62 b62) 272 34 = true := angBlock_to_block 62 a62 b62 272 34 (by decide +kernel)
theorem yr62_9 : block (angChecks 62 a62 b62) 306 34 = true := angBlock_to_block 62 a62 b62 306 34 (by decide +kernel)
theorem yr62_10 : block (angChecks 62 a62 b62) 340 34 = true := angBlock_to_block 62 a62 b62 340 34 (by decide +kernel)
theorem yr62_11 : block (angChecks 62 a62 b62) 374 34 = true := angBlock_to_block 62 a62 b62 374 34 (by decide +kernel)
theorem yr62_12 : block (angChecks 62 a62 b62) 408 34 = true := angBlock_to_block 62 a62 b62 408 34 (by decide +kernel)
theorem yr62_13 : block (angChecks 62 a62 b62) 442 34 = true := angBlock_to_block 62 a62 b62 442 34 (by decide +kernel)
theorem yr62_14 : block (angChecks 62 a62 b62) 476 34 = true := angBlock_to_block 62 a62 b62 476 34 (by decide +kernel)
theorem yr62_15 : block (angChecks 62 a62 b62) 510 34 = true := angBlock_to_block 62 a62 b62 510 34 (by decide +kernel)
theorem yr62_16 : block (angChecks 62 a62 b62) 544 34 = true := angBlock_to_block 62 a62 b62 544 34 (by decide +kernel)
theorem yr62_17 : block (angChecks 62 a62 b62) 578 34 = true := angBlock_to_block 62 a62 b62 578 34 (by decide +kernel)
theorem yr62_18 : block (angChecks 62 a62 b62) 612 34 = true := angBlock_to_block 62 a62 b62 612 34 (by decide +kernel)
theorem yr62_19 : block (angChecks 62 a62 b62) 646 34 = true := angBlock_to_block 62 a62 b62 646 34 (by decide +kernel)
theorem yr62_20 : block (angChecks 62 a62 b62) 680 34 = true := angBlock_to_block 62 a62 b62 680 34 (by decide +kernel)
theorem yr62_21 : block (angChecks 62 a62 b62) 714 34 = true := angBlock_to_block 62 a62 b62 714 34 (by decide +kernel)
theorem yr62_22 : block (angChecks 62 a62 b62) 748 34 = true := angBlock_to_block 62 a62 b62 748 34 (by decide +kernel)
theorem yr62_23 : block (angChecks 62 a62 b62) 782 34 = true := angBlock_to_block 62 a62 b62 782 34 (by decide +kernel)
theorem yr62_24 : block (angChecks 62 a62 b62) 816 34 = true := angBlock_to_block 62 a62 b62 816 34 (by decide +kernel)
theorem yr62_25 : block (angChecks 62 a62 b62) 850 34 = true := angBlock_to_block 62 a62 b62 850 34 (by decide +kernel)
theorem yr62_26 : block (angChecks 62 a62 b62) 884 34 = true := angBlock_to_block 62 a62 b62 884 34 (by decide +kernel)
theorem yr62_27 : block (angChecks 62 a62 b62) 918 34 = true := angBlock_to_block 62 a62 b62 918 34 (by decide +kernel)
theorem yr62_28 : block (angChecks 62 a62 b62) 952 34 = true := angBlock_to_block 62 a62 b62 952 34 (by decide +kernel)
theorem yr62_29 : block (angChecks 62 a62 b62) 986 34 = true := angBlock_to_block 62 a62 b62 986 34 (by decide +kernel)
theorem yr62_30 : block (angChecks 62 a62 b62) 1020 6 = true := angBlock_to_block 62 a62 b62 1020 6 (by decide +kernel)
theorem yr62 : angularOK (ycell 62) (read a62) (read b62) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr62_0 yr62_1 rfl rfl) yr62_2 rfl rfl) yr62_3 rfl rfl) yr62_4 rfl rfl) yr62_5 rfl rfl) yr62_6 rfl rfl) yr62_7 rfl rfl) yr62_8 rfl rfl) yr62_9 rfl rfl) yr62_10 rfl rfl) yr62_11 rfl rfl) yr62_12 rfl rfl) yr62_13 rfl rfl) yr62_14 rfl rfl) yr62_15 rfl rfl) yr62_16 rfl rfl) yr62_17 rfl rfl) yr62_18 rfl rfl) yr62_19 rfl rfl) yr62_20 rfl rfl) yr62_21 rfl rfl) yr62_22 rfl rfl) yr62_23 rfl rfl) yr62_24 rfl rfl) yr62_25 rfl rfl) yr62_26 rfl rfl) yr62_27 rfl rfl) yr62_28 rfl rfl) yr62_29 rfl rfl) yr62_30 rfl rfl) (by decide +kernel)

def yv62 : PackedRows := yPacked 62
theorem yt62_0 : block (taylorOK (read b62) yv62) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 0 65 (by decide +kernel)
theorem yt62_1 : block (taylorOK (read b62) yv62) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 65 65 (by decide +kernel)
theorem yt62_2 : block (taylorOK (read b62) yv62) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 130 65 (by decide +kernel)
theorem yt62_3 : block (taylorOK (read b62) yv62) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 195 65 (by decide +kernel)
theorem yt62_4 : block (taylorOK (read b62) yv62) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 260 65 (by decide +kernel)
theorem yt62_5 : block (taylorOK (read b62) yv62) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 325 65 (by decide +kernel)
theorem yt62_6 : block (taylorOK (read b62) yv62) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 390 65 (by decide +kernel)
theorem yt62_7 : block (taylorOK (read b62) yv62) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 455 65 (by decide +kernel)
theorem yt62_8 : block (taylorOK (read b62) yv62) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 520 65 (by decide +kernel)
theorem yt62_9 : block (taylorOK (read b62) yv62) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 585 65 (by decide +kernel)
theorem yt62_10 : block (taylorOK (read b62) yv62) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 650 65 (by decide +kernel)
theorem yt62_11 : block (taylorOK (read b62) yv62) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 715 65 (by decide +kernel)
theorem yt62_12 : block (taylorOK (read b62) yv62) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 780 65 (by decide +kernel)
theorem yt62_13 : block (taylorOK (read b62) yv62) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 845 65 (by decide +kernel)
theorem yt62_14 : block (taylorOK (read b62) yv62) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 910 65 (by decide +kernel)
theorem yt62_15 : block (taylorOK (read b62) yv62) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b62 yv62 975 51 (by decide +kernel)
theorem yt62 : every (taylorOK (read b62) yv62) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt62_0 yt62_1 rfl rfl) yt62_2 rfl rfl) yt62_3 rfl rfl) yt62_4 rfl rfl) yt62_5 rfl rfl) yt62_6 rfl rfl) yt62_7 rfl rfl) yt62_8 rfl rfl) yt62_9 rfl rfl) yt62_10 rfl rfl) yt62_11 rfl rfl) yt62_12 rfl rfl) yt62_13 rfl rfl) yt62_14 rfl rfl) yt62_15 rfl rfl)
theorem yc62_0 : block (columnOK true (flip 62) yv62 ws angular62) 0 1 = true := by decide +kernel
theorem yc62_1 : block (columnOK true (flip 62) yv62 ws angular62) 1 1 = true := by decide +kernel
theorem yc62_2 : block (columnOK true (flip 62) yv62 ws angular62) 2 1 = true := by decide +kernel
theorem yc62_3 : block (columnOK true (flip 62) yv62 ws angular62) 3 1 = true := by decide +kernel
theorem yc62_4 : block (columnOK true (flip 62) yv62 ws angular62) 4 1 = true := by decide +kernel
theorem yc62_5 : block (columnOK true (flip 62) yv62 ws angular62) 5 1 = true := by decide +kernel
theorem yc62_6 : block (columnOK true (flip 62) yv62 ws angular62) 6 1 = true := by decide +kernel
theorem yc62_7 : block (columnOK true (flip 62) yv62 ws angular62) 7 1 = true := by decide +kernel
theorem yc62_8 : block (columnOK true (flip 62) yv62 ws angular62) 8 1 = true := by decide +kernel
theorem yc62_9 : block (columnOK true (flip 62) yv62 ws angular62) 9 1 = true := by decide +kernel
theorem yc62_10 : block (columnOK true (flip 62) yv62 ws angular62) 10 1 = true := by decide +kernel
theorem yc62_11 : block (columnOK true (flip 62) yv62 ws angular62) 11 1 = true := by decide +kernel
theorem yc62_12 : block (columnOK true (flip 62) yv62 ws angular62) 12 1 = true := by decide +kernel
theorem yc62_13 : block (columnOK true (flip 62) yv62 ws angular62) 13 1 = true := by decide +kernel
theorem yc62_14 : block (columnOK true (flip 62) yv62 ws angular62) 14 1 = true := by decide +kernel
theorem yc62_15 : block (columnOK true (flip 62) yv62 ws angular62) 15 1 = true := by decide +kernel
theorem yc62_16 : block (columnOK true (flip 62) yv62 ws angular62) 16 1 = true := by decide +kernel
theorem yc62_17 : block (columnOK true (flip 62) yv62 ws angular62) 17 1 = true := by decide +kernel
theorem yc62_18 : block (columnOK true (flip 62) yv62 ws angular62) 18 1 = true := by decide +kernel
theorem yc62_19 : block (columnOK true (flip 62) yv62 ws angular62) 19 1 = true := by decide +kernel
theorem yc62_20 : block (columnOK true (flip 62) yv62 ws angular62) 20 1 = true := by decide +kernel
theorem yc62_21 : block (columnOK true (flip 62) yv62 ws angular62) 21 1 = true := by decide +kernel
theorem yc62_22 : block (columnOK true (flip 62) yv62 ws angular62) 22 1 = true := by decide +kernel
theorem yc62_23 : block (columnOK true (flip 62) yv62 ws angular62) 23 1 = true := by decide +kernel
theorem yc62_24 : block (columnOK true (flip 62) yv62 ws angular62) 24 1 = true := by decide +kernel
theorem yc62_25 : block (columnOK true (flip 62) yv62 ws angular62) 25 1 = true := by decide +kernel
theorem yc62_26 : block (columnOK true (flip 62) yv62 ws angular62) 26 1 = true := by decide +kernel
theorem yc62_27 : block (columnOK true (flip 62) yv62 ws angular62) 27 1 = true := by decide +kernel
theorem yc62_28 : block (columnOK true (flip 62) yv62 ws angular62) 28 1 = true := by decide +kernel
theorem yc62_29 : block (columnOK true (flip 62) yv62 ws angular62) 29 1 = true := by decide +kernel
theorem yc62_30 : block (columnOK true (flip 62) yv62 ws angular62) 30 1 = true := by decide +kernel
theorem yc62_31 : block (columnOK true (flip 62) yv62 ws angular62) 31 1 = true := by decide +kernel
theorem yc62_32 : block (columnOK true (flip 62) yv62 ws angular62) 32 1 = true := by decide +kernel
theorem yc62_33 : block (columnOK true (flip 62) yv62 ws angular62) 33 1 = true := by decide +kernel
theorem yc62_34 : block (columnOK true (flip 62) yv62 ws angular62) 34 1 = true := by decide +kernel
theorem yc62_35 : block (columnOK true (flip 62) yv62 ws angular62) 35 1 = true := by decide +kernel
theorem yc62_36 : block (columnOK true (flip 62) yv62 ws angular62) 36 1 = true := by decide +kernel
theorem yc62_37 : block (columnOK true (flip 62) yv62 ws angular62) 37 1 = true := by decide +kernel
theorem yc62_38 : block (columnOK true (flip 62) yv62 ws angular62) 38 1 = true := by decide +kernel
theorem yc62_39 : block (columnOK true (flip 62) yv62 ws angular62) 39 1 = true := by decide +kernel
theorem yc62_40 : block (columnOK true (flip 62) yv62 ws angular62) 40 1 = true := by decide +kernel
theorem yc62_41 : block (columnOK true (flip 62) yv62 ws angular62) 41 1 = true := by decide +kernel
theorem yc62_42 : block (columnOK true (flip 62) yv62 ws angular62) 42 1 = true := by decide +kernel
theorem yc62_43 : block (columnOK true (flip 62) yv62 ws angular62) 43 1 = true := by decide +kernel
theorem yc62_44 : block (columnOK true (flip 62) yv62 ws angular62) 44 1 = true := by decide +kernel
theorem yc62_45 : block (columnOK true (flip 62) yv62 ws angular62) 45 1 = true := by decide +kernel
theorem yc62_46 : block (columnOK true (flip 62) yv62 ws angular62) 46 1 = true := by decide +kernel
theorem yc62_47 : block (columnOK true (flip 62) yv62 ws angular62) 47 1 = true := by decide +kernel
theorem yc62_48 : block (columnOK true (flip 62) yv62 ws angular62) 48 1 = true := by decide +kernel
theorem yc62_49 : block (columnOK true (flip 62) yv62 ws angular62) 49 1 = true := by decide +kernel
theorem yc62_50 : block (columnOK true (flip 62) yv62 ws angular62) 50 1 = true := by decide +kernel
theorem yc62_51 : block (columnOK true (flip 62) yv62 ws angular62) 51 1 = true := by decide +kernel
theorem yc62_52 : block (columnOK true (flip 62) yv62 ws angular62) 52 1 = true := by decide +kernel
theorem yc62_53 : block (columnOK true (flip 62) yv62 ws angular62) 53 1 = true := by decide +kernel
theorem yc62_54 : block (columnOK true (flip 62) yv62 ws angular62) 54 1 = true := by decide +kernel
theorem yc62_55 : block (columnOK true (flip 62) yv62 ws angular62) 55 1 = true := by decide +kernel
theorem yc62_56 : block (columnOK true (flip 62) yv62 ws angular62) 56 1 = true := by decide +kernel
theorem yc62_57 : block (columnOK true (flip 62) yv62 ws angular62) 57 1 = true := by decide +kernel
theorem yc62_58 : block (columnOK true (flip 62) yv62 ws angular62) 58 1 = true := by decide +kernel
theorem yc62_59 : block (columnOK true (flip 62) yv62 ws angular62) 59 1 = true := by decide +kernel
theorem yc62_60 : block (columnOK true (flip 62) yv62 ws angular62) 60 1 = true := by decide +kernel
theorem yc62 : every (columnOK true (flip 62) yv62 ws angular62) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc62_0 yc62_1 rfl rfl) yc62_2 rfl rfl) yc62_3 rfl rfl) yc62_4 rfl rfl) yc62_5 rfl rfl) yc62_6 rfl rfl) yc62_7 rfl rfl) yc62_8 rfl rfl) yc62_9 rfl rfl) yc62_10 rfl rfl) yc62_11 rfl rfl) yc62_12 rfl rfl) yc62_13 rfl rfl) yc62_14 rfl rfl) yc62_15 rfl rfl) yc62_16 rfl rfl) yc62_17 rfl rfl) yc62_18 rfl rfl) yc62_19 rfl rfl) yc62_20 rfl rfl) yc62_21 rfl rfl) yc62_22 rfl rfl) yc62_23 rfl rfl) yc62_24 rfl rfl) yc62_25 rfl rfl) yc62_26 rfl rfl) yc62_27 rfl rfl) yc62_28 rfl rfl) yc62_29 rfl rfl) yc62_30 rfl rfl) yc62_31 rfl rfl) yc62_32 rfl rfl) yc62_33 rfl rfl) yc62_34 rfl rfl) yc62_35 rfl rfl) yc62_36 rfl rfl) yc62_37 rfl rfl) yc62_38 rfl rfl) yc62_39 rfl rfl) yc62_40 rfl rfl) yc62_41 rfl rfl) yc62_42 rfl rfl) yc62_43 rfl rfl) yc62_44 rfl rfl) yc62_45 rfl rfl) yc62_46 rfl rfl) yc62_47 rfl rfl) yc62_48 rfl rfl) yc62_49 rfl rfl) yc62_50 rfl rfl) yc62_51 rfl rfl) yc62_52 rfl rfl) yc62_53 rfl rfl) yc62_54 rfl rfl) yc62_55 rfl rfl) yc62_56 rfl rfl) yc62_57 rfl rfl) yc62_58 rfl rfl) yc62_59 rfl rfl) yc62_60 rfl rfl)
theorem yl62 : link 1026 true (flip 62) (read b62) yv62 ws angular62 = true :=
  linkFull yt62 yc62 (by decide +kernel)
theorem mid62 : intermediateOK angular62 = true := by decide +kernel
theorem yc159_0 : block (columnOK true (flip 159) yv62 ws angular159) 0 1 = true := by decide +kernel
theorem yc159_1 : block (columnOK true (flip 159) yv62 ws angular159) 1 1 = true := by decide +kernel
theorem yc159_2 : block (columnOK true (flip 159) yv62 ws angular159) 2 1 = true := by decide +kernel
theorem yc159_3 : block (columnOK true (flip 159) yv62 ws angular159) 3 1 = true := by decide +kernel
theorem yc159_4 : block (columnOK true (flip 159) yv62 ws angular159) 4 1 = true := by decide +kernel
theorem yc159_5 : block (columnOK true (flip 159) yv62 ws angular159) 5 1 = true := by decide +kernel
theorem yc159_6 : block (columnOK true (flip 159) yv62 ws angular159) 6 1 = true := by decide +kernel
theorem yc159_7 : block (columnOK true (flip 159) yv62 ws angular159) 7 1 = true := by decide +kernel
theorem yc159_8 : block (columnOK true (flip 159) yv62 ws angular159) 8 1 = true := by decide +kernel
theorem yc159_9 : block (columnOK true (flip 159) yv62 ws angular159) 9 1 = true := by decide +kernel
theorem yc159_10 : block (columnOK true (flip 159) yv62 ws angular159) 10 1 = true := by decide +kernel
theorem yc159_11 : block (columnOK true (flip 159) yv62 ws angular159) 11 1 = true := by decide +kernel
theorem yc159_12 : block (columnOK true (flip 159) yv62 ws angular159) 12 1 = true := by decide +kernel
theorem yc159_13 : block (columnOK true (flip 159) yv62 ws angular159) 13 1 = true := by decide +kernel
theorem yc159_14 : block (columnOK true (flip 159) yv62 ws angular159) 14 1 = true := by decide +kernel
theorem yc159_15 : block (columnOK true (flip 159) yv62 ws angular159) 15 1 = true := by decide +kernel
theorem yc159_16 : block (columnOK true (flip 159) yv62 ws angular159) 16 1 = true := by decide +kernel
theorem yc159_17 : block (columnOK true (flip 159) yv62 ws angular159) 17 1 = true := by decide +kernel
theorem yc159_18 : block (columnOK true (flip 159) yv62 ws angular159) 18 1 = true := by decide +kernel
theorem yc159_19 : block (columnOK true (flip 159) yv62 ws angular159) 19 1 = true := by decide +kernel
theorem yc159_20 : block (columnOK true (flip 159) yv62 ws angular159) 20 1 = true := by decide +kernel
theorem yc159_21 : block (columnOK true (flip 159) yv62 ws angular159) 21 1 = true := by decide +kernel
theorem yc159_22 : block (columnOK true (flip 159) yv62 ws angular159) 22 1 = true := by decide +kernel
theorem yc159_23 : block (columnOK true (flip 159) yv62 ws angular159) 23 1 = true := by decide +kernel
theorem yc159_24 : block (columnOK true (flip 159) yv62 ws angular159) 24 1 = true := by decide +kernel
theorem yc159_25 : block (columnOK true (flip 159) yv62 ws angular159) 25 1 = true := by decide +kernel
theorem yc159_26 : block (columnOK true (flip 159) yv62 ws angular159) 26 1 = true := by decide +kernel
theorem yc159_27 : block (columnOK true (flip 159) yv62 ws angular159) 27 1 = true := by decide +kernel
theorem yc159_28 : block (columnOK true (flip 159) yv62 ws angular159) 28 1 = true := by decide +kernel
theorem yc159_29 : block (columnOK true (flip 159) yv62 ws angular159) 29 1 = true := by decide +kernel
theorem yc159_30 : block (columnOK true (flip 159) yv62 ws angular159) 30 1 = true := by decide +kernel
theorem yc159_31 : block (columnOK true (flip 159) yv62 ws angular159) 31 1 = true := by decide +kernel
theorem yc159_32 : block (columnOK true (flip 159) yv62 ws angular159) 32 1 = true := by decide +kernel
theorem yc159_33 : block (columnOK true (flip 159) yv62 ws angular159) 33 1 = true := by decide +kernel
theorem yc159_34 : block (columnOK true (flip 159) yv62 ws angular159) 34 1 = true := by decide +kernel
theorem yc159_35 : block (columnOK true (flip 159) yv62 ws angular159) 35 1 = true := by decide +kernel
theorem yc159_36 : block (columnOK true (flip 159) yv62 ws angular159) 36 1 = true := by decide +kernel
theorem yc159_37 : block (columnOK true (flip 159) yv62 ws angular159) 37 1 = true := by decide +kernel
theorem yc159_38 : block (columnOK true (flip 159) yv62 ws angular159) 38 1 = true := by decide +kernel
theorem yc159_39 : block (columnOK true (flip 159) yv62 ws angular159) 39 1 = true := by decide +kernel
theorem yc159_40 : block (columnOK true (flip 159) yv62 ws angular159) 40 1 = true := by decide +kernel
theorem yc159_41 : block (columnOK true (flip 159) yv62 ws angular159) 41 1 = true := by decide +kernel
theorem yc159_42 : block (columnOK true (flip 159) yv62 ws angular159) 42 1 = true := by decide +kernel
theorem yc159_43 : block (columnOK true (flip 159) yv62 ws angular159) 43 1 = true := by decide +kernel
theorem yc159_44 : block (columnOK true (flip 159) yv62 ws angular159) 44 1 = true := by decide +kernel
theorem yc159_45 : block (columnOK true (flip 159) yv62 ws angular159) 45 1 = true := by decide +kernel
theorem yc159_46 : block (columnOK true (flip 159) yv62 ws angular159) 46 1 = true := by decide +kernel
theorem yc159_47 : block (columnOK true (flip 159) yv62 ws angular159) 47 1 = true := by decide +kernel
theorem yc159_48 : block (columnOK true (flip 159) yv62 ws angular159) 48 1 = true := by decide +kernel
theorem yc159_49 : block (columnOK true (flip 159) yv62 ws angular159) 49 1 = true := by decide +kernel
theorem yc159_50 : block (columnOK true (flip 159) yv62 ws angular159) 50 1 = true := by decide +kernel
theorem yc159_51 : block (columnOK true (flip 159) yv62 ws angular159) 51 1 = true := by decide +kernel
theorem yc159_52 : block (columnOK true (flip 159) yv62 ws angular159) 52 1 = true := by decide +kernel
theorem yc159_53 : block (columnOK true (flip 159) yv62 ws angular159) 53 1 = true := by decide +kernel
theorem yc159_54 : block (columnOK true (flip 159) yv62 ws angular159) 54 1 = true := by decide +kernel
theorem yc159_55 : block (columnOK true (flip 159) yv62 ws angular159) 55 1 = true := by decide +kernel
theorem yc159_56 : block (columnOK true (flip 159) yv62 ws angular159) 56 1 = true := by decide +kernel
theorem yc159_57 : block (columnOK true (flip 159) yv62 ws angular159) 57 1 = true := by decide +kernel
theorem yc159_58 : block (columnOK true (flip 159) yv62 ws angular159) 58 1 = true := by decide +kernel
theorem yc159_59 : block (columnOK true (flip 159) yv62 ws angular159) 59 1 = true := by decide +kernel
theorem yc159_60 : block (columnOK true (flip 159) yv62 ws angular159) 60 1 = true := by decide +kernel
theorem yc159 : every (columnOK true (flip 159) yv62 ws angular159) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc159_0 yc159_1 rfl rfl) yc159_2 rfl rfl) yc159_3 rfl rfl) yc159_4 rfl rfl) yc159_5 rfl rfl) yc159_6 rfl rfl) yc159_7 rfl rfl) yc159_8 rfl rfl) yc159_9 rfl rfl) yc159_10 rfl rfl) yc159_11 rfl rfl) yc159_12 rfl rfl) yc159_13 rfl rfl) yc159_14 rfl rfl) yc159_15 rfl rfl) yc159_16 rfl rfl) yc159_17 rfl rfl) yc159_18 rfl rfl) yc159_19 rfl rfl) yc159_20 rfl rfl) yc159_21 rfl rfl) yc159_22 rfl rfl) yc159_23 rfl rfl) yc159_24 rfl rfl) yc159_25 rfl rfl) yc159_26 rfl rfl) yc159_27 rfl rfl) yc159_28 rfl rfl) yc159_29 rfl rfl) yc159_30 rfl rfl) yc159_31 rfl rfl) yc159_32 rfl rfl) yc159_33 rfl rfl) yc159_34 rfl rfl) yc159_35 rfl rfl) yc159_36 rfl rfl) yc159_37 rfl rfl) yc159_38 rfl rfl) yc159_39 rfl rfl) yc159_40 rfl rfl) yc159_41 rfl rfl) yc159_42 rfl rfl) yc159_43 rfl rfl) yc159_44 rfl rfl) yc159_45 rfl rfl) yc159_46 rfl rfl) yc159_47 rfl rfl) yc159_48 rfl rfl) yc159_49 rfl rfl) yc159_50 rfl rfl) yc159_51 rfl rfl) yc159_52 rfl rfl) yc159_53 rfl rfl) yc159_54 rfl rfl) yc159_55 rfl rfl) yc159_56 rfl rfl) yc159_57 rfl rfl) yc159_58 rfl rfl) yc159_59 rfl rfl) yc159_60 rfl rfl)
theorem yl159 : link 1026 true (flip 159) (read b62) yv62 ws angular159 = true :=
  linkFull yt62 yc159 (by decide +kernel)
theorem mid159 : intermediateOK angular159 = true := by decide +kernel
