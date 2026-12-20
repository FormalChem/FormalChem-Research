import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a88 : Data := yReal 88
def b88 : Data := yImag 88
theorem yr88_0 : block (angChecks 88 a88 b88) 0 34 = true := angBlock_to_block 88 a88 b88 0 34 (by decide +kernel)
theorem yr88_1 : block (angChecks 88 a88 b88) 34 34 = true := angBlock_to_block 88 a88 b88 34 34 (by decide +kernel)
theorem yr88_2 : block (angChecks 88 a88 b88) 68 34 = true := angBlock_to_block 88 a88 b88 68 34 (by decide +kernel)
theorem yr88_3 : block (angChecks 88 a88 b88) 102 34 = true := angBlock_to_block 88 a88 b88 102 34 (by decide +kernel)
theorem yr88_4 : block (angChecks 88 a88 b88) 136 34 = true := angBlock_to_block 88 a88 b88 136 34 (by decide +kernel)
theorem yr88_5 : block (angChecks 88 a88 b88) 170 34 = true := angBlock_to_block 88 a88 b88 170 34 (by decide +kernel)
theorem yr88_6 : block (angChecks 88 a88 b88) 204 34 = true := angBlock_to_block 88 a88 b88 204 34 (by decide +kernel)
theorem yr88_7 : block (angChecks 88 a88 b88) 238 34 = true := angBlock_to_block 88 a88 b88 238 34 (by decide +kernel)
theorem yr88_8 : block (angChecks 88 a88 b88) 272 34 = true := angBlock_to_block 88 a88 b88 272 34 (by decide +kernel)
theorem yr88_9 : block (angChecks 88 a88 b88) 306 34 = true := angBlock_to_block 88 a88 b88 306 34 (by decide +kernel)
theorem yr88_10 : block (angChecks 88 a88 b88) 340 34 = true := angBlock_to_block 88 a88 b88 340 34 (by decide +kernel)
theorem yr88_11 : block (angChecks 88 a88 b88) 374 34 = true := angBlock_to_block 88 a88 b88 374 34 (by decide +kernel)
theorem yr88_12 : block (angChecks 88 a88 b88) 408 34 = true := angBlock_to_block 88 a88 b88 408 34 (by decide +kernel)
theorem yr88_13 : block (angChecks 88 a88 b88) 442 34 = true := angBlock_to_block 88 a88 b88 442 34 (by decide +kernel)
theorem yr88_14 : block (angChecks 88 a88 b88) 476 34 = true := angBlock_to_block 88 a88 b88 476 34 (by decide +kernel)
theorem yr88_15 : block (angChecks 88 a88 b88) 510 34 = true := angBlock_to_block 88 a88 b88 510 34 (by decide +kernel)
theorem yr88_16 : block (angChecks 88 a88 b88) 544 34 = true := angBlock_to_block 88 a88 b88 544 34 (by decide +kernel)
theorem yr88_17 : block (angChecks 88 a88 b88) 578 34 = true := angBlock_to_block 88 a88 b88 578 34 (by decide +kernel)
theorem yr88_18 : block (angChecks 88 a88 b88) 612 34 = true := angBlock_to_block 88 a88 b88 612 34 (by decide +kernel)
theorem yr88_19 : block (angChecks 88 a88 b88) 646 34 = true := angBlock_to_block 88 a88 b88 646 34 (by decide +kernel)
theorem yr88_20 : block (angChecks 88 a88 b88) 680 34 = true := angBlock_to_block 88 a88 b88 680 34 (by decide +kernel)
theorem yr88_21 : block (angChecks 88 a88 b88) 714 34 = true := angBlock_to_block 88 a88 b88 714 34 (by decide +kernel)
theorem yr88_22 : block (angChecks 88 a88 b88) 748 34 = true := angBlock_to_block 88 a88 b88 748 34 (by decide +kernel)
theorem yr88_23 : block (angChecks 88 a88 b88) 782 34 = true := angBlock_to_block 88 a88 b88 782 34 (by decide +kernel)
theorem yr88_24 : block (angChecks 88 a88 b88) 816 34 = true := angBlock_to_block 88 a88 b88 816 34 (by decide +kernel)
theorem yr88_25 : block (angChecks 88 a88 b88) 850 34 = true := angBlock_to_block 88 a88 b88 850 34 (by decide +kernel)
theorem yr88_26 : block (angChecks 88 a88 b88) 884 34 = true := angBlock_to_block 88 a88 b88 884 34 (by decide +kernel)
theorem yr88_27 : block (angChecks 88 a88 b88) 918 34 = true := angBlock_to_block 88 a88 b88 918 34 (by decide +kernel)
theorem yr88_28 : block (angChecks 88 a88 b88) 952 34 = true := angBlock_to_block 88 a88 b88 952 34 (by decide +kernel)
theorem yr88_29 : block (angChecks 88 a88 b88) 986 34 = true := angBlock_to_block 88 a88 b88 986 34 (by decide +kernel)
theorem yr88_30 : block (angChecks 88 a88 b88) 1020 6 = true := angBlock_to_block 88 a88 b88 1020 6 (by decide +kernel)
theorem yr88 : angularOK (ycell 88) (read a88) (read b88) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr88_0 yr88_1 rfl rfl) yr88_2 rfl rfl) yr88_3 rfl rfl) yr88_4 rfl rfl) yr88_5 rfl rfl) yr88_6 rfl rfl) yr88_7 rfl rfl) yr88_8 rfl rfl) yr88_9 rfl rfl) yr88_10 rfl rfl) yr88_11 rfl rfl) yr88_12 rfl rfl) yr88_13 rfl rfl) yr88_14 rfl rfl) yr88_15 rfl rfl) yr88_16 rfl rfl) yr88_17 rfl rfl) yr88_18 rfl rfl) yr88_19 rfl rfl) yr88_20 rfl rfl) yr88_21 rfl rfl) yr88_22 rfl rfl) yr88_23 rfl rfl) yr88_24 rfl rfl) yr88_25 rfl rfl) yr88_26 rfl rfl) yr88_27 rfl rfl) yr88_28 rfl rfl) yr88_29 rfl rfl) yr88_30 rfl rfl) (by decide +kernel)

def yv88 : PackedRows := yPacked 88
theorem yt88_0 : block (taylorOK (read b88) yv88) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 0 65 (by decide +kernel)
theorem yt88_1 : block (taylorOK (read b88) yv88) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 65 65 (by decide +kernel)
theorem yt88_2 : block (taylorOK (read b88) yv88) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 130 65 (by decide +kernel)
theorem yt88_3 : block (taylorOK (read b88) yv88) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 195 65 (by decide +kernel)
theorem yt88_4 : block (taylorOK (read b88) yv88) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 260 65 (by decide +kernel)
theorem yt88_5 : block (taylorOK (read b88) yv88) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 325 65 (by decide +kernel)
theorem yt88_6 : block (taylorOK (read b88) yv88) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 390 65 (by decide +kernel)
theorem yt88_7 : block (taylorOK (read b88) yv88) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 455 65 (by decide +kernel)
theorem yt88_8 : block (taylorOK (read b88) yv88) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 520 65 (by decide +kernel)
theorem yt88_9 : block (taylorOK (read b88) yv88) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 585 65 (by decide +kernel)
theorem yt88_10 : block (taylorOK (read b88) yv88) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 650 65 (by decide +kernel)
theorem yt88_11 : block (taylorOK (read b88) yv88) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 715 65 (by decide +kernel)
theorem yt88_12 : block (taylorOK (read b88) yv88) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 780 65 (by decide +kernel)
theorem yt88_13 : block (taylorOK (read b88) yv88) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 845 65 (by decide +kernel)
theorem yt88_14 : block (taylorOK (read b88) yv88) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 910 65 (by decide +kernel)
theorem yt88_15 : block (taylorOK (read b88) yv88) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b88 yv88 975 51 (by decide +kernel)
theorem yt88 : every (taylorOK (read b88) yv88) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt88_0 yt88_1 rfl rfl) yt88_2 rfl rfl) yt88_3 rfl rfl) yt88_4 rfl rfl) yt88_5 rfl rfl) yt88_6 rfl rfl) yt88_7 rfl rfl) yt88_8 rfl rfl) yt88_9 rfl rfl) yt88_10 rfl rfl) yt88_11 rfl rfl) yt88_12 rfl rfl) yt88_13 rfl rfl) yt88_14 rfl rfl) yt88_15 rfl rfl)
theorem yc88_0 : block (columnOK true (flip 88) yv88 ws angular88) 0 1 = true := by decide +kernel
theorem yc88_1 : block (columnOK true (flip 88) yv88 ws angular88) 1 1 = true := by decide +kernel
theorem yc88_2 : block (columnOK true (flip 88) yv88 ws angular88) 2 1 = true := by decide +kernel
theorem yc88_3 : block (columnOK true (flip 88) yv88 ws angular88) 3 1 = true := by decide +kernel
theorem yc88_4 : block (columnOK true (flip 88) yv88 ws angular88) 4 1 = true := by decide +kernel
theorem yc88_5 : block (columnOK true (flip 88) yv88 ws angular88) 5 1 = true := by decide +kernel
theorem yc88_6 : block (columnOK true (flip 88) yv88 ws angular88) 6 1 = true := by decide +kernel
theorem yc88_7 : block (columnOK true (flip 88) yv88 ws angular88) 7 1 = true := by decide +kernel
theorem yc88_8 : block (columnOK true (flip 88) yv88 ws angular88) 8 1 = true := by decide +kernel
theorem yc88_9 : block (columnOK true (flip 88) yv88 ws angular88) 9 1 = true := by decide +kernel
theorem yc88_10 : block (columnOK true (flip 88) yv88 ws angular88) 10 1 = true := by decide +kernel
theorem yc88_11 : block (columnOK true (flip 88) yv88 ws angular88) 11 1 = true := by decide +kernel
theorem yc88_12 : block (columnOK true (flip 88) yv88 ws angular88) 12 1 = true := by decide +kernel
theorem yc88_13 : block (columnOK true (flip 88) yv88 ws angular88) 13 1 = true := by decide +kernel
theorem yc88_14 : block (columnOK true (flip 88) yv88 ws angular88) 14 1 = true := by decide +kernel
theorem yc88_15 : block (columnOK true (flip 88) yv88 ws angular88) 15 1 = true := by decide +kernel
theorem yc88_16 : block (columnOK true (flip 88) yv88 ws angular88) 16 1 = true := by decide +kernel
theorem yc88_17 : block (columnOK true (flip 88) yv88 ws angular88) 17 1 = true := by decide +kernel
theorem yc88_18 : block (columnOK true (flip 88) yv88 ws angular88) 18 1 = true := by decide +kernel
theorem yc88_19 : block (columnOK true (flip 88) yv88 ws angular88) 19 1 = true := by decide +kernel
theorem yc88_20 : block (columnOK true (flip 88) yv88 ws angular88) 20 1 = true := by decide +kernel
theorem yc88_21 : block (columnOK true (flip 88) yv88 ws angular88) 21 1 = true := by decide +kernel
theorem yc88_22 : block (columnOK true (flip 88) yv88 ws angular88) 22 1 = true := by decide +kernel
theorem yc88_23 : block (columnOK true (flip 88) yv88 ws angular88) 23 1 = true := by decide +kernel
theorem yc88_24 : block (columnOK true (flip 88) yv88 ws angular88) 24 1 = true := by decide +kernel
theorem yc88_25 : block (columnOK true (flip 88) yv88 ws angular88) 25 1 = true := by decide +kernel
theorem yc88_26 : block (columnOK true (flip 88) yv88 ws angular88) 26 1 = true := by decide +kernel
theorem yc88_27 : block (columnOK true (flip 88) yv88 ws angular88) 27 1 = true := by decide +kernel
theorem yc88_28 : block (columnOK true (flip 88) yv88 ws angular88) 28 1 = true := by decide +kernel
theorem yc88_29 : block (columnOK true (flip 88) yv88 ws angular88) 29 1 = true := by decide +kernel
theorem yc88_30 : block (columnOK true (flip 88) yv88 ws angular88) 30 1 = true := by decide +kernel
theorem yc88_31 : block (columnOK true (flip 88) yv88 ws angular88) 31 1 = true := by decide +kernel
theorem yc88_32 : block (columnOK true (flip 88) yv88 ws angular88) 32 1 = true := by decide +kernel
theorem yc88_33 : block (columnOK true (flip 88) yv88 ws angular88) 33 1 = true := by decide +kernel
theorem yc88_34 : block (columnOK true (flip 88) yv88 ws angular88) 34 1 = true := by decide +kernel
theorem yc88_35 : block (columnOK true (flip 88) yv88 ws angular88) 35 1 = true := by decide +kernel
theorem yc88_36 : block (columnOK true (flip 88) yv88 ws angular88) 36 1 = true := by decide +kernel
theorem yc88_37 : block (columnOK true (flip 88) yv88 ws angular88) 37 1 = true := by decide +kernel
theorem yc88_38 : block (columnOK true (flip 88) yv88 ws angular88) 38 1 = true := by decide +kernel
theorem yc88_39 : block (columnOK true (flip 88) yv88 ws angular88) 39 1 = true := by decide +kernel
theorem yc88_40 : block (columnOK true (flip 88) yv88 ws angular88) 40 1 = true := by decide +kernel
theorem yc88_41 : block (columnOK true (flip 88) yv88 ws angular88) 41 1 = true := by decide +kernel
theorem yc88_42 : block (columnOK true (flip 88) yv88 ws angular88) 42 1 = true := by decide +kernel
theorem yc88_43 : block (columnOK true (flip 88) yv88 ws angular88) 43 1 = true := by decide +kernel
theorem yc88_44 : block (columnOK true (flip 88) yv88 ws angular88) 44 1 = true := by decide +kernel
theorem yc88_45 : block (columnOK true (flip 88) yv88 ws angular88) 45 1 = true := by decide +kernel
theorem yc88_46 : block (columnOK true (flip 88) yv88 ws angular88) 46 1 = true := by decide +kernel
theorem yc88_47 : block (columnOK true (flip 88) yv88 ws angular88) 47 1 = true := by decide +kernel
theorem yc88_48 : block (columnOK true (flip 88) yv88 ws angular88) 48 1 = true := by decide +kernel
theorem yc88_49 : block (columnOK true (flip 88) yv88 ws angular88) 49 1 = true := by decide +kernel
theorem yc88_50 : block (columnOK true (flip 88) yv88 ws angular88) 50 1 = true := by decide +kernel
theorem yc88_51 : block (columnOK true (flip 88) yv88 ws angular88) 51 1 = true := by decide +kernel
theorem yc88_52 : block (columnOK true (flip 88) yv88 ws angular88) 52 1 = true := by decide +kernel
theorem yc88_53 : block (columnOK true (flip 88) yv88 ws angular88) 53 1 = true := by decide +kernel
theorem yc88_54 : block (columnOK true (flip 88) yv88 ws angular88) 54 1 = true := by decide +kernel
theorem yc88_55 : block (columnOK true (flip 88) yv88 ws angular88) 55 1 = true := by decide +kernel
theorem yc88_56 : block (columnOK true (flip 88) yv88 ws angular88) 56 1 = true := by decide +kernel
theorem yc88_57 : block (columnOK true (flip 88) yv88 ws angular88) 57 1 = true := by decide +kernel
theorem yc88_58 : block (columnOK true (flip 88) yv88 ws angular88) 58 1 = true := by decide +kernel
theorem yc88_59 : block (columnOK true (flip 88) yv88 ws angular88) 59 1 = true := by decide +kernel
theorem yc88_60 : block (columnOK true (flip 88) yv88 ws angular88) 60 1 = true := by decide +kernel
theorem yc88 : every (columnOK true (flip 88) yv88 ws angular88) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc88_0 yc88_1 rfl rfl) yc88_2 rfl rfl) yc88_3 rfl rfl) yc88_4 rfl rfl) yc88_5 rfl rfl) yc88_6 rfl rfl) yc88_7 rfl rfl) yc88_8 rfl rfl) yc88_9 rfl rfl) yc88_10 rfl rfl) yc88_11 rfl rfl) yc88_12 rfl rfl) yc88_13 rfl rfl) yc88_14 rfl rfl) yc88_15 rfl rfl) yc88_16 rfl rfl) yc88_17 rfl rfl) yc88_18 rfl rfl) yc88_19 rfl rfl) yc88_20 rfl rfl) yc88_21 rfl rfl) yc88_22 rfl rfl) yc88_23 rfl rfl) yc88_24 rfl rfl) yc88_25 rfl rfl) yc88_26 rfl rfl) yc88_27 rfl rfl) yc88_28 rfl rfl) yc88_29 rfl rfl) yc88_30 rfl rfl) yc88_31 rfl rfl) yc88_32 rfl rfl) yc88_33 rfl rfl) yc88_34 rfl rfl) yc88_35 rfl rfl) yc88_36 rfl rfl) yc88_37 rfl rfl) yc88_38 rfl rfl) yc88_39 rfl rfl) yc88_40 rfl rfl) yc88_41 rfl rfl) yc88_42 rfl rfl) yc88_43 rfl rfl) yc88_44 rfl rfl) yc88_45 rfl rfl) yc88_46 rfl rfl) yc88_47 rfl rfl) yc88_48 rfl rfl) yc88_49 rfl rfl) yc88_50 rfl rfl) yc88_51 rfl rfl) yc88_52 rfl rfl) yc88_53 rfl rfl) yc88_54 rfl rfl) yc88_55 rfl rfl) yc88_56 rfl rfl) yc88_57 rfl rfl) yc88_58 rfl rfl) yc88_59 rfl rfl) yc88_60 rfl rfl)
theorem yl88 : link 1026 true (flip 88) (read b88) yv88 ws angular88 = true :=
  linkFull yt88 yc88 (by decide +kernel)
theorem mid88 : intermediateOK angular88 = true := by decide +kernel
theorem yc185_0 : block (columnOK true (flip 185) yv88 ws angular185) 0 1 = true := by decide +kernel
theorem yc185_1 : block (columnOK true (flip 185) yv88 ws angular185) 1 1 = true := by decide +kernel
theorem yc185_2 : block (columnOK true (flip 185) yv88 ws angular185) 2 1 = true := by decide +kernel
theorem yc185_3 : block (columnOK true (flip 185) yv88 ws angular185) 3 1 = true := by decide +kernel
theorem yc185_4 : block (columnOK true (flip 185) yv88 ws angular185) 4 1 = true := by decide +kernel
theorem yc185_5 : block (columnOK true (flip 185) yv88 ws angular185) 5 1 = true := by decide +kernel
theorem yc185_6 : block (columnOK true (flip 185) yv88 ws angular185) 6 1 = true := by decide +kernel
theorem yc185_7 : block (columnOK true (flip 185) yv88 ws angular185) 7 1 = true := by decide +kernel
theorem yc185_8 : block (columnOK true (flip 185) yv88 ws angular185) 8 1 = true := by decide +kernel
theorem yc185_9 : block (columnOK true (flip 185) yv88 ws angular185) 9 1 = true := by decide +kernel
theorem yc185_10 : block (columnOK true (flip 185) yv88 ws angular185) 10 1 = true := by decide +kernel
theorem yc185_11 : block (columnOK true (flip 185) yv88 ws angular185) 11 1 = true := by decide +kernel
theorem yc185_12 : block (columnOK true (flip 185) yv88 ws angular185) 12 1 = true := by decide +kernel
theorem yc185_13 : block (columnOK true (flip 185) yv88 ws angular185) 13 1 = true := by decide +kernel
theorem yc185_14 : block (columnOK true (flip 185) yv88 ws angular185) 14 1 = true := by decide +kernel
theorem yc185_15 : block (columnOK true (flip 185) yv88 ws angular185) 15 1 = true := by decide +kernel
theorem yc185_16 : block (columnOK true (flip 185) yv88 ws angular185) 16 1 = true := by decide +kernel
theorem yc185_17 : block (columnOK true (flip 185) yv88 ws angular185) 17 1 = true := by decide +kernel
theorem yc185_18 : block (columnOK true (flip 185) yv88 ws angular185) 18 1 = true := by decide +kernel
theorem yc185_19 : block (columnOK true (flip 185) yv88 ws angular185) 19 1 = true := by decide +kernel
theorem yc185_20 : block (columnOK true (flip 185) yv88 ws angular185) 20 1 = true := by decide +kernel
theorem yc185_21 : block (columnOK true (flip 185) yv88 ws angular185) 21 1 = true := by decide +kernel
theorem yc185_22 : block (columnOK true (flip 185) yv88 ws angular185) 22 1 = true := by decide +kernel
theorem yc185_23 : block (columnOK true (flip 185) yv88 ws angular185) 23 1 = true := by decide +kernel
theorem yc185_24 : block (columnOK true (flip 185) yv88 ws angular185) 24 1 = true := by decide +kernel
theorem yc185_25 : block (columnOK true (flip 185) yv88 ws angular185) 25 1 = true := by decide +kernel
theorem yc185_26 : block (columnOK true (flip 185) yv88 ws angular185) 26 1 = true := by decide +kernel
theorem yc185_27 : block (columnOK true (flip 185) yv88 ws angular185) 27 1 = true := by decide +kernel
theorem yc185_28 : block (columnOK true (flip 185) yv88 ws angular185) 28 1 = true := by decide +kernel
theorem yc185_29 : block (columnOK true (flip 185) yv88 ws angular185) 29 1 = true := by decide +kernel
theorem yc185_30 : block (columnOK true (flip 185) yv88 ws angular185) 30 1 = true := by decide +kernel
theorem yc185_31 : block (columnOK true (flip 185) yv88 ws angular185) 31 1 = true := by decide +kernel
theorem yc185_32 : block (columnOK true (flip 185) yv88 ws angular185) 32 1 = true := by decide +kernel
theorem yc185_33 : block (columnOK true (flip 185) yv88 ws angular185) 33 1 = true := by decide +kernel
theorem yc185_34 : block (columnOK true (flip 185) yv88 ws angular185) 34 1 = true := by decide +kernel
theorem yc185_35 : block (columnOK true (flip 185) yv88 ws angular185) 35 1 = true := by decide +kernel
theorem yc185_36 : block (columnOK true (flip 185) yv88 ws angular185) 36 1 = true := by decide +kernel
theorem yc185_37 : block (columnOK true (flip 185) yv88 ws angular185) 37 1 = true := by decide +kernel
theorem yc185_38 : block (columnOK true (flip 185) yv88 ws angular185) 38 1 = true := by decide +kernel
theorem yc185_39 : block (columnOK true (flip 185) yv88 ws angular185) 39 1 = true := by decide +kernel
theorem yc185_40 : block (columnOK true (flip 185) yv88 ws angular185) 40 1 = true := by decide +kernel
theorem yc185_41 : block (columnOK true (flip 185) yv88 ws angular185) 41 1 = true := by decide +kernel
theorem yc185_42 : block (columnOK true (flip 185) yv88 ws angular185) 42 1 = true := by decide +kernel
theorem yc185_43 : block (columnOK true (flip 185) yv88 ws angular185) 43 1 = true := by decide +kernel
theorem yc185_44 : block (columnOK true (flip 185) yv88 ws angular185) 44 1 = true := by decide +kernel
theorem yc185_45 : block (columnOK true (flip 185) yv88 ws angular185) 45 1 = true := by decide +kernel
theorem yc185_46 : block (columnOK true (flip 185) yv88 ws angular185) 46 1 = true := by decide +kernel
theorem yc185_47 : block (columnOK true (flip 185) yv88 ws angular185) 47 1 = true := by decide +kernel
theorem yc185_48 : block (columnOK true (flip 185) yv88 ws angular185) 48 1 = true := by decide +kernel
theorem yc185_49 : block (columnOK true (flip 185) yv88 ws angular185) 49 1 = true := by decide +kernel
theorem yc185_50 : block (columnOK true (flip 185) yv88 ws angular185) 50 1 = true := by decide +kernel
theorem yc185_51 : block (columnOK true (flip 185) yv88 ws angular185) 51 1 = true := by decide +kernel
theorem yc185_52 : block (columnOK true (flip 185) yv88 ws angular185) 52 1 = true := by decide +kernel
theorem yc185_53 : block (columnOK true (flip 185) yv88 ws angular185) 53 1 = true := by decide +kernel
theorem yc185_54 : block (columnOK true (flip 185) yv88 ws angular185) 54 1 = true := by decide +kernel
theorem yc185_55 : block (columnOK true (flip 185) yv88 ws angular185) 55 1 = true := by decide +kernel
theorem yc185_56 : block (columnOK true (flip 185) yv88 ws angular185) 56 1 = true := by decide +kernel
theorem yc185_57 : block (columnOK true (flip 185) yv88 ws angular185) 57 1 = true := by decide +kernel
theorem yc185_58 : block (columnOK true (flip 185) yv88 ws angular185) 58 1 = true := by decide +kernel
theorem yc185_59 : block (columnOK true (flip 185) yv88 ws angular185) 59 1 = true := by decide +kernel
theorem yc185_60 : block (columnOK true (flip 185) yv88 ws angular185) 60 1 = true := by decide +kernel
theorem yc185 : every (columnOK true (flip 185) yv88 ws angular185) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc185_0 yc185_1 rfl rfl) yc185_2 rfl rfl) yc185_3 rfl rfl) yc185_4 rfl rfl) yc185_5 rfl rfl) yc185_6 rfl rfl) yc185_7 rfl rfl) yc185_8 rfl rfl) yc185_9 rfl rfl) yc185_10 rfl rfl) yc185_11 rfl rfl) yc185_12 rfl rfl) yc185_13 rfl rfl) yc185_14 rfl rfl) yc185_15 rfl rfl) yc185_16 rfl rfl) yc185_17 rfl rfl) yc185_18 rfl rfl) yc185_19 rfl rfl) yc185_20 rfl rfl) yc185_21 rfl rfl) yc185_22 rfl rfl) yc185_23 rfl rfl) yc185_24 rfl rfl) yc185_25 rfl rfl) yc185_26 rfl rfl) yc185_27 rfl rfl) yc185_28 rfl rfl) yc185_29 rfl rfl) yc185_30 rfl rfl) yc185_31 rfl rfl) yc185_32 rfl rfl) yc185_33 rfl rfl) yc185_34 rfl rfl) yc185_35 rfl rfl) yc185_36 rfl rfl) yc185_37 rfl rfl) yc185_38 rfl rfl) yc185_39 rfl rfl) yc185_40 rfl rfl) yc185_41 rfl rfl) yc185_42 rfl rfl) yc185_43 rfl rfl) yc185_44 rfl rfl) yc185_45 rfl rfl) yc185_46 rfl rfl) yc185_47 rfl rfl) yc185_48 rfl rfl) yc185_49 rfl rfl) yc185_50 rfl rfl) yc185_51 rfl rfl) yc185_52 rfl rfl) yc185_53 rfl rfl) yc185_54 rfl rfl) yc185_55 rfl rfl) yc185_56 rfl rfl) yc185_57 rfl rfl) yc185_58 rfl rfl) yc185_59 rfl rfl) yc185_60 rfl rfl)
theorem yl185 : link 1026 true (flip 185) (read b88) yv88 ws angular185 = true :=
  linkFull yt88 yc185 (by decide +kernel)
theorem mid185 : intermediateOK angular185 = true := by decide +kernel
