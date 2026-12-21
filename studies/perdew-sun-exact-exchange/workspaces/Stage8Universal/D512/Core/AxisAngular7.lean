import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a7 : Data := yReal 7
def b7 : Data := yImag 7
theorem yr7_0 : block (angChecks 7 a7 b7) 0 34 = true := angBlock_to_block 7 a7 b7 0 34 (by decide +kernel)
theorem yr7_1 : block (angChecks 7 a7 b7) 34 34 = true := angBlock_to_block 7 a7 b7 34 34 (by decide +kernel)
theorem yr7_2 : block (angChecks 7 a7 b7) 68 34 = true := angBlock_to_block 7 a7 b7 68 34 (by decide +kernel)
theorem yr7_3 : block (angChecks 7 a7 b7) 102 34 = true := angBlock_to_block 7 a7 b7 102 34 (by decide +kernel)
theorem yr7_4 : block (angChecks 7 a7 b7) 136 34 = true := angBlock_to_block 7 a7 b7 136 34 (by decide +kernel)
theorem yr7_5 : block (angChecks 7 a7 b7) 170 34 = true := angBlock_to_block 7 a7 b7 170 34 (by decide +kernel)
theorem yr7_6 : block (angChecks 7 a7 b7) 204 34 = true := angBlock_to_block 7 a7 b7 204 34 (by decide +kernel)
theorem yr7_7 : block (angChecks 7 a7 b7) 238 34 = true := angBlock_to_block 7 a7 b7 238 34 (by decide +kernel)
theorem yr7_8 : block (angChecks 7 a7 b7) 272 34 = true := angBlock_to_block 7 a7 b7 272 34 (by decide +kernel)
theorem yr7_9 : block (angChecks 7 a7 b7) 306 34 = true := angBlock_to_block 7 a7 b7 306 34 (by decide +kernel)
theorem yr7_10 : block (angChecks 7 a7 b7) 340 34 = true := angBlock_to_block 7 a7 b7 340 34 (by decide +kernel)
theorem yr7_11 : block (angChecks 7 a7 b7) 374 34 = true := angBlock_to_block 7 a7 b7 374 34 (by decide +kernel)
theorem yr7_12 : block (angChecks 7 a7 b7) 408 34 = true := angBlock_to_block 7 a7 b7 408 34 (by decide +kernel)
theorem yr7_13 : block (angChecks 7 a7 b7) 442 34 = true := angBlock_to_block 7 a7 b7 442 34 (by decide +kernel)
theorem yr7_14 : block (angChecks 7 a7 b7) 476 34 = true := angBlock_to_block 7 a7 b7 476 34 (by decide +kernel)
theorem yr7_15 : block (angChecks 7 a7 b7) 510 34 = true := angBlock_to_block 7 a7 b7 510 34 (by decide +kernel)
theorem yr7_16 : block (angChecks 7 a7 b7) 544 34 = true := angBlock_to_block 7 a7 b7 544 34 (by decide +kernel)
theorem yr7_17 : block (angChecks 7 a7 b7) 578 34 = true := angBlock_to_block 7 a7 b7 578 34 (by decide +kernel)
theorem yr7_18 : block (angChecks 7 a7 b7) 612 34 = true := angBlock_to_block 7 a7 b7 612 34 (by decide +kernel)
theorem yr7_19 : block (angChecks 7 a7 b7) 646 34 = true := angBlock_to_block 7 a7 b7 646 34 (by decide +kernel)
theorem yr7_20 : block (angChecks 7 a7 b7) 680 34 = true := angBlock_to_block 7 a7 b7 680 34 (by decide +kernel)
theorem yr7_21 : block (angChecks 7 a7 b7) 714 34 = true := angBlock_to_block 7 a7 b7 714 34 (by decide +kernel)
theorem yr7_22 : block (angChecks 7 a7 b7) 748 34 = true := angBlock_to_block 7 a7 b7 748 34 (by decide +kernel)
theorem yr7_23 : block (angChecks 7 a7 b7) 782 34 = true := angBlock_to_block 7 a7 b7 782 34 (by decide +kernel)
theorem yr7_24 : block (angChecks 7 a7 b7) 816 34 = true := angBlock_to_block 7 a7 b7 816 34 (by decide +kernel)
theorem yr7_25 : block (angChecks 7 a7 b7) 850 34 = true := angBlock_to_block 7 a7 b7 850 34 (by decide +kernel)
theorem yr7_26 : block (angChecks 7 a7 b7) 884 34 = true := angBlock_to_block 7 a7 b7 884 34 (by decide +kernel)
theorem yr7_27 : block (angChecks 7 a7 b7) 918 34 = true := angBlock_to_block 7 a7 b7 918 34 (by decide +kernel)
theorem yr7_28 : block (angChecks 7 a7 b7) 952 34 = true := angBlock_to_block 7 a7 b7 952 34 (by decide +kernel)
theorem yr7_29 : block (angChecks 7 a7 b7) 986 34 = true := angBlock_to_block 7 a7 b7 986 34 (by decide +kernel)
theorem yr7_30 : block (angChecks 7 a7 b7) 1020 6 = true := angBlock_to_block 7 a7 b7 1020 6 (by decide +kernel)
theorem yr7 : angularOK (ycell 7) (read a7) (read b7) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr7_0 yr7_1 rfl rfl) yr7_2 rfl rfl) yr7_3 rfl rfl) yr7_4 rfl rfl) yr7_5 rfl rfl) yr7_6 rfl rfl) yr7_7 rfl rfl) yr7_8 rfl rfl) yr7_9 rfl rfl) yr7_10 rfl rfl) yr7_11 rfl rfl) yr7_12 rfl rfl) yr7_13 rfl rfl) yr7_14 rfl rfl) yr7_15 rfl rfl) yr7_16 rfl rfl) yr7_17 rfl rfl) yr7_18 rfl rfl) yr7_19 rfl rfl) yr7_20 rfl rfl) yr7_21 rfl rfl) yr7_22 rfl rfl) yr7_23 rfl rfl) yr7_24 rfl rfl) yr7_25 rfl rfl) yr7_26 rfl rfl) yr7_27 rfl rfl) yr7_28 rfl rfl) yr7_29 rfl rfl) yr7_30 rfl rfl) (by decide +kernel)

def yv7 : PackedRows := yPacked 7
theorem yt7_0 : block (taylorOK (read b7) yv7) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 0 65 (by decide +kernel)
theorem yt7_1 : block (taylorOK (read b7) yv7) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 65 65 (by decide +kernel)
theorem yt7_2 : block (taylorOK (read b7) yv7) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 130 65 (by decide +kernel)
theorem yt7_3 : block (taylorOK (read b7) yv7) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 195 65 (by decide +kernel)
theorem yt7_4 : block (taylorOK (read b7) yv7) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 260 65 (by decide +kernel)
theorem yt7_5 : block (taylorOK (read b7) yv7) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 325 65 (by decide +kernel)
theorem yt7_6 : block (taylorOK (read b7) yv7) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 390 65 (by decide +kernel)
theorem yt7_7 : block (taylorOK (read b7) yv7) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 455 65 (by decide +kernel)
theorem yt7_8 : block (taylorOK (read b7) yv7) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 520 65 (by decide +kernel)
theorem yt7_9 : block (taylorOK (read b7) yv7) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 585 65 (by decide +kernel)
theorem yt7_10 : block (taylorOK (read b7) yv7) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 650 65 (by decide +kernel)
theorem yt7_11 : block (taylorOK (read b7) yv7) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 715 65 (by decide +kernel)
theorem yt7_12 : block (taylorOK (read b7) yv7) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 780 65 (by decide +kernel)
theorem yt7_13 : block (taylorOK (read b7) yv7) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 845 65 (by decide +kernel)
theorem yt7_14 : block (taylorOK (read b7) yv7) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 910 65 (by decide +kernel)
theorem yt7_15 : block (taylorOK (read b7) yv7) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b7 yv7 975 51 (by decide +kernel)
theorem yt7 : every (taylorOK (read b7) yv7) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt7_0 yt7_1 rfl rfl) yt7_2 rfl rfl) yt7_3 rfl rfl) yt7_4 rfl rfl) yt7_5 rfl rfl) yt7_6 rfl rfl) yt7_7 rfl rfl) yt7_8 rfl rfl) yt7_9 rfl rfl) yt7_10 rfl rfl) yt7_11 rfl rfl) yt7_12 rfl rfl) yt7_13 rfl rfl) yt7_14 rfl rfl) yt7_15 rfl rfl)
theorem yc7_0 : block (columnOK true (flip 7) yv7 ws angular7) 0 1 = true := by decide +kernel
theorem yc7_1 : block (columnOK true (flip 7) yv7 ws angular7) 1 1 = true := by decide +kernel
theorem yc7_2 : block (columnOK true (flip 7) yv7 ws angular7) 2 1 = true := by decide +kernel
theorem yc7_3 : block (columnOK true (flip 7) yv7 ws angular7) 3 1 = true := by decide +kernel
theorem yc7_4 : block (columnOK true (flip 7) yv7 ws angular7) 4 1 = true := by decide +kernel
theorem yc7_5 : block (columnOK true (flip 7) yv7 ws angular7) 5 1 = true := by decide +kernel
theorem yc7_6 : block (columnOK true (flip 7) yv7 ws angular7) 6 1 = true := by decide +kernel
theorem yc7_7 : block (columnOK true (flip 7) yv7 ws angular7) 7 1 = true := by decide +kernel
theorem yc7_8 : block (columnOK true (flip 7) yv7 ws angular7) 8 1 = true := by decide +kernel
theorem yc7_9 : block (columnOK true (flip 7) yv7 ws angular7) 9 1 = true := by decide +kernel
theorem yc7_10 : block (columnOK true (flip 7) yv7 ws angular7) 10 1 = true := by decide +kernel
theorem yc7_11 : block (columnOK true (flip 7) yv7 ws angular7) 11 1 = true := by decide +kernel
theorem yc7_12 : block (columnOK true (flip 7) yv7 ws angular7) 12 1 = true := by decide +kernel
theorem yc7_13 : block (columnOK true (flip 7) yv7 ws angular7) 13 1 = true := by decide +kernel
theorem yc7_14 : block (columnOK true (flip 7) yv7 ws angular7) 14 1 = true := by decide +kernel
theorem yc7_15 : block (columnOK true (flip 7) yv7 ws angular7) 15 1 = true := by decide +kernel
theorem yc7_16 : block (columnOK true (flip 7) yv7 ws angular7) 16 1 = true := by decide +kernel
theorem yc7_17 : block (columnOK true (flip 7) yv7 ws angular7) 17 1 = true := by decide +kernel
theorem yc7_18 : block (columnOK true (flip 7) yv7 ws angular7) 18 1 = true := by decide +kernel
theorem yc7_19 : block (columnOK true (flip 7) yv7 ws angular7) 19 1 = true := by decide +kernel
theorem yc7_20 : block (columnOK true (flip 7) yv7 ws angular7) 20 1 = true := by decide +kernel
theorem yc7_21 : block (columnOK true (flip 7) yv7 ws angular7) 21 1 = true := by decide +kernel
theorem yc7_22 : block (columnOK true (flip 7) yv7 ws angular7) 22 1 = true := by decide +kernel
theorem yc7_23 : block (columnOK true (flip 7) yv7 ws angular7) 23 1 = true := by decide +kernel
theorem yc7_24 : block (columnOK true (flip 7) yv7 ws angular7) 24 1 = true := by decide +kernel
theorem yc7_25 : block (columnOK true (flip 7) yv7 ws angular7) 25 1 = true := by decide +kernel
theorem yc7_26 : block (columnOK true (flip 7) yv7 ws angular7) 26 1 = true := by decide +kernel
theorem yc7_27 : block (columnOK true (flip 7) yv7 ws angular7) 27 1 = true := by decide +kernel
theorem yc7_28 : block (columnOK true (flip 7) yv7 ws angular7) 28 1 = true := by decide +kernel
theorem yc7_29 : block (columnOK true (flip 7) yv7 ws angular7) 29 1 = true := by decide +kernel
theorem yc7_30 : block (columnOK true (flip 7) yv7 ws angular7) 30 1 = true := by decide +kernel
theorem yc7_31 : block (columnOK true (flip 7) yv7 ws angular7) 31 1 = true := by decide +kernel
theorem yc7_32 : block (columnOK true (flip 7) yv7 ws angular7) 32 1 = true := by decide +kernel
theorem yc7_33 : block (columnOK true (flip 7) yv7 ws angular7) 33 1 = true := by decide +kernel
theorem yc7_34 : block (columnOK true (flip 7) yv7 ws angular7) 34 1 = true := by decide +kernel
theorem yc7_35 : block (columnOK true (flip 7) yv7 ws angular7) 35 1 = true := by decide +kernel
theorem yc7_36 : block (columnOK true (flip 7) yv7 ws angular7) 36 1 = true := by decide +kernel
theorem yc7_37 : block (columnOK true (flip 7) yv7 ws angular7) 37 1 = true := by decide +kernel
theorem yc7_38 : block (columnOK true (flip 7) yv7 ws angular7) 38 1 = true := by decide +kernel
theorem yc7_39 : block (columnOK true (flip 7) yv7 ws angular7) 39 1 = true := by decide +kernel
theorem yc7_40 : block (columnOK true (flip 7) yv7 ws angular7) 40 1 = true := by decide +kernel
theorem yc7_41 : block (columnOK true (flip 7) yv7 ws angular7) 41 1 = true := by decide +kernel
theorem yc7_42 : block (columnOK true (flip 7) yv7 ws angular7) 42 1 = true := by decide +kernel
theorem yc7_43 : block (columnOK true (flip 7) yv7 ws angular7) 43 1 = true := by decide +kernel
theorem yc7_44 : block (columnOK true (flip 7) yv7 ws angular7) 44 1 = true := by decide +kernel
theorem yc7_45 : block (columnOK true (flip 7) yv7 ws angular7) 45 1 = true := by decide +kernel
theorem yc7_46 : block (columnOK true (flip 7) yv7 ws angular7) 46 1 = true := by decide +kernel
theorem yc7_47 : block (columnOK true (flip 7) yv7 ws angular7) 47 1 = true := by decide +kernel
theorem yc7_48 : block (columnOK true (flip 7) yv7 ws angular7) 48 1 = true := by decide +kernel
theorem yc7_49 : block (columnOK true (flip 7) yv7 ws angular7) 49 1 = true := by decide +kernel
theorem yc7_50 : block (columnOK true (flip 7) yv7 ws angular7) 50 1 = true := by decide +kernel
theorem yc7_51 : block (columnOK true (flip 7) yv7 ws angular7) 51 1 = true := by decide +kernel
theorem yc7_52 : block (columnOK true (flip 7) yv7 ws angular7) 52 1 = true := by decide +kernel
theorem yc7_53 : block (columnOK true (flip 7) yv7 ws angular7) 53 1 = true := by decide +kernel
theorem yc7_54 : block (columnOK true (flip 7) yv7 ws angular7) 54 1 = true := by decide +kernel
theorem yc7_55 : block (columnOK true (flip 7) yv7 ws angular7) 55 1 = true := by decide +kernel
theorem yc7_56 : block (columnOK true (flip 7) yv7 ws angular7) 56 1 = true := by decide +kernel
theorem yc7_57 : block (columnOK true (flip 7) yv7 ws angular7) 57 1 = true := by decide +kernel
theorem yc7_58 : block (columnOK true (flip 7) yv7 ws angular7) 58 1 = true := by decide +kernel
theorem yc7_59 : block (columnOK true (flip 7) yv7 ws angular7) 59 1 = true := by decide +kernel
theorem yc7_60 : block (columnOK true (flip 7) yv7 ws angular7) 60 1 = true := by decide +kernel
theorem yc7 : every (columnOK true (flip 7) yv7 ws angular7) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc7_0 yc7_1 rfl rfl) yc7_2 rfl rfl) yc7_3 rfl rfl) yc7_4 rfl rfl) yc7_5 rfl rfl) yc7_6 rfl rfl) yc7_7 rfl rfl) yc7_8 rfl rfl) yc7_9 rfl rfl) yc7_10 rfl rfl) yc7_11 rfl rfl) yc7_12 rfl rfl) yc7_13 rfl rfl) yc7_14 rfl rfl) yc7_15 rfl rfl) yc7_16 rfl rfl) yc7_17 rfl rfl) yc7_18 rfl rfl) yc7_19 rfl rfl) yc7_20 rfl rfl) yc7_21 rfl rfl) yc7_22 rfl rfl) yc7_23 rfl rfl) yc7_24 rfl rfl) yc7_25 rfl rfl) yc7_26 rfl rfl) yc7_27 rfl rfl) yc7_28 rfl rfl) yc7_29 rfl rfl) yc7_30 rfl rfl) yc7_31 rfl rfl) yc7_32 rfl rfl) yc7_33 rfl rfl) yc7_34 rfl rfl) yc7_35 rfl rfl) yc7_36 rfl rfl) yc7_37 rfl rfl) yc7_38 rfl rfl) yc7_39 rfl rfl) yc7_40 rfl rfl) yc7_41 rfl rfl) yc7_42 rfl rfl) yc7_43 rfl rfl) yc7_44 rfl rfl) yc7_45 rfl rfl) yc7_46 rfl rfl) yc7_47 rfl rfl) yc7_48 rfl rfl) yc7_49 rfl rfl) yc7_50 rfl rfl) yc7_51 rfl rfl) yc7_52 rfl rfl) yc7_53 rfl rfl) yc7_54 rfl rfl) yc7_55 rfl rfl) yc7_56 rfl rfl) yc7_57 rfl rfl) yc7_58 rfl rfl) yc7_59 rfl rfl) yc7_60 rfl rfl)
theorem yl7 : link 1026 true (flip 7) (read b7) yv7 ws angular7 = true :=
  linkFull yt7 yc7 (by decide +kernel)
theorem mid7 : intermediateOK angular7 = true := by decide +kernel
theorem yc104_0 : block (columnOK true (flip 104) yv7 ws angular104) 0 1 = true := by decide +kernel
theorem yc104_1 : block (columnOK true (flip 104) yv7 ws angular104) 1 1 = true := by decide +kernel
theorem yc104_2 : block (columnOK true (flip 104) yv7 ws angular104) 2 1 = true := by decide +kernel
theorem yc104_3 : block (columnOK true (flip 104) yv7 ws angular104) 3 1 = true := by decide +kernel
theorem yc104_4 : block (columnOK true (flip 104) yv7 ws angular104) 4 1 = true := by decide +kernel
theorem yc104_5 : block (columnOK true (flip 104) yv7 ws angular104) 5 1 = true := by decide +kernel
theorem yc104_6 : block (columnOK true (flip 104) yv7 ws angular104) 6 1 = true := by decide +kernel
theorem yc104_7 : block (columnOK true (flip 104) yv7 ws angular104) 7 1 = true := by decide +kernel
theorem yc104_8 : block (columnOK true (flip 104) yv7 ws angular104) 8 1 = true := by decide +kernel
theorem yc104_9 : block (columnOK true (flip 104) yv7 ws angular104) 9 1 = true := by decide +kernel
theorem yc104_10 : block (columnOK true (flip 104) yv7 ws angular104) 10 1 = true := by decide +kernel
theorem yc104_11 : block (columnOK true (flip 104) yv7 ws angular104) 11 1 = true := by decide +kernel
theorem yc104_12 : block (columnOK true (flip 104) yv7 ws angular104) 12 1 = true := by decide +kernel
theorem yc104_13 : block (columnOK true (flip 104) yv7 ws angular104) 13 1 = true := by decide +kernel
theorem yc104_14 : block (columnOK true (flip 104) yv7 ws angular104) 14 1 = true := by decide +kernel
theorem yc104_15 : block (columnOK true (flip 104) yv7 ws angular104) 15 1 = true := by decide +kernel
theorem yc104_16 : block (columnOK true (flip 104) yv7 ws angular104) 16 1 = true := by decide +kernel
theorem yc104_17 : block (columnOK true (flip 104) yv7 ws angular104) 17 1 = true := by decide +kernel
theorem yc104_18 : block (columnOK true (flip 104) yv7 ws angular104) 18 1 = true := by decide +kernel
theorem yc104_19 : block (columnOK true (flip 104) yv7 ws angular104) 19 1 = true := by decide +kernel
theorem yc104_20 : block (columnOK true (flip 104) yv7 ws angular104) 20 1 = true := by decide +kernel
theorem yc104_21 : block (columnOK true (flip 104) yv7 ws angular104) 21 1 = true := by decide +kernel
theorem yc104_22 : block (columnOK true (flip 104) yv7 ws angular104) 22 1 = true := by decide +kernel
theorem yc104_23 : block (columnOK true (flip 104) yv7 ws angular104) 23 1 = true := by decide +kernel
theorem yc104_24 : block (columnOK true (flip 104) yv7 ws angular104) 24 1 = true := by decide +kernel
theorem yc104_25 : block (columnOK true (flip 104) yv7 ws angular104) 25 1 = true := by decide +kernel
theorem yc104_26 : block (columnOK true (flip 104) yv7 ws angular104) 26 1 = true := by decide +kernel
theorem yc104_27 : block (columnOK true (flip 104) yv7 ws angular104) 27 1 = true := by decide +kernel
theorem yc104_28 : block (columnOK true (flip 104) yv7 ws angular104) 28 1 = true := by decide +kernel
theorem yc104_29 : block (columnOK true (flip 104) yv7 ws angular104) 29 1 = true := by decide +kernel
theorem yc104_30 : block (columnOK true (flip 104) yv7 ws angular104) 30 1 = true := by decide +kernel
theorem yc104_31 : block (columnOK true (flip 104) yv7 ws angular104) 31 1 = true := by decide +kernel
theorem yc104_32 : block (columnOK true (flip 104) yv7 ws angular104) 32 1 = true := by decide +kernel
theorem yc104_33 : block (columnOK true (flip 104) yv7 ws angular104) 33 1 = true := by decide +kernel
theorem yc104_34 : block (columnOK true (flip 104) yv7 ws angular104) 34 1 = true := by decide +kernel
theorem yc104_35 : block (columnOK true (flip 104) yv7 ws angular104) 35 1 = true := by decide +kernel
theorem yc104_36 : block (columnOK true (flip 104) yv7 ws angular104) 36 1 = true := by decide +kernel
theorem yc104_37 : block (columnOK true (flip 104) yv7 ws angular104) 37 1 = true := by decide +kernel
theorem yc104_38 : block (columnOK true (flip 104) yv7 ws angular104) 38 1 = true := by decide +kernel
theorem yc104_39 : block (columnOK true (flip 104) yv7 ws angular104) 39 1 = true := by decide +kernel
theorem yc104_40 : block (columnOK true (flip 104) yv7 ws angular104) 40 1 = true := by decide +kernel
theorem yc104_41 : block (columnOK true (flip 104) yv7 ws angular104) 41 1 = true := by decide +kernel
theorem yc104_42 : block (columnOK true (flip 104) yv7 ws angular104) 42 1 = true := by decide +kernel
theorem yc104_43 : block (columnOK true (flip 104) yv7 ws angular104) 43 1 = true := by decide +kernel
theorem yc104_44 : block (columnOK true (flip 104) yv7 ws angular104) 44 1 = true := by decide +kernel
theorem yc104_45 : block (columnOK true (flip 104) yv7 ws angular104) 45 1 = true := by decide +kernel
theorem yc104_46 : block (columnOK true (flip 104) yv7 ws angular104) 46 1 = true := by decide +kernel
theorem yc104_47 : block (columnOK true (flip 104) yv7 ws angular104) 47 1 = true := by decide +kernel
theorem yc104_48 : block (columnOK true (flip 104) yv7 ws angular104) 48 1 = true := by decide +kernel
theorem yc104_49 : block (columnOK true (flip 104) yv7 ws angular104) 49 1 = true := by decide +kernel
theorem yc104_50 : block (columnOK true (flip 104) yv7 ws angular104) 50 1 = true := by decide +kernel
theorem yc104_51 : block (columnOK true (flip 104) yv7 ws angular104) 51 1 = true := by decide +kernel
theorem yc104_52 : block (columnOK true (flip 104) yv7 ws angular104) 52 1 = true := by decide +kernel
theorem yc104_53 : block (columnOK true (flip 104) yv7 ws angular104) 53 1 = true := by decide +kernel
theorem yc104_54 : block (columnOK true (flip 104) yv7 ws angular104) 54 1 = true := by decide +kernel
theorem yc104_55 : block (columnOK true (flip 104) yv7 ws angular104) 55 1 = true := by decide +kernel
theorem yc104_56 : block (columnOK true (flip 104) yv7 ws angular104) 56 1 = true := by decide +kernel
theorem yc104_57 : block (columnOK true (flip 104) yv7 ws angular104) 57 1 = true := by decide +kernel
theorem yc104_58 : block (columnOK true (flip 104) yv7 ws angular104) 58 1 = true := by decide +kernel
theorem yc104_59 : block (columnOK true (flip 104) yv7 ws angular104) 59 1 = true := by decide +kernel
theorem yc104_60 : block (columnOK true (flip 104) yv7 ws angular104) 60 1 = true := by decide +kernel
theorem yc104 : every (columnOK true (flip 104) yv7 ws angular104) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc104_0 yc104_1 rfl rfl) yc104_2 rfl rfl) yc104_3 rfl rfl) yc104_4 rfl rfl) yc104_5 rfl rfl) yc104_6 rfl rfl) yc104_7 rfl rfl) yc104_8 rfl rfl) yc104_9 rfl rfl) yc104_10 rfl rfl) yc104_11 rfl rfl) yc104_12 rfl rfl) yc104_13 rfl rfl) yc104_14 rfl rfl) yc104_15 rfl rfl) yc104_16 rfl rfl) yc104_17 rfl rfl) yc104_18 rfl rfl) yc104_19 rfl rfl) yc104_20 rfl rfl) yc104_21 rfl rfl) yc104_22 rfl rfl) yc104_23 rfl rfl) yc104_24 rfl rfl) yc104_25 rfl rfl) yc104_26 rfl rfl) yc104_27 rfl rfl) yc104_28 rfl rfl) yc104_29 rfl rfl) yc104_30 rfl rfl) yc104_31 rfl rfl) yc104_32 rfl rfl) yc104_33 rfl rfl) yc104_34 rfl rfl) yc104_35 rfl rfl) yc104_36 rfl rfl) yc104_37 rfl rfl) yc104_38 rfl rfl) yc104_39 rfl rfl) yc104_40 rfl rfl) yc104_41 rfl rfl) yc104_42 rfl rfl) yc104_43 rfl rfl) yc104_44 rfl rfl) yc104_45 rfl rfl) yc104_46 rfl rfl) yc104_47 rfl rfl) yc104_48 rfl rfl) yc104_49 rfl rfl) yc104_50 rfl rfl) yc104_51 rfl rfl) yc104_52 rfl rfl) yc104_53 rfl rfl) yc104_54 rfl rfl) yc104_55 rfl rfl) yc104_56 rfl rfl) yc104_57 rfl rfl) yc104_58 rfl rfl) yc104_59 rfl rfl) yc104_60 rfl rfl)
theorem yl104 : link 1026 true (flip 104) (read b7) yv7 ws angular104 = true :=
  linkFull yt7 yc104 (by decide +kernel)
theorem mid104 : intermediateOK angular104 = true := by decide +kernel
