import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a36 : Data := yReal 36
def b36 : Data := yImag 36
theorem yr36_0 : block (angChecks 36 a36 b36) 0 34 = true := angBlock_to_block 36 a36 b36 0 34 (by decide +kernel)
theorem yr36_1 : block (angChecks 36 a36 b36) 34 34 = true := angBlock_to_block 36 a36 b36 34 34 (by decide +kernel)
theorem yr36_2 : block (angChecks 36 a36 b36) 68 34 = true := angBlock_to_block 36 a36 b36 68 34 (by decide +kernel)
theorem yr36_3 : block (angChecks 36 a36 b36) 102 34 = true := angBlock_to_block 36 a36 b36 102 34 (by decide +kernel)
theorem yr36_4 : block (angChecks 36 a36 b36) 136 34 = true := angBlock_to_block 36 a36 b36 136 34 (by decide +kernel)
theorem yr36_5 : block (angChecks 36 a36 b36) 170 34 = true := angBlock_to_block 36 a36 b36 170 34 (by decide +kernel)
theorem yr36_6 : block (angChecks 36 a36 b36) 204 34 = true := angBlock_to_block 36 a36 b36 204 34 (by decide +kernel)
theorem yr36_7 : block (angChecks 36 a36 b36) 238 34 = true := angBlock_to_block 36 a36 b36 238 34 (by decide +kernel)
theorem yr36_8 : block (angChecks 36 a36 b36) 272 34 = true := angBlock_to_block 36 a36 b36 272 34 (by decide +kernel)
theorem yr36_9 : block (angChecks 36 a36 b36) 306 34 = true := angBlock_to_block 36 a36 b36 306 34 (by decide +kernel)
theorem yr36_10 : block (angChecks 36 a36 b36) 340 34 = true := angBlock_to_block 36 a36 b36 340 34 (by decide +kernel)
theorem yr36_11 : block (angChecks 36 a36 b36) 374 34 = true := angBlock_to_block 36 a36 b36 374 34 (by decide +kernel)
theorem yr36_12 : block (angChecks 36 a36 b36) 408 34 = true := angBlock_to_block 36 a36 b36 408 34 (by decide +kernel)
theorem yr36_13 : block (angChecks 36 a36 b36) 442 34 = true := angBlock_to_block 36 a36 b36 442 34 (by decide +kernel)
theorem yr36_14 : block (angChecks 36 a36 b36) 476 34 = true := angBlock_to_block 36 a36 b36 476 34 (by decide +kernel)
theorem yr36_15 : block (angChecks 36 a36 b36) 510 34 = true := angBlock_to_block 36 a36 b36 510 34 (by decide +kernel)
theorem yr36_16 : block (angChecks 36 a36 b36) 544 34 = true := angBlock_to_block 36 a36 b36 544 34 (by decide +kernel)
theorem yr36_17 : block (angChecks 36 a36 b36) 578 34 = true := angBlock_to_block 36 a36 b36 578 34 (by decide +kernel)
theorem yr36_18 : block (angChecks 36 a36 b36) 612 34 = true := angBlock_to_block 36 a36 b36 612 34 (by decide +kernel)
theorem yr36_19 : block (angChecks 36 a36 b36) 646 34 = true := angBlock_to_block 36 a36 b36 646 34 (by decide +kernel)
theorem yr36_20 : block (angChecks 36 a36 b36) 680 34 = true := angBlock_to_block 36 a36 b36 680 34 (by decide +kernel)
theorem yr36_21 : block (angChecks 36 a36 b36) 714 34 = true := angBlock_to_block 36 a36 b36 714 34 (by decide +kernel)
theorem yr36_22 : block (angChecks 36 a36 b36) 748 34 = true := angBlock_to_block 36 a36 b36 748 34 (by decide +kernel)
theorem yr36_23 : block (angChecks 36 a36 b36) 782 34 = true := angBlock_to_block 36 a36 b36 782 34 (by decide +kernel)
theorem yr36_24 : block (angChecks 36 a36 b36) 816 34 = true := angBlock_to_block 36 a36 b36 816 34 (by decide +kernel)
theorem yr36_25 : block (angChecks 36 a36 b36) 850 34 = true := angBlock_to_block 36 a36 b36 850 34 (by decide +kernel)
theorem yr36_26 : block (angChecks 36 a36 b36) 884 34 = true := angBlock_to_block 36 a36 b36 884 34 (by decide +kernel)
theorem yr36_27 : block (angChecks 36 a36 b36) 918 34 = true := angBlock_to_block 36 a36 b36 918 34 (by decide +kernel)
theorem yr36_28 : block (angChecks 36 a36 b36) 952 34 = true := angBlock_to_block 36 a36 b36 952 34 (by decide +kernel)
theorem yr36_29 : block (angChecks 36 a36 b36) 986 34 = true := angBlock_to_block 36 a36 b36 986 34 (by decide +kernel)
theorem yr36_30 : block (angChecks 36 a36 b36) 1020 6 = true := angBlock_to_block 36 a36 b36 1020 6 (by decide +kernel)
theorem yr36 : angularOK (ycell 36) (read a36) (read b36) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr36_0 yr36_1 rfl rfl) yr36_2 rfl rfl) yr36_3 rfl rfl) yr36_4 rfl rfl) yr36_5 rfl rfl) yr36_6 rfl rfl) yr36_7 rfl rfl) yr36_8 rfl rfl) yr36_9 rfl rfl) yr36_10 rfl rfl) yr36_11 rfl rfl) yr36_12 rfl rfl) yr36_13 rfl rfl) yr36_14 rfl rfl) yr36_15 rfl rfl) yr36_16 rfl rfl) yr36_17 rfl rfl) yr36_18 rfl rfl) yr36_19 rfl rfl) yr36_20 rfl rfl) yr36_21 rfl rfl) yr36_22 rfl rfl) yr36_23 rfl rfl) yr36_24 rfl rfl) yr36_25 rfl rfl) yr36_26 rfl rfl) yr36_27 rfl rfl) yr36_28 rfl rfl) yr36_29 rfl rfl) yr36_30 rfl rfl) (by decide +kernel)

def yv36 : PackedRows := yPacked 36
theorem yt36_0 : block (taylorOK (read b36) yv36) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 0 65 (by decide +kernel)
theorem yt36_1 : block (taylorOK (read b36) yv36) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 65 65 (by decide +kernel)
theorem yt36_2 : block (taylorOK (read b36) yv36) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 130 65 (by decide +kernel)
theorem yt36_3 : block (taylorOK (read b36) yv36) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 195 65 (by decide +kernel)
theorem yt36_4 : block (taylorOK (read b36) yv36) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 260 65 (by decide +kernel)
theorem yt36_5 : block (taylorOK (read b36) yv36) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 325 65 (by decide +kernel)
theorem yt36_6 : block (taylorOK (read b36) yv36) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 390 65 (by decide +kernel)
theorem yt36_7 : block (taylorOK (read b36) yv36) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 455 65 (by decide +kernel)
theorem yt36_8 : block (taylorOK (read b36) yv36) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 520 65 (by decide +kernel)
theorem yt36_9 : block (taylorOK (read b36) yv36) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 585 65 (by decide +kernel)
theorem yt36_10 : block (taylorOK (read b36) yv36) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 650 65 (by decide +kernel)
theorem yt36_11 : block (taylorOK (read b36) yv36) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 715 65 (by decide +kernel)
theorem yt36_12 : block (taylorOK (read b36) yv36) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 780 65 (by decide +kernel)
theorem yt36_13 : block (taylorOK (read b36) yv36) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 845 65 (by decide +kernel)
theorem yt36_14 : block (taylorOK (read b36) yv36) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 910 65 (by decide +kernel)
theorem yt36_15 : block (taylorOK (read b36) yv36) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b36 yv36 975 51 (by decide +kernel)
theorem yt36 : every (taylorOK (read b36) yv36) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt36_0 yt36_1 rfl rfl) yt36_2 rfl rfl) yt36_3 rfl rfl) yt36_4 rfl rfl) yt36_5 rfl rfl) yt36_6 rfl rfl) yt36_7 rfl rfl) yt36_8 rfl rfl) yt36_9 rfl rfl) yt36_10 rfl rfl) yt36_11 rfl rfl) yt36_12 rfl rfl) yt36_13 rfl rfl) yt36_14 rfl rfl) yt36_15 rfl rfl)
theorem yc36_0 : block (columnOK true (flip 36) yv36 ws angular36) 0 1 = true := by decide +kernel
theorem yc36_1 : block (columnOK true (flip 36) yv36 ws angular36) 1 1 = true := by decide +kernel
theorem yc36_2 : block (columnOK true (flip 36) yv36 ws angular36) 2 1 = true := by decide +kernel
theorem yc36_3 : block (columnOK true (flip 36) yv36 ws angular36) 3 1 = true := by decide +kernel
theorem yc36_4 : block (columnOK true (flip 36) yv36 ws angular36) 4 1 = true := by decide +kernel
theorem yc36_5 : block (columnOK true (flip 36) yv36 ws angular36) 5 1 = true := by decide +kernel
theorem yc36_6 : block (columnOK true (flip 36) yv36 ws angular36) 6 1 = true := by decide +kernel
theorem yc36_7 : block (columnOK true (flip 36) yv36 ws angular36) 7 1 = true := by decide +kernel
theorem yc36_8 : block (columnOK true (flip 36) yv36 ws angular36) 8 1 = true := by decide +kernel
theorem yc36_9 : block (columnOK true (flip 36) yv36 ws angular36) 9 1 = true := by decide +kernel
theorem yc36_10 : block (columnOK true (flip 36) yv36 ws angular36) 10 1 = true := by decide +kernel
theorem yc36_11 : block (columnOK true (flip 36) yv36 ws angular36) 11 1 = true := by decide +kernel
theorem yc36_12 : block (columnOK true (flip 36) yv36 ws angular36) 12 1 = true := by decide +kernel
theorem yc36_13 : block (columnOK true (flip 36) yv36 ws angular36) 13 1 = true := by decide +kernel
theorem yc36_14 : block (columnOK true (flip 36) yv36 ws angular36) 14 1 = true := by decide +kernel
theorem yc36_15 : block (columnOK true (flip 36) yv36 ws angular36) 15 1 = true := by decide +kernel
theorem yc36_16 : block (columnOK true (flip 36) yv36 ws angular36) 16 1 = true := by decide +kernel
theorem yc36_17 : block (columnOK true (flip 36) yv36 ws angular36) 17 1 = true := by decide +kernel
theorem yc36_18 : block (columnOK true (flip 36) yv36 ws angular36) 18 1 = true := by decide +kernel
theorem yc36_19 : block (columnOK true (flip 36) yv36 ws angular36) 19 1 = true := by decide +kernel
theorem yc36_20 : block (columnOK true (flip 36) yv36 ws angular36) 20 1 = true := by decide +kernel
theorem yc36_21 : block (columnOK true (flip 36) yv36 ws angular36) 21 1 = true := by decide +kernel
theorem yc36_22 : block (columnOK true (flip 36) yv36 ws angular36) 22 1 = true := by decide +kernel
theorem yc36_23 : block (columnOK true (flip 36) yv36 ws angular36) 23 1 = true := by decide +kernel
theorem yc36_24 : block (columnOK true (flip 36) yv36 ws angular36) 24 1 = true := by decide +kernel
theorem yc36_25 : block (columnOK true (flip 36) yv36 ws angular36) 25 1 = true := by decide +kernel
theorem yc36_26 : block (columnOK true (flip 36) yv36 ws angular36) 26 1 = true := by decide +kernel
theorem yc36_27 : block (columnOK true (flip 36) yv36 ws angular36) 27 1 = true := by decide +kernel
theorem yc36_28 : block (columnOK true (flip 36) yv36 ws angular36) 28 1 = true := by decide +kernel
theorem yc36_29 : block (columnOK true (flip 36) yv36 ws angular36) 29 1 = true := by decide +kernel
theorem yc36_30 : block (columnOK true (flip 36) yv36 ws angular36) 30 1 = true := by decide +kernel
theorem yc36_31 : block (columnOK true (flip 36) yv36 ws angular36) 31 1 = true := by decide +kernel
theorem yc36_32 : block (columnOK true (flip 36) yv36 ws angular36) 32 1 = true := by decide +kernel
theorem yc36_33 : block (columnOK true (flip 36) yv36 ws angular36) 33 1 = true := by decide +kernel
theorem yc36_34 : block (columnOK true (flip 36) yv36 ws angular36) 34 1 = true := by decide +kernel
theorem yc36_35 : block (columnOK true (flip 36) yv36 ws angular36) 35 1 = true := by decide +kernel
theorem yc36_36 : block (columnOK true (flip 36) yv36 ws angular36) 36 1 = true := by decide +kernel
theorem yc36_37 : block (columnOK true (flip 36) yv36 ws angular36) 37 1 = true := by decide +kernel
theorem yc36_38 : block (columnOK true (flip 36) yv36 ws angular36) 38 1 = true := by decide +kernel
theorem yc36_39 : block (columnOK true (flip 36) yv36 ws angular36) 39 1 = true := by decide +kernel
theorem yc36_40 : block (columnOK true (flip 36) yv36 ws angular36) 40 1 = true := by decide +kernel
theorem yc36_41 : block (columnOK true (flip 36) yv36 ws angular36) 41 1 = true := by decide +kernel
theorem yc36_42 : block (columnOK true (flip 36) yv36 ws angular36) 42 1 = true := by decide +kernel
theorem yc36_43 : block (columnOK true (flip 36) yv36 ws angular36) 43 1 = true := by decide +kernel
theorem yc36_44 : block (columnOK true (flip 36) yv36 ws angular36) 44 1 = true := by decide +kernel
theorem yc36_45 : block (columnOK true (flip 36) yv36 ws angular36) 45 1 = true := by decide +kernel
theorem yc36_46 : block (columnOK true (flip 36) yv36 ws angular36) 46 1 = true := by decide +kernel
theorem yc36_47 : block (columnOK true (flip 36) yv36 ws angular36) 47 1 = true := by decide +kernel
theorem yc36_48 : block (columnOK true (flip 36) yv36 ws angular36) 48 1 = true := by decide +kernel
theorem yc36_49 : block (columnOK true (flip 36) yv36 ws angular36) 49 1 = true := by decide +kernel
theorem yc36_50 : block (columnOK true (flip 36) yv36 ws angular36) 50 1 = true := by decide +kernel
theorem yc36_51 : block (columnOK true (flip 36) yv36 ws angular36) 51 1 = true := by decide +kernel
theorem yc36_52 : block (columnOK true (flip 36) yv36 ws angular36) 52 1 = true := by decide +kernel
theorem yc36_53 : block (columnOK true (flip 36) yv36 ws angular36) 53 1 = true := by decide +kernel
theorem yc36_54 : block (columnOK true (flip 36) yv36 ws angular36) 54 1 = true := by decide +kernel
theorem yc36_55 : block (columnOK true (flip 36) yv36 ws angular36) 55 1 = true := by decide +kernel
theorem yc36_56 : block (columnOK true (flip 36) yv36 ws angular36) 56 1 = true := by decide +kernel
theorem yc36_57 : block (columnOK true (flip 36) yv36 ws angular36) 57 1 = true := by decide +kernel
theorem yc36_58 : block (columnOK true (flip 36) yv36 ws angular36) 58 1 = true := by decide +kernel
theorem yc36_59 : block (columnOK true (flip 36) yv36 ws angular36) 59 1 = true := by decide +kernel
theorem yc36_60 : block (columnOK true (flip 36) yv36 ws angular36) 60 1 = true := by decide +kernel
theorem yc36 : every (columnOK true (flip 36) yv36 ws angular36) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc36_0 yc36_1 rfl rfl) yc36_2 rfl rfl) yc36_3 rfl rfl) yc36_4 rfl rfl) yc36_5 rfl rfl) yc36_6 rfl rfl) yc36_7 rfl rfl) yc36_8 rfl rfl) yc36_9 rfl rfl) yc36_10 rfl rfl) yc36_11 rfl rfl) yc36_12 rfl rfl) yc36_13 rfl rfl) yc36_14 rfl rfl) yc36_15 rfl rfl) yc36_16 rfl rfl) yc36_17 rfl rfl) yc36_18 rfl rfl) yc36_19 rfl rfl) yc36_20 rfl rfl) yc36_21 rfl rfl) yc36_22 rfl rfl) yc36_23 rfl rfl) yc36_24 rfl rfl) yc36_25 rfl rfl) yc36_26 rfl rfl) yc36_27 rfl rfl) yc36_28 rfl rfl) yc36_29 rfl rfl) yc36_30 rfl rfl) yc36_31 rfl rfl) yc36_32 rfl rfl) yc36_33 rfl rfl) yc36_34 rfl rfl) yc36_35 rfl rfl) yc36_36 rfl rfl) yc36_37 rfl rfl) yc36_38 rfl rfl) yc36_39 rfl rfl) yc36_40 rfl rfl) yc36_41 rfl rfl) yc36_42 rfl rfl) yc36_43 rfl rfl) yc36_44 rfl rfl) yc36_45 rfl rfl) yc36_46 rfl rfl) yc36_47 rfl rfl) yc36_48 rfl rfl) yc36_49 rfl rfl) yc36_50 rfl rfl) yc36_51 rfl rfl) yc36_52 rfl rfl) yc36_53 rfl rfl) yc36_54 rfl rfl) yc36_55 rfl rfl) yc36_56 rfl rfl) yc36_57 rfl rfl) yc36_58 rfl rfl) yc36_59 rfl rfl) yc36_60 rfl rfl)
theorem yl36 : link 1026 true (flip 36) (read b36) yv36 ws angular36 = true :=
  linkFull yt36 yc36 (by decide +kernel)
theorem mid36 : intermediateOK angular36 = true := by decide +kernel
theorem yc133_0 : block (columnOK true (flip 133) yv36 ws angular133) 0 1 = true := by decide +kernel
theorem yc133_1 : block (columnOK true (flip 133) yv36 ws angular133) 1 1 = true := by decide +kernel
theorem yc133_2 : block (columnOK true (flip 133) yv36 ws angular133) 2 1 = true := by decide +kernel
theorem yc133_3 : block (columnOK true (flip 133) yv36 ws angular133) 3 1 = true := by decide +kernel
theorem yc133_4 : block (columnOK true (flip 133) yv36 ws angular133) 4 1 = true := by decide +kernel
theorem yc133_5 : block (columnOK true (flip 133) yv36 ws angular133) 5 1 = true := by decide +kernel
theorem yc133_6 : block (columnOK true (flip 133) yv36 ws angular133) 6 1 = true := by decide +kernel
theorem yc133_7 : block (columnOK true (flip 133) yv36 ws angular133) 7 1 = true := by decide +kernel
theorem yc133_8 : block (columnOK true (flip 133) yv36 ws angular133) 8 1 = true := by decide +kernel
theorem yc133_9 : block (columnOK true (flip 133) yv36 ws angular133) 9 1 = true := by decide +kernel
theorem yc133_10 : block (columnOK true (flip 133) yv36 ws angular133) 10 1 = true := by decide +kernel
theorem yc133_11 : block (columnOK true (flip 133) yv36 ws angular133) 11 1 = true := by decide +kernel
theorem yc133_12 : block (columnOK true (flip 133) yv36 ws angular133) 12 1 = true := by decide +kernel
theorem yc133_13 : block (columnOK true (flip 133) yv36 ws angular133) 13 1 = true := by decide +kernel
theorem yc133_14 : block (columnOK true (flip 133) yv36 ws angular133) 14 1 = true := by decide +kernel
theorem yc133_15 : block (columnOK true (flip 133) yv36 ws angular133) 15 1 = true := by decide +kernel
theorem yc133_16 : block (columnOK true (flip 133) yv36 ws angular133) 16 1 = true := by decide +kernel
theorem yc133_17 : block (columnOK true (flip 133) yv36 ws angular133) 17 1 = true := by decide +kernel
theorem yc133_18 : block (columnOK true (flip 133) yv36 ws angular133) 18 1 = true := by decide +kernel
theorem yc133_19 : block (columnOK true (flip 133) yv36 ws angular133) 19 1 = true := by decide +kernel
theorem yc133_20 : block (columnOK true (flip 133) yv36 ws angular133) 20 1 = true := by decide +kernel
theorem yc133_21 : block (columnOK true (flip 133) yv36 ws angular133) 21 1 = true := by decide +kernel
theorem yc133_22 : block (columnOK true (flip 133) yv36 ws angular133) 22 1 = true := by decide +kernel
theorem yc133_23 : block (columnOK true (flip 133) yv36 ws angular133) 23 1 = true := by decide +kernel
theorem yc133_24 : block (columnOK true (flip 133) yv36 ws angular133) 24 1 = true := by decide +kernel
theorem yc133_25 : block (columnOK true (flip 133) yv36 ws angular133) 25 1 = true := by decide +kernel
theorem yc133_26 : block (columnOK true (flip 133) yv36 ws angular133) 26 1 = true := by decide +kernel
theorem yc133_27 : block (columnOK true (flip 133) yv36 ws angular133) 27 1 = true := by decide +kernel
theorem yc133_28 : block (columnOK true (flip 133) yv36 ws angular133) 28 1 = true := by decide +kernel
theorem yc133_29 : block (columnOK true (flip 133) yv36 ws angular133) 29 1 = true := by decide +kernel
theorem yc133_30 : block (columnOK true (flip 133) yv36 ws angular133) 30 1 = true := by decide +kernel
theorem yc133_31 : block (columnOK true (flip 133) yv36 ws angular133) 31 1 = true := by decide +kernel
theorem yc133_32 : block (columnOK true (flip 133) yv36 ws angular133) 32 1 = true := by decide +kernel
theorem yc133_33 : block (columnOK true (flip 133) yv36 ws angular133) 33 1 = true := by decide +kernel
theorem yc133_34 : block (columnOK true (flip 133) yv36 ws angular133) 34 1 = true := by decide +kernel
theorem yc133_35 : block (columnOK true (flip 133) yv36 ws angular133) 35 1 = true := by decide +kernel
theorem yc133_36 : block (columnOK true (flip 133) yv36 ws angular133) 36 1 = true := by decide +kernel
theorem yc133_37 : block (columnOK true (flip 133) yv36 ws angular133) 37 1 = true := by decide +kernel
theorem yc133_38 : block (columnOK true (flip 133) yv36 ws angular133) 38 1 = true := by decide +kernel
theorem yc133_39 : block (columnOK true (flip 133) yv36 ws angular133) 39 1 = true := by decide +kernel
theorem yc133_40 : block (columnOK true (flip 133) yv36 ws angular133) 40 1 = true := by decide +kernel
theorem yc133_41 : block (columnOK true (flip 133) yv36 ws angular133) 41 1 = true := by decide +kernel
theorem yc133_42 : block (columnOK true (flip 133) yv36 ws angular133) 42 1 = true := by decide +kernel
theorem yc133_43 : block (columnOK true (flip 133) yv36 ws angular133) 43 1 = true := by decide +kernel
theorem yc133_44 : block (columnOK true (flip 133) yv36 ws angular133) 44 1 = true := by decide +kernel
theorem yc133_45 : block (columnOK true (flip 133) yv36 ws angular133) 45 1 = true := by decide +kernel
theorem yc133_46 : block (columnOK true (flip 133) yv36 ws angular133) 46 1 = true := by decide +kernel
theorem yc133_47 : block (columnOK true (flip 133) yv36 ws angular133) 47 1 = true := by decide +kernel
theorem yc133_48 : block (columnOK true (flip 133) yv36 ws angular133) 48 1 = true := by decide +kernel
theorem yc133_49 : block (columnOK true (flip 133) yv36 ws angular133) 49 1 = true := by decide +kernel
theorem yc133_50 : block (columnOK true (flip 133) yv36 ws angular133) 50 1 = true := by decide +kernel
theorem yc133_51 : block (columnOK true (flip 133) yv36 ws angular133) 51 1 = true := by decide +kernel
theorem yc133_52 : block (columnOK true (flip 133) yv36 ws angular133) 52 1 = true := by decide +kernel
theorem yc133_53 : block (columnOK true (flip 133) yv36 ws angular133) 53 1 = true := by decide +kernel
theorem yc133_54 : block (columnOK true (flip 133) yv36 ws angular133) 54 1 = true := by decide +kernel
theorem yc133_55 : block (columnOK true (flip 133) yv36 ws angular133) 55 1 = true := by decide +kernel
theorem yc133_56 : block (columnOK true (flip 133) yv36 ws angular133) 56 1 = true := by decide +kernel
theorem yc133_57 : block (columnOK true (flip 133) yv36 ws angular133) 57 1 = true := by decide +kernel
theorem yc133_58 : block (columnOK true (flip 133) yv36 ws angular133) 58 1 = true := by decide +kernel
theorem yc133_59 : block (columnOK true (flip 133) yv36 ws angular133) 59 1 = true := by decide +kernel
theorem yc133_60 : block (columnOK true (flip 133) yv36 ws angular133) 60 1 = true := by decide +kernel
theorem yc133 : every (columnOK true (flip 133) yv36 ws angular133) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc133_0 yc133_1 rfl rfl) yc133_2 rfl rfl) yc133_3 rfl rfl) yc133_4 rfl rfl) yc133_5 rfl rfl) yc133_6 rfl rfl) yc133_7 rfl rfl) yc133_8 rfl rfl) yc133_9 rfl rfl) yc133_10 rfl rfl) yc133_11 rfl rfl) yc133_12 rfl rfl) yc133_13 rfl rfl) yc133_14 rfl rfl) yc133_15 rfl rfl) yc133_16 rfl rfl) yc133_17 rfl rfl) yc133_18 rfl rfl) yc133_19 rfl rfl) yc133_20 rfl rfl) yc133_21 rfl rfl) yc133_22 rfl rfl) yc133_23 rfl rfl) yc133_24 rfl rfl) yc133_25 rfl rfl) yc133_26 rfl rfl) yc133_27 rfl rfl) yc133_28 rfl rfl) yc133_29 rfl rfl) yc133_30 rfl rfl) yc133_31 rfl rfl) yc133_32 rfl rfl) yc133_33 rfl rfl) yc133_34 rfl rfl) yc133_35 rfl rfl) yc133_36 rfl rfl) yc133_37 rfl rfl) yc133_38 rfl rfl) yc133_39 rfl rfl) yc133_40 rfl rfl) yc133_41 rfl rfl) yc133_42 rfl rfl) yc133_43 rfl rfl) yc133_44 rfl rfl) yc133_45 rfl rfl) yc133_46 rfl rfl) yc133_47 rfl rfl) yc133_48 rfl rfl) yc133_49 rfl rfl) yc133_50 rfl rfl) yc133_51 rfl rfl) yc133_52 rfl rfl) yc133_53 rfl rfl) yc133_54 rfl rfl) yc133_55 rfl rfl) yc133_56 rfl rfl) yc133_57 rfl rfl) yc133_58 rfl rfl) yc133_59 rfl rfl) yc133_60 rfl rfl)
theorem yl133 : link 1026 true (flip 133) (read b36) yv36 ws angular133 = true :=
  linkFull yt36 yc133 (by decide +kernel)
theorem mid133 : intermediateOK angular133 = true := by decide +kernel
