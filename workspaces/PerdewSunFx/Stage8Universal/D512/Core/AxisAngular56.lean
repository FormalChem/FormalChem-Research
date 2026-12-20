import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a56 : Data := yReal 56
def b56 : Data := yImag 56
theorem yr56_0 : block (angChecks 56 a56 b56) 0 34 = true := angBlock_to_block 56 a56 b56 0 34 (by decide +kernel)
theorem yr56_1 : block (angChecks 56 a56 b56) 34 34 = true := angBlock_to_block 56 a56 b56 34 34 (by decide +kernel)
theorem yr56_2 : block (angChecks 56 a56 b56) 68 34 = true := angBlock_to_block 56 a56 b56 68 34 (by decide +kernel)
theorem yr56_3 : block (angChecks 56 a56 b56) 102 34 = true := angBlock_to_block 56 a56 b56 102 34 (by decide +kernel)
theorem yr56_4 : block (angChecks 56 a56 b56) 136 34 = true := angBlock_to_block 56 a56 b56 136 34 (by decide +kernel)
theorem yr56_5 : block (angChecks 56 a56 b56) 170 34 = true := angBlock_to_block 56 a56 b56 170 34 (by decide +kernel)
theorem yr56_6 : block (angChecks 56 a56 b56) 204 34 = true := angBlock_to_block 56 a56 b56 204 34 (by decide +kernel)
theorem yr56_7 : block (angChecks 56 a56 b56) 238 34 = true := angBlock_to_block 56 a56 b56 238 34 (by decide +kernel)
theorem yr56_8 : block (angChecks 56 a56 b56) 272 34 = true := angBlock_to_block 56 a56 b56 272 34 (by decide +kernel)
theorem yr56_9 : block (angChecks 56 a56 b56) 306 34 = true := angBlock_to_block 56 a56 b56 306 34 (by decide +kernel)
theorem yr56_10 : block (angChecks 56 a56 b56) 340 34 = true := angBlock_to_block 56 a56 b56 340 34 (by decide +kernel)
theorem yr56_11 : block (angChecks 56 a56 b56) 374 34 = true := angBlock_to_block 56 a56 b56 374 34 (by decide +kernel)
theorem yr56_12 : block (angChecks 56 a56 b56) 408 34 = true := angBlock_to_block 56 a56 b56 408 34 (by decide +kernel)
theorem yr56_13 : block (angChecks 56 a56 b56) 442 34 = true := angBlock_to_block 56 a56 b56 442 34 (by decide +kernel)
theorem yr56_14 : block (angChecks 56 a56 b56) 476 34 = true := angBlock_to_block 56 a56 b56 476 34 (by decide +kernel)
theorem yr56_15 : block (angChecks 56 a56 b56) 510 34 = true := angBlock_to_block 56 a56 b56 510 34 (by decide +kernel)
theorem yr56_16 : block (angChecks 56 a56 b56) 544 34 = true := angBlock_to_block 56 a56 b56 544 34 (by decide +kernel)
theorem yr56_17 : block (angChecks 56 a56 b56) 578 34 = true := angBlock_to_block 56 a56 b56 578 34 (by decide +kernel)
theorem yr56_18 : block (angChecks 56 a56 b56) 612 34 = true := angBlock_to_block 56 a56 b56 612 34 (by decide +kernel)
theorem yr56_19 : block (angChecks 56 a56 b56) 646 34 = true := angBlock_to_block 56 a56 b56 646 34 (by decide +kernel)
theorem yr56_20 : block (angChecks 56 a56 b56) 680 34 = true := angBlock_to_block 56 a56 b56 680 34 (by decide +kernel)
theorem yr56_21 : block (angChecks 56 a56 b56) 714 34 = true := angBlock_to_block 56 a56 b56 714 34 (by decide +kernel)
theorem yr56_22 : block (angChecks 56 a56 b56) 748 34 = true := angBlock_to_block 56 a56 b56 748 34 (by decide +kernel)
theorem yr56_23 : block (angChecks 56 a56 b56) 782 34 = true := angBlock_to_block 56 a56 b56 782 34 (by decide +kernel)
theorem yr56_24 : block (angChecks 56 a56 b56) 816 34 = true := angBlock_to_block 56 a56 b56 816 34 (by decide +kernel)
theorem yr56_25 : block (angChecks 56 a56 b56) 850 34 = true := angBlock_to_block 56 a56 b56 850 34 (by decide +kernel)
theorem yr56_26 : block (angChecks 56 a56 b56) 884 34 = true := angBlock_to_block 56 a56 b56 884 34 (by decide +kernel)
theorem yr56_27 : block (angChecks 56 a56 b56) 918 34 = true := angBlock_to_block 56 a56 b56 918 34 (by decide +kernel)
theorem yr56_28 : block (angChecks 56 a56 b56) 952 34 = true := angBlock_to_block 56 a56 b56 952 34 (by decide +kernel)
theorem yr56_29 : block (angChecks 56 a56 b56) 986 34 = true := angBlock_to_block 56 a56 b56 986 34 (by decide +kernel)
theorem yr56_30 : block (angChecks 56 a56 b56) 1020 6 = true := angBlock_to_block 56 a56 b56 1020 6 (by decide +kernel)
theorem yr56 : angularOK (ycell 56) (read a56) (read b56) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr56_0 yr56_1 rfl rfl) yr56_2 rfl rfl) yr56_3 rfl rfl) yr56_4 rfl rfl) yr56_5 rfl rfl) yr56_6 rfl rfl) yr56_7 rfl rfl) yr56_8 rfl rfl) yr56_9 rfl rfl) yr56_10 rfl rfl) yr56_11 rfl rfl) yr56_12 rfl rfl) yr56_13 rfl rfl) yr56_14 rfl rfl) yr56_15 rfl rfl) yr56_16 rfl rfl) yr56_17 rfl rfl) yr56_18 rfl rfl) yr56_19 rfl rfl) yr56_20 rfl rfl) yr56_21 rfl rfl) yr56_22 rfl rfl) yr56_23 rfl rfl) yr56_24 rfl rfl) yr56_25 rfl rfl) yr56_26 rfl rfl) yr56_27 rfl rfl) yr56_28 rfl rfl) yr56_29 rfl rfl) yr56_30 rfl rfl) (by decide +kernel)

def yv56 : PackedRows := yPacked 56
theorem yt56_0 : block (taylorOK (read b56) yv56) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 0 65 (by decide +kernel)
theorem yt56_1 : block (taylorOK (read b56) yv56) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 65 65 (by decide +kernel)
theorem yt56_2 : block (taylorOK (read b56) yv56) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 130 65 (by decide +kernel)
theorem yt56_3 : block (taylorOK (read b56) yv56) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 195 65 (by decide +kernel)
theorem yt56_4 : block (taylorOK (read b56) yv56) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 260 65 (by decide +kernel)
theorem yt56_5 : block (taylorOK (read b56) yv56) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 325 65 (by decide +kernel)
theorem yt56_6 : block (taylorOK (read b56) yv56) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 390 65 (by decide +kernel)
theorem yt56_7 : block (taylorOK (read b56) yv56) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 455 65 (by decide +kernel)
theorem yt56_8 : block (taylorOK (read b56) yv56) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 520 65 (by decide +kernel)
theorem yt56_9 : block (taylorOK (read b56) yv56) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 585 65 (by decide +kernel)
theorem yt56_10 : block (taylorOK (read b56) yv56) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 650 65 (by decide +kernel)
theorem yt56_11 : block (taylorOK (read b56) yv56) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 715 65 (by decide +kernel)
theorem yt56_12 : block (taylorOK (read b56) yv56) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 780 65 (by decide +kernel)
theorem yt56_13 : block (taylorOK (read b56) yv56) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 845 65 (by decide +kernel)
theorem yt56_14 : block (taylorOK (read b56) yv56) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 910 65 (by decide +kernel)
theorem yt56_15 : block (taylorOK (read b56) yv56) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b56 yv56 975 51 (by decide +kernel)
theorem yt56 : every (taylorOK (read b56) yv56) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt56_0 yt56_1 rfl rfl) yt56_2 rfl rfl) yt56_3 rfl rfl) yt56_4 rfl rfl) yt56_5 rfl rfl) yt56_6 rfl rfl) yt56_7 rfl rfl) yt56_8 rfl rfl) yt56_9 rfl rfl) yt56_10 rfl rfl) yt56_11 rfl rfl) yt56_12 rfl rfl) yt56_13 rfl rfl) yt56_14 rfl rfl) yt56_15 rfl rfl)
theorem yc56_0 : block (columnOK true (flip 56) yv56 ws angular56) 0 1 = true := by decide +kernel
theorem yc56_1 : block (columnOK true (flip 56) yv56 ws angular56) 1 1 = true := by decide +kernel
theorem yc56_2 : block (columnOK true (flip 56) yv56 ws angular56) 2 1 = true := by decide +kernel
theorem yc56_3 : block (columnOK true (flip 56) yv56 ws angular56) 3 1 = true := by decide +kernel
theorem yc56_4 : block (columnOK true (flip 56) yv56 ws angular56) 4 1 = true := by decide +kernel
theorem yc56_5 : block (columnOK true (flip 56) yv56 ws angular56) 5 1 = true := by decide +kernel
theorem yc56_6 : block (columnOK true (flip 56) yv56 ws angular56) 6 1 = true := by decide +kernel
theorem yc56_7 : block (columnOK true (flip 56) yv56 ws angular56) 7 1 = true := by decide +kernel
theorem yc56_8 : block (columnOK true (flip 56) yv56 ws angular56) 8 1 = true := by decide +kernel
theorem yc56_9 : block (columnOK true (flip 56) yv56 ws angular56) 9 1 = true := by decide +kernel
theorem yc56_10 : block (columnOK true (flip 56) yv56 ws angular56) 10 1 = true := by decide +kernel
theorem yc56_11 : block (columnOK true (flip 56) yv56 ws angular56) 11 1 = true := by decide +kernel
theorem yc56_12 : block (columnOK true (flip 56) yv56 ws angular56) 12 1 = true := by decide +kernel
theorem yc56_13 : block (columnOK true (flip 56) yv56 ws angular56) 13 1 = true := by decide +kernel
theorem yc56_14 : block (columnOK true (flip 56) yv56 ws angular56) 14 1 = true := by decide +kernel
theorem yc56_15 : block (columnOK true (flip 56) yv56 ws angular56) 15 1 = true := by decide +kernel
theorem yc56_16 : block (columnOK true (flip 56) yv56 ws angular56) 16 1 = true := by decide +kernel
theorem yc56_17 : block (columnOK true (flip 56) yv56 ws angular56) 17 1 = true := by decide +kernel
theorem yc56_18 : block (columnOK true (flip 56) yv56 ws angular56) 18 1 = true := by decide +kernel
theorem yc56_19 : block (columnOK true (flip 56) yv56 ws angular56) 19 1 = true := by decide +kernel
theorem yc56_20 : block (columnOK true (flip 56) yv56 ws angular56) 20 1 = true := by decide +kernel
theorem yc56_21 : block (columnOK true (flip 56) yv56 ws angular56) 21 1 = true := by decide +kernel
theorem yc56_22 : block (columnOK true (flip 56) yv56 ws angular56) 22 1 = true := by decide +kernel
theorem yc56_23 : block (columnOK true (flip 56) yv56 ws angular56) 23 1 = true := by decide +kernel
theorem yc56_24 : block (columnOK true (flip 56) yv56 ws angular56) 24 1 = true := by decide +kernel
theorem yc56_25 : block (columnOK true (flip 56) yv56 ws angular56) 25 1 = true := by decide +kernel
theorem yc56_26 : block (columnOK true (flip 56) yv56 ws angular56) 26 1 = true := by decide +kernel
theorem yc56_27 : block (columnOK true (flip 56) yv56 ws angular56) 27 1 = true := by decide +kernel
theorem yc56_28 : block (columnOK true (flip 56) yv56 ws angular56) 28 1 = true := by decide +kernel
theorem yc56_29 : block (columnOK true (flip 56) yv56 ws angular56) 29 1 = true := by decide +kernel
theorem yc56_30 : block (columnOK true (flip 56) yv56 ws angular56) 30 1 = true := by decide +kernel
theorem yc56_31 : block (columnOK true (flip 56) yv56 ws angular56) 31 1 = true := by decide +kernel
theorem yc56_32 : block (columnOK true (flip 56) yv56 ws angular56) 32 1 = true := by decide +kernel
theorem yc56_33 : block (columnOK true (flip 56) yv56 ws angular56) 33 1 = true := by decide +kernel
theorem yc56_34 : block (columnOK true (flip 56) yv56 ws angular56) 34 1 = true := by decide +kernel
theorem yc56_35 : block (columnOK true (flip 56) yv56 ws angular56) 35 1 = true := by decide +kernel
theorem yc56_36 : block (columnOK true (flip 56) yv56 ws angular56) 36 1 = true := by decide +kernel
theorem yc56_37 : block (columnOK true (flip 56) yv56 ws angular56) 37 1 = true := by decide +kernel
theorem yc56_38 : block (columnOK true (flip 56) yv56 ws angular56) 38 1 = true := by decide +kernel
theorem yc56_39 : block (columnOK true (flip 56) yv56 ws angular56) 39 1 = true := by decide +kernel
theorem yc56_40 : block (columnOK true (flip 56) yv56 ws angular56) 40 1 = true := by decide +kernel
theorem yc56_41 : block (columnOK true (flip 56) yv56 ws angular56) 41 1 = true := by decide +kernel
theorem yc56_42 : block (columnOK true (flip 56) yv56 ws angular56) 42 1 = true := by decide +kernel
theorem yc56_43 : block (columnOK true (flip 56) yv56 ws angular56) 43 1 = true := by decide +kernel
theorem yc56_44 : block (columnOK true (flip 56) yv56 ws angular56) 44 1 = true := by decide +kernel
theorem yc56_45 : block (columnOK true (flip 56) yv56 ws angular56) 45 1 = true := by decide +kernel
theorem yc56_46 : block (columnOK true (flip 56) yv56 ws angular56) 46 1 = true := by decide +kernel
theorem yc56_47 : block (columnOK true (flip 56) yv56 ws angular56) 47 1 = true := by decide +kernel
theorem yc56_48 : block (columnOK true (flip 56) yv56 ws angular56) 48 1 = true := by decide +kernel
theorem yc56_49 : block (columnOK true (flip 56) yv56 ws angular56) 49 1 = true := by decide +kernel
theorem yc56_50 : block (columnOK true (flip 56) yv56 ws angular56) 50 1 = true := by decide +kernel
theorem yc56_51 : block (columnOK true (flip 56) yv56 ws angular56) 51 1 = true := by decide +kernel
theorem yc56_52 : block (columnOK true (flip 56) yv56 ws angular56) 52 1 = true := by decide +kernel
theorem yc56_53 : block (columnOK true (flip 56) yv56 ws angular56) 53 1 = true := by decide +kernel
theorem yc56_54 : block (columnOK true (flip 56) yv56 ws angular56) 54 1 = true := by decide +kernel
theorem yc56_55 : block (columnOK true (flip 56) yv56 ws angular56) 55 1 = true := by decide +kernel
theorem yc56_56 : block (columnOK true (flip 56) yv56 ws angular56) 56 1 = true := by decide +kernel
theorem yc56_57 : block (columnOK true (flip 56) yv56 ws angular56) 57 1 = true := by decide +kernel
theorem yc56_58 : block (columnOK true (flip 56) yv56 ws angular56) 58 1 = true := by decide +kernel
theorem yc56_59 : block (columnOK true (flip 56) yv56 ws angular56) 59 1 = true := by decide +kernel
theorem yc56_60 : block (columnOK true (flip 56) yv56 ws angular56) 60 1 = true := by decide +kernel
theorem yc56 : every (columnOK true (flip 56) yv56 ws angular56) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc56_0 yc56_1 rfl rfl) yc56_2 rfl rfl) yc56_3 rfl rfl) yc56_4 rfl rfl) yc56_5 rfl rfl) yc56_6 rfl rfl) yc56_7 rfl rfl) yc56_8 rfl rfl) yc56_9 rfl rfl) yc56_10 rfl rfl) yc56_11 rfl rfl) yc56_12 rfl rfl) yc56_13 rfl rfl) yc56_14 rfl rfl) yc56_15 rfl rfl) yc56_16 rfl rfl) yc56_17 rfl rfl) yc56_18 rfl rfl) yc56_19 rfl rfl) yc56_20 rfl rfl) yc56_21 rfl rfl) yc56_22 rfl rfl) yc56_23 rfl rfl) yc56_24 rfl rfl) yc56_25 rfl rfl) yc56_26 rfl rfl) yc56_27 rfl rfl) yc56_28 rfl rfl) yc56_29 rfl rfl) yc56_30 rfl rfl) yc56_31 rfl rfl) yc56_32 rfl rfl) yc56_33 rfl rfl) yc56_34 rfl rfl) yc56_35 rfl rfl) yc56_36 rfl rfl) yc56_37 rfl rfl) yc56_38 rfl rfl) yc56_39 rfl rfl) yc56_40 rfl rfl) yc56_41 rfl rfl) yc56_42 rfl rfl) yc56_43 rfl rfl) yc56_44 rfl rfl) yc56_45 rfl rfl) yc56_46 rfl rfl) yc56_47 rfl rfl) yc56_48 rfl rfl) yc56_49 rfl rfl) yc56_50 rfl rfl) yc56_51 rfl rfl) yc56_52 rfl rfl) yc56_53 rfl rfl) yc56_54 rfl rfl) yc56_55 rfl rfl) yc56_56 rfl rfl) yc56_57 rfl rfl) yc56_58 rfl rfl) yc56_59 rfl rfl) yc56_60 rfl rfl)
theorem yl56 : link 1026 true (flip 56) (read b56) yv56 ws angular56 = true :=
  linkFull yt56 yc56 (by decide +kernel)
theorem mid56 : intermediateOK angular56 = true := by decide +kernel
theorem yc153_0 : block (columnOK true (flip 153) yv56 ws angular153) 0 1 = true := by decide +kernel
theorem yc153_1 : block (columnOK true (flip 153) yv56 ws angular153) 1 1 = true := by decide +kernel
theorem yc153_2 : block (columnOK true (flip 153) yv56 ws angular153) 2 1 = true := by decide +kernel
theorem yc153_3 : block (columnOK true (flip 153) yv56 ws angular153) 3 1 = true := by decide +kernel
theorem yc153_4 : block (columnOK true (flip 153) yv56 ws angular153) 4 1 = true := by decide +kernel
theorem yc153_5 : block (columnOK true (flip 153) yv56 ws angular153) 5 1 = true := by decide +kernel
theorem yc153_6 : block (columnOK true (flip 153) yv56 ws angular153) 6 1 = true := by decide +kernel
theorem yc153_7 : block (columnOK true (flip 153) yv56 ws angular153) 7 1 = true := by decide +kernel
theorem yc153_8 : block (columnOK true (flip 153) yv56 ws angular153) 8 1 = true := by decide +kernel
theorem yc153_9 : block (columnOK true (flip 153) yv56 ws angular153) 9 1 = true := by decide +kernel
theorem yc153_10 : block (columnOK true (flip 153) yv56 ws angular153) 10 1 = true := by decide +kernel
theorem yc153_11 : block (columnOK true (flip 153) yv56 ws angular153) 11 1 = true := by decide +kernel
theorem yc153_12 : block (columnOK true (flip 153) yv56 ws angular153) 12 1 = true := by decide +kernel
theorem yc153_13 : block (columnOK true (flip 153) yv56 ws angular153) 13 1 = true := by decide +kernel
theorem yc153_14 : block (columnOK true (flip 153) yv56 ws angular153) 14 1 = true := by decide +kernel
theorem yc153_15 : block (columnOK true (flip 153) yv56 ws angular153) 15 1 = true := by decide +kernel
theorem yc153_16 : block (columnOK true (flip 153) yv56 ws angular153) 16 1 = true := by decide +kernel
theorem yc153_17 : block (columnOK true (flip 153) yv56 ws angular153) 17 1 = true := by decide +kernel
theorem yc153_18 : block (columnOK true (flip 153) yv56 ws angular153) 18 1 = true := by decide +kernel
theorem yc153_19 : block (columnOK true (flip 153) yv56 ws angular153) 19 1 = true := by decide +kernel
theorem yc153_20 : block (columnOK true (flip 153) yv56 ws angular153) 20 1 = true := by decide +kernel
theorem yc153_21 : block (columnOK true (flip 153) yv56 ws angular153) 21 1 = true := by decide +kernel
theorem yc153_22 : block (columnOK true (flip 153) yv56 ws angular153) 22 1 = true := by decide +kernel
theorem yc153_23 : block (columnOK true (flip 153) yv56 ws angular153) 23 1 = true := by decide +kernel
theorem yc153_24 : block (columnOK true (flip 153) yv56 ws angular153) 24 1 = true := by decide +kernel
theorem yc153_25 : block (columnOK true (flip 153) yv56 ws angular153) 25 1 = true := by decide +kernel
theorem yc153_26 : block (columnOK true (flip 153) yv56 ws angular153) 26 1 = true := by decide +kernel
theorem yc153_27 : block (columnOK true (flip 153) yv56 ws angular153) 27 1 = true := by decide +kernel
theorem yc153_28 : block (columnOK true (flip 153) yv56 ws angular153) 28 1 = true := by decide +kernel
theorem yc153_29 : block (columnOK true (flip 153) yv56 ws angular153) 29 1 = true := by decide +kernel
theorem yc153_30 : block (columnOK true (flip 153) yv56 ws angular153) 30 1 = true := by decide +kernel
theorem yc153_31 : block (columnOK true (flip 153) yv56 ws angular153) 31 1 = true := by decide +kernel
theorem yc153_32 : block (columnOK true (flip 153) yv56 ws angular153) 32 1 = true := by decide +kernel
theorem yc153_33 : block (columnOK true (flip 153) yv56 ws angular153) 33 1 = true := by decide +kernel
theorem yc153_34 : block (columnOK true (flip 153) yv56 ws angular153) 34 1 = true := by decide +kernel
theorem yc153_35 : block (columnOK true (flip 153) yv56 ws angular153) 35 1 = true := by decide +kernel
theorem yc153_36 : block (columnOK true (flip 153) yv56 ws angular153) 36 1 = true := by decide +kernel
theorem yc153_37 : block (columnOK true (flip 153) yv56 ws angular153) 37 1 = true := by decide +kernel
theorem yc153_38 : block (columnOK true (flip 153) yv56 ws angular153) 38 1 = true := by decide +kernel
theorem yc153_39 : block (columnOK true (flip 153) yv56 ws angular153) 39 1 = true := by decide +kernel
theorem yc153_40 : block (columnOK true (flip 153) yv56 ws angular153) 40 1 = true := by decide +kernel
theorem yc153_41 : block (columnOK true (flip 153) yv56 ws angular153) 41 1 = true := by decide +kernel
theorem yc153_42 : block (columnOK true (flip 153) yv56 ws angular153) 42 1 = true := by decide +kernel
theorem yc153_43 : block (columnOK true (flip 153) yv56 ws angular153) 43 1 = true := by decide +kernel
theorem yc153_44 : block (columnOK true (flip 153) yv56 ws angular153) 44 1 = true := by decide +kernel
theorem yc153_45 : block (columnOK true (flip 153) yv56 ws angular153) 45 1 = true := by decide +kernel
theorem yc153_46 : block (columnOK true (flip 153) yv56 ws angular153) 46 1 = true := by decide +kernel
theorem yc153_47 : block (columnOK true (flip 153) yv56 ws angular153) 47 1 = true := by decide +kernel
theorem yc153_48 : block (columnOK true (flip 153) yv56 ws angular153) 48 1 = true := by decide +kernel
theorem yc153_49 : block (columnOK true (flip 153) yv56 ws angular153) 49 1 = true := by decide +kernel
theorem yc153_50 : block (columnOK true (flip 153) yv56 ws angular153) 50 1 = true := by decide +kernel
theorem yc153_51 : block (columnOK true (flip 153) yv56 ws angular153) 51 1 = true := by decide +kernel
theorem yc153_52 : block (columnOK true (flip 153) yv56 ws angular153) 52 1 = true := by decide +kernel
theorem yc153_53 : block (columnOK true (flip 153) yv56 ws angular153) 53 1 = true := by decide +kernel
theorem yc153_54 : block (columnOK true (flip 153) yv56 ws angular153) 54 1 = true := by decide +kernel
theorem yc153_55 : block (columnOK true (flip 153) yv56 ws angular153) 55 1 = true := by decide +kernel
theorem yc153_56 : block (columnOK true (flip 153) yv56 ws angular153) 56 1 = true := by decide +kernel
theorem yc153_57 : block (columnOK true (flip 153) yv56 ws angular153) 57 1 = true := by decide +kernel
theorem yc153_58 : block (columnOK true (flip 153) yv56 ws angular153) 58 1 = true := by decide +kernel
theorem yc153_59 : block (columnOK true (flip 153) yv56 ws angular153) 59 1 = true := by decide +kernel
theorem yc153_60 : block (columnOK true (flip 153) yv56 ws angular153) 60 1 = true := by decide +kernel
theorem yc153 : every (columnOK true (flip 153) yv56 ws angular153) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc153_0 yc153_1 rfl rfl) yc153_2 rfl rfl) yc153_3 rfl rfl) yc153_4 rfl rfl) yc153_5 rfl rfl) yc153_6 rfl rfl) yc153_7 rfl rfl) yc153_8 rfl rfl) yc153_9 rfl rfl) yc153_10 rfl rfl) yc153_11 rfl rfl) yc153_12 rfl rfl) yc153_13 rfl rfl) yc153_14 rfl rfl) yc153_15 rfl rfl) yc153_16 rfl rfl) yc153_17 rfl rfl) yc153_18 rfl rfl) yc153_19 rfl rfl) yc153_20 rfl rfl) yc153_21 rfl rfl) yc153_22 rfl rfl) yc153_23 rfl rfl) yc153_24 rfl rfl) yc153_25 rfl rfl) yc153_26 rfl rfl) yc153_27 rfl rfl) yc153_28 rfl rfl) yc153_29 rfl rfl) yc153_30 rfl rfl) yc153_31 rfl rfl) yc153_32 rfl rfl) yc153_33 rfl rfl) yc153_34 rfl rfl) yc153_35 rfl rfl) yc153_36 rfl rfl) yc153_37 rfl rfl) yc153_38 rfl rfl) yc153_39 rfl rfl) yc153_40 rfl rfl) yc153_41 rfl rfl) yc153_42 rfl rfl) yc153_43 rfl rfl) yc153_44 rfl rfl) yc153_45 rfl rfl) yc153_46 rfl rfl) yc153_47 rfl rfl) yc153_48 rfl rfl) yc153_49 rfl rfl) yc153_50 rfl rfl) yc153_51 rfl rfl) yc153_52 rfl rfl) yc153_53 rfl rfl) yc153_54 rfl rfl) yc153_55 rfl rfl) yc153_56 rfl rfl) yc153_57 rfl rfl) yc153_58 rfl rfl) yc153_59 rfl rfl) yc153_60 rfl rfl)
theorem yl153 : link 1026 true (flip 153) (read b56) yv56 ws angular153 = true :=
  linkFull yt56 yc153 (by decide +kernel)
theorem mid153 : intermediateOK angular153 = true := by decide +kernel
