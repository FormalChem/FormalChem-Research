import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a84 : Data := yReal 84
def b84 : Data := yImag 84
theorem yr84_0 : block (angChecks 84 a84 b84) 0 34 = true := angBlock_to_block 84 a84 b84 0 34 (by decide +kernel)
theorem yr84_1 : block (angChecks 84 a84 b84) 34 34 = true := angBlock_to_block 84 a84 b84 34 34 (by decide +kernel)
theorem yr84_2 : block (angChecks 84 a84 b84) 68 34 = true := angBlock_to_block 84 a84 b84 68 34 (by decide +kernel)
theorem yr84_3 : block (angChecks 84 a84 b84) 102 34 = true := angBlock_to_block 84 a84 b84 102 34 (by decide +kernel)
theorem yr84_4 : block (angChecks 84 a84 b84) 136 34 = true := angBlock_to_block 84 a84 b84 136 34 (by decide +kernel)
theorem yr84_5 : block (angChecks 84 a84 b84) 170 34 = true := angBlock_to_block 84 a84 b84 170 34 (by decide +kernel)
theorem yr84_6 : block (angChecks 84 a84 b84) 204 34 = true := angBlock_to_block 84 a84 b84 204 34 (by decide +kernel)
theorem yr84_7 : block (angChecks 84 a84 b84) 238 34 = true := angBlock_to_block 84 a84 b84 238 34 (by decide +kernel)
theorem yr84_8 : block (angChecks 84 a84 b84) 272 34 = true := angBlock_to_block 84 a84 b84 272 34 (by decide +kernel)
theorem yr84_9 : block (angChecks 84 a84 b84) 306 34 = true := angBlock_to_block 84 a84 b84 306 34 (by decide +kernel)
theorem yr84_10 : block (angChecks 84 a84 b84) 340 34 = true := angBlock_to_block 84 a84 b84 340 34 (by decide +kernel)
theorem yr84_11 : block (angChecks 84 a84 b84) 374 34 = true := angBlock_to_block 84 a84 b84 374 34 (by decide +kernel)
theorem yr84_12 : block (angChecks 84 a84 b84) 408 34 = true := angBlock_to_block 84 a84 b84 408 34 (by decide +kernel)
theorem yr84_13 : block (angChecks 84 a84 b84) 442 34 = true := angBlock_to_block 84 a84 b84 442 34 (by decide +kernel)
theorem yr84_14 : block (angChecks 84 a84 b84) 476 34 = true := angBlock_to_block 84 a84 b84 476 34 (by decide +kernel)
theorem yr84_15 : block (angChecks 84 a84 b84) 510 34 = true := angBlock_to_block 84 a84 b84 510 34 (by decide +kernel)
theorem yr84_16 : block (angChecks 84 a84 b84) 544 34 = true := angBlock_to_block 84 a84 b84 544 34 (by decide +kernel)
theorem yr84_17 : block (angChecks 84 a84 b84) 578 34 = true := angBlock_to_block 84 a84 b84 578 34 (by decide +kernel)
theorem yr84_18 : block (angChecks 84 a84 b84) 612 34 = true := angBlock_to_block 84 a84 b84 612 34 (by decide +kernel)
theorem yr84_19 : block (angChecks 84 a84 b84) 646 34 = true := angBlock_to_block 84 a84 b84 646 34 (by decide +kernel)
theorem yr84_20 : block (angChecks 84 a84 b84) 680 34 = true := angBlock_to_block 84 a84 b84 680 34 (by decide +kernel)
theorem yr84_21 : block (angChecks 84 a84 b84) 714 34 = true := angBlock_to_block 84 a84 b84 714 34 (by decide +kernel)
theorem yr84_22 : block (angChecks 84 a84 b84) 748 34 = true := angBlock_to_block 84 a84 b84 748 34 (by decide +kernel)
theorem yr84_23 : block (angChecks 84 a84 b84) 782 34 = true := angBlock_to_block 84 a84 b84 782 34 (by decide +kernel)
theorem yr84_24 : block (angChecks 84 a84 b84) 816 34 = true := angBlock_to_block 84 a84 b84 816 34 (by decide +kernel)
theorem yr84_25 : block (angChecks 84 a84 b84) 850 34 = true := angBlock_to_block 84 a84 b84 850 34 (by decide +kernel)
theorem yr84_26 : block (angChecks 84 a84 b84) 884 34 = true := angBlock_to_block 84 a84 b84 884 34 (by decide +kernel)
theorem yr84_27 : block (angChecks 84 a84 b84) 918 34 = true := angBlock_to_block 84 a84 b84 918 34 (by decide +kernel)
theorem yr84_28 : block (angChecks 84 a84 b84) 952 34 = true := angBlock_to_block 84 a84 b84 952 34 (by decide +kernel)
theorem yr84_29 : block (angChecks 84 a84 b84) 986 34 = true := angBlock_to_block 84 a84 b84 986 34 (by decide +kernel)
theorem yr84_30 : block (angChecks 84 a84 b84) 1020 6 = true := angBlock_to_block 84 a84 b84 1020 6 (by decide +kernel)
theorem yr84 : angularOK (ycell 84) (read a84) (read b84) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr84_0 yr84_1 rfl rfl) yr84_2 rfl rfl) yr84_3 rfl rfl) yr84_4 rfl rfl) yr84_5 rfl rfl) yr84_6 rfl rfl) yr84_7 rfl rfl) yr84_8 rfl rfl) yr84_9 rfl rfl) yr84_10 rfl rfl) yr84_11 rfl rfl) yr84_12 rfl rfl) yr84_13 rfl rfl) yr84_14 rfl rfl) yr84_15 rfl rfl) yr84_16 rfl rfl) yr84_17 rfl rfl) yr84_18 rfl rfl) yr84_19 rfl rfl) yr84_20 rfl rfl) yr84_21 rfl rfl) yr84_22 rfl rfl) yr84_23 rfl rfl) yr84_24 rfl rfl) yr84_25 rfl rfl) yr84_26 rfl rfl) yr84_27 rfl rfl) yr84_28 rfl rfl) yr84_29 rfl rfl) yr84_30 rfl rfl) (by decide +kernel)

def yv84 : PackedRows := yPacked 84
theorem yt84_0 : block (taylorOK (read b84) yv84) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 0 65 (by decide +kernel)
theorem yt84_1 : block (taylorOK (read b84) yv84) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 65 65 (by decide +kernel)
theorem yt84_2 : block (taylorOK (read b84) yv84) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 130 65 (by decide +kernel)
theorem yt84_3 : block (taylorOK (read b84) yv84) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 195 65 (by decide +kernel)
theorem yt84_4 : block (taylorOK (read b84) yv84) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 260 65 (by decide +kernel)
theorem yt84_5 : block (taylorOK (read b84) yv84) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 325 65 (by decide +kernel)
theorem yt84_6 : block (taylorOK (read b84) yv84) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 390 65 (by decide +kernel)
theorem yt84_7 : block (taylorOK (read b84) yv84) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 455 65 (by decide +kernel)
theorem yt84_8 : block (taylorOK (read b84) yv84) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 520 65 (by decide +kernel)
theorem yt84_9 : block (taylorOK (read b84) yv84) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 585 65 (by decide +kernel)
theorem yt84_10 : block (taylorOK (read b84) yv84) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 650 65 (by decide +kernel)
theorem yt84_11 : block (taylorOK (read b84) yv84) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 715 65 (by decide +kernel)
theorem yt84_12 : block (taylorOK (read b84) yv84) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 780 65 (by decide +kernel)
theorem yt84_13 : block (taylorOK (read b84) yv84) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 845 65 (by decide +kernel)
theorem yt84_14 : block (taylorOK (read b84) yv84) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 910 65 (by decide +kernel)
theorem yt84_15 : block (taylorOK (read b84) yv84) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b84 yv84 975 51 (by decide +kernel)
theorem yt84 : every (taylorOK (read b84) yv84) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt84_0 yt84_1 rfl rfl) yt84_2 rfl rfl) yt84_3 rfl rfl) yt84_4 rfl rfl) yt84_5 rfl rfl) yt84_6 rfl rfl) yt84_7 rfl rfl) yt84_8 rfl rfl) yt84_9 rfl rfl) yt84_10 rfl rfl) yt84_11 rfl rfl) yt84_12 rfl rfl) yt84_13 rfl rfl) yt84_14 rfl rfl) yt84_15 rfl rfl)
theorem yc84_0 : block (columnOK true (flip 84) yv84 ws angular84) 0 1 = true := by decide +kernel
theorem yc84_1 : block (columnOK true (flip 84) yv84 ws angular84) 1 1 = true := by decide +kernel
theorem yc84_2 : block (columnOK true (flip 84) yv84 ws angular84) 2 1 = true := by decide +kernel
theorem yc84_3 : block (columnOK true (flip 84) yv84 ws angular84) 3 1 = true := by decide +kernel
theorem yc84_4 : block (columnOK true (flip 84) yv84 ws angular84) 4 1 = true := by decide +kernel
theorem yc84_5 : block (columnOK true (flip 84) yv84 ws angular84) 5 1 = true := by decide +kernel
theorem yc84_6 : block (columnOK true (flip 84) yv84 ws angular84) 6 1 = true := by decide +kernel
theorem yc84_7 : block (columnOK true (flip 84) yv84 ws angular84) 7 1 = true := by decide +kernel
theorem yc84_8 : block (columnOK true (flip 84) yv84 ws angular84) 8 1 = true := by decide +kernel
theorem yc84_9 : block (columnOK true (flip 84) yv84 ws angular84) 9 1 = true := by decide +kernel
theorem yc84_10 : block (columnOK true (flip 84) yv84 ws angular84) 10 1 = true := by decide +kernel
theorem yc84_11 : block (columnOK true (flip 84) yv84 ws angular84) 11 1 = true := by decide +kernel
theorem yc84_12 : block (columnOK true (flip 84) yv84 ws angular84) 12 1 = true := by decide +kernel
theorem yc84_13 : block (columnOK true (flip 84) yv84 ws angular84) 13 1 = true := by decide +kernel
theorem yc84_14 : block (columnOK true (flip 84) yv84 ws angular84) 14 1 = true := by decide +kernel
theorem yc84_15 : block (columnOK true (flip 84) yv84 ws angular84) 15 1 = true := by decide +kernel
theorem yc84_16 : block (columnOK true (flip 84) yv84 ws angular84) 16 1 = true := by decide +kernel
theorem yc84_17 : block (columnOK true (flip 84) yv84 ws angular84) 17 1 = true := by decide +kernel
theorem yc84_18 : block (columnOK true (flip 84) yv84 ws angular84) 18 1 = true := by decide +kernel
theorem yc84_19 : block (columnOK true (flip 84) yv84 ws angular84) 19 1 = true := by decide +kernel
theorem yc84_20 : block (columnOK true (flip 84) yv84 ws angular84) 20 1 = true := by decide +kernel
theorem yc84_21 : block (columnOK true (flip 84) yv84 ws angular84) 21 1 = true := by decide +kernel
theorem yc84_22 : block (columnOK true (flip 84) yv84 ws angular84) 22 1 = true := by decide +kernel
theorem yc84_23 : block (columnOK true (flip 84) yv84 ws angular84) 23 1 = true := by decide +kernel
theorem yc84_24 : block (columnOK true (flip 84) yv84 ws angular84) 24 1 = true := by decide +kernel
theorem yc84_25 : block (columnOK true (flip 84) yv84 ws angular84) 25 1 = true := by decide +kernel
theorem yc84_26 : block (columnOK true (flip 84) yv84 ws angular84) 26 1 = true := by decide +kernel
theorem yc84_27 : block (columnOK true (flip 84) yv84 ws angular84) 27 1 = true := by decide +kernel
theorem yc84_28 : block (columnOK true (flip 84) yv84 ws angular84) 28 1 = true := by decide +kernel
theorem yc84_29 : block (columnOK true (flip 84) yv84 ws angular84) 29 1 = true := by decide +kernel
theorem yc84_30 : block (columnOK true (flip 84) yv84 ws angular84) 30 1 = true := by decide +kernel
theorem yc84_31 : block (columnOK true (flip 84) yv84 ws angular84) 31 1 = true := by decide +kernel
theorem yc84_32 : block (columnOK true (flip 84) yv84 ws angular84) 32 1 = true := by decide +kernel
theorem yc84_33 : block (columnOK true (flip 84) yv84 ws angular84) 33 1 = true := by decide +kernel
theorem yc84_34 : block (columnOK true (flip 84) yv84 ws angular84) 34 1 = true := by decide +kernel
theorem yc84_35 : block (columnOK true (flip 84) yv84 ws angular84) 35 1 = true := by decide +kernel
theorem yc84_36 : block (columnOK true (flip 84) yv84 ws angular84) 36 1 = true := by decide +kernel
theorem yc84_37 : block (columnOK true (flip 84) yv84 ws angular84) 37 1 = true := by decide +kernel
theorem yc84_38 : block (columnOK true (flip 84) yv84 ws angular84) 38 1 = true := by decide +kernel
theorem yc84_39 : block (columnOK true (flip 84) yv84 ws angular84) 39 1 = true := by decide +kernel
theorem yc84_40 : block (columnOK true (flip 84) yv84 ws angular84) 40 1 = true := by decide +kernel
theorem yc84_41 : block (columnOK true (flip 84) yv84 ws angular84) 41 1 = true := by decide +kernel
theorem yc84_42 : block (columnOK true (flip 84) yv84 ws angular84) 42 1 = true := by decide +kernel
theorem yc84_43 : block (columnOK true (flip 84) yv84 ws angular84) 43 1 = true := by decide +kernel
theorem yc84_44 : block (columnOK true (flip 84) yv84 ws angular84) 44 1 = true := by decide +kernel
theorem yc84_45 : block (columnOK true (flip 84) yv84 ws angular84) 45 1 = true := by decide +kernel
theorem yc84_46 : block (columnOK true (flip 84) yv84 ws angular84) 46 1 = true := by decide +kernel
theorem yc84_47 : block (columnOK true (flip 84) yv84 ws angular84) 47 1 = true := by decide +kernel
theorem yc84_48 : block (columnOK true (flip 84) yv84 ws angular84) 48 1 = true := by decide +kernel
theorem yc84_49 : block (columnOK true (flip 84) yv84 ws angular84) 49 1 = true := by decide +kernel
theorem yc84_50 : block (columnOK true (flip 84) yv84 ws angular84) 50 1 = true := by decide +kernel
theorem yc84_51 : block (columnOK true (flip 84) yv84 ws angular84) 51 1 = true := by decide +kernel
theorem yc84_52 : block (columnOK true (flip 84) yv84 ws angular84) 52 1 = true := by decide +kernel
theorem yc84_53 : block (columnOK true (flip 84) yv84 ws angular84) 53 1 = true := by decide +kernel
theorem yc84_54 : block (columnOK true (flip 84) yv84 ws angular84) 54 1 = true := by decide +kernel
theorem yc84_55 : block (columnOK true (flip 84) yv84 ws angular84) 55 1 = true := by decide +kernel
theorem yc84_56 : block (columnOK true (flip 84) yv84 ws angular84) 56 1 = true := by decide +kernel
theorem yc84_57 : block (columnOK true (flip 84) yv84 ws angular84) 57 1 = true := by decide +kernel
theorem yc84_58 : block (columnOK true (flip 84) yv84 ws angular84) 58 1 = true := by decide +kernel
theorem yc84_59 : block (columnOK true (flip 84) yv84 ws angular84) 59 1 = true := by decide +kernel
theorem yc84_60 : block (columnOK true (flip 84) yv84 ws angular84) 60 1 = true := by decide +kernel
theorem yc84 : every (columnOK true (flip 84) yv84 ws angular84) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc84_0 yc84_1 rfl rfl) yc84_2 rfl rfl) yc84_3 rfl rfl) yc84_4 rfl rfl) yc84_5 rfl rfl) yc84_6 rfl rfl) yc84_7 rfl rfl) yc84_8 rfl rfl) yc84_9 rfl rfl) yc84_10 rfl rfl) yc84_11 rfl rfl) yc84_12 rfl rfl) yc84_13 rfl rfl) yc84_14 rfl rfl) yc84_15 rfl rfl) yc84_16 rfl rfl) yc84_17 rfl rfl) yc84_18 rfl rfl) yc84_19 rfl rfl) yc84_20 rfl rfl) yc84_21 rfl rfl) yc84_22 rfl rfl) yc84_23 rfl rfl) yc84_24 rfl rfl) yc84_25 rfl rfl) yc84_26 rfl rfl) yc84_27 rfl rfl) yc84_28 rfl rfl) yc84_29 rfl rfl) yc84_30 rfl rfl) yc84_31 rfl rfl) yc84_32 rfl rfl) yc84_33 rfl rfl) yc84_34 rfl rfl) yc84_35 rfl rfl) yc84_36 rfl rfl) yc84_37 rfl rfl) yc84_38 rfl rfl) yc84_39 rfl rfl) yc84_40 rfl rfl) yc84_41 rfl rfl) yc84_42 rfl rfl) yc84_43 rfl rfl) yc84_44 rfl rfl) yc84_45 rfl rfl) yc84_46 rfl rfl) yc84_47 rfl rfl) yc84_48 rfl rfl) yc84_49 rfl rfl) yc84_50 rfl rfl) yc84_51 rfl rfl) yc84_52 rfl rfl) yc84_53 rfl rfl) yc84_54 rfl rfl) yc84_55 rfl rfl) yc84_56 rfl rfl) yc84_57 rfl rfl) yc84_58 rfl rfl) yc84_59 rfl rfl) yc84_60 rfl rfl)
theorem yl84 : link 1026 true (flip 84) (read b84) yv84 ws angular84 = true :=
  linkFull yt84 yc84 (by decide +kernel)
theorem mid84 : intermediateOK angular84 = true := by decide +kernel
theorem yc181_0 : block (columnOK true (flip 181) yv84 ws angular181) 0 1 = true := by decide +kernel
theorem yc181_1 : block (columnOK true (flip 181) yv84 ws angular181) 1 1 = true := by decide +kernel
theorem yc181_2 : block (columnOK true (flip 181) yv84 ws angular181) 2 1 = true := by decide +kernel
theorem yc181_3 : block (columnOK true (flip 181) yv84 ws angular181) 3 1 = true := by decide +kernel
theorem yc181_4 : block (columnOK true (flip 181) yv84 ws angular181) 4 1 = true := by decide +kernel
theorem yc181_5 : block (columnOK true (flip 181) yv84 ws angular181) 5 1 = true := by decide +kernel
theorem yc181_6 : block (columnOK true (flip 181) yv84 ws angular181) 6 1 = true := by decide +kernel
theorem yc181_7 : block (columnOK true (flip 181) yv84 ws angular181) 7 1 = true := by decide +kernel
theorem yc181_8 : block (columnOK true (flip 181) yv84 ws angular181) 8 1 = true := by decide +kernel
theorem yc181_9 : block (columnOK true (flip 181) yv84 ws angular181) 9 1 = true := by decide +kernel
theorem yc181_10 : block (columnOK true (flip 181) yv84 ws angular181) 10 1 = true := by decide +kernel
theorem yc181_11 : block (columnOK true (flip 181) yv84 ws angular181) 11 1 = true := by decide +kernel
theorem yc181_12 : block (columnOK true (flip 181) yv84 ws angular181) 12 1 = true := by decide +kernel
theorem yc181_13 : block (columnOK true (flip 181) yv84 ws angular181) 13 1 = true := by decide +kernel
theorem yc181_14 : block (columnOK true (flip 181) yv84 ws angular181) 14 1 = true := by decide +kernel
theorem yc181_15 : block (columnOK true (flip 181) yv84 ws angular181) 15 1 = true := by decide +kernel
theorem yc181_16 : block (columnOK true (flip 181) yv84 ws angular181) 16 1 = true := by decide +kernel
theorem yc181_17 : block (columnOK true (flip 181) yv84 ws angular181) 17 1 = true := by decide +kernel
theorem yc181_18 : block (columnOK true (flip 181) yv84 ws angular181) 18 1 = true := by decide +kernel
theorem yc181_19 : block (columnOK true (flip 181) yv84 ws angular181) 19 1 = true := by decide +kernel
theorem yc181_20 : block (columnOK true (flip 181) yv84 ws angular181) 20 1 = true := by decide +kernel
theorem yc181_21 : block (columnOK true (flip 181) yv84 ws angular181) 21 1 = true := by decide +kernel
theorem yc181_22 : block (columnOK true (flip 181) yv84 ws angular181) 22 1 = true := by decide +kernel
theorem yc181_23 : block (columnOK true (flip 181) yv84 ws angular181) 23 1 = true := by decide +kernel
theorem yc181_24 : block (columnOK true (flip 181) yv84 ws angular181) 24 1 = true := by decide +kernel
theorem yc181_25 : block (columnOK true (flip 181) yv84 ws angular181) 25 1 = true := by decide +kernel
theorem yc181_26 : block (columnOK true (flip 181) yv84 ws angular181) 26 1 = true := by decide +kernel
theorem yc181_27 : block (columnOK true (flip 181) yv84 ws angular181) 27 1 = true := by decide +kernel
theorem yc181_28 : block (columnOK true (flip 181) yv84 ws angular181) 28 1 = true := by decide +kernel
theorem yc181_29 : block (columnOK true (flip 181) yv84 ws angular181) 29 1 = true := by decide +kernel
theorem yc181_30 : block (columnOK true (flip 181) yv84 ws angular181) 30 1 = true := by decide +kernel
theorem yc181_31 : block (columnOK true (flip 181) yv84 ws angular181) 31 1 = true := by decide +kernel
theorem yc181_32 : block (columnOK true (flip 181) yv84 ws angular181) 32 1 = true := by decide +kernel
theorem yc181_33 : block (columnOK true (flip 181) yv84 ws angular181) 33 1 = true := by decide +kernel
theorem yc181_34 : block (columnOK true (flip 181) yv84 ws angular181) 34 1 = true := by decide +kernel
theorem yc181_35 : block (columnOK true (flip 181) yv84 ws angular181) 35 1 = true := by decide +kernel
theorem yc181_36 : block (columnOK true (flip 181) yv84 ws angular181) 36 1 = true := by decide +kernel
theorem yc181_37 : block (columnOK true (flip 181) yv84 ws angular181) 37 1 = true := by decide +kernel
theorem yc181_38 : block (columnOK true (flip 181) yv84 ws angular181) 38 1 = true := by decide +kernel
theorem yc181_39 : block (columnOK true (flip 181) yv84 ws angular181) 39 1 = true := by decide +kernel
theorem yc181_40 : block (columnOK true (flip 181) yv84 ws angular181) 40 1 = true := by decide +kernel
theorem yc181_41 : block (columnOK true (flip 181) yv84 ws angular181) 41 1 = true := by decide +kernel
theorem yc181_42 : block (columnOK true (flip 181) yv84 ws angular181) 42 1 = true := by decide +kernel
theorem yc181_43 : block (columnOK true (flip 181) yv84 ws angular181) 43 1 = true := by decide +kernel
theorem yc181_44 : block (columnOK true (flip 181) yv84 ws angular181) 44 1 = true := by decide +kernel
theorem yc181_45 : block (columnOK true (flip 181) yv84 ws angular181) 45 1 = true := by decide +kernel
theorem yc181_46 : block (columnOK true (flip 181) yv84 ws angular181) 46 1 = true := by decide +kernel
theorem yc181_47 : block (columnOK true (flip 181) yv84 ws angular181) 47 1 = true := by decide +kernel
theorem yc181_48 : block (columnOK true (flip 181) yv84 ws angular181) 48 1 = true := by decide +kernel
theorem yc181_49 : block (columnOK true (flip 181) yv84 ws angular181) 49 1 = true := by decide +kernel
theorem yc181_50 : block (columnOK true (flip 181) yv84 ws angular181) 50 1 = true := by decide +kernel
theorem yc181_51 : block (columnOK true (flip 181) yv84 ws angular181) 51 1 = true := by decide +kernel
theorem yc181_52 : block (columnOK true (flip 181) yv84 ws angular181) 52 1 = true := by decide +kernel
theorem yc181_53 : block (columnOK true (flip 181) yv84 ws angular181) 53 1 = true := by decide +kernel
theorem yc181_54 : block (columnOK true (flip 181) yv84 ws angular181) 54 1 = true := by decide +kernel
theorem yc181_55 : block (columnOK true (flip 181) yv84 ws angular181) 55 1 = true := by decide +kernel
theorem yc181_56 : block (columnOK true (flip 181) yv84 ws angular181) 56 1 = true := by decide +kernel
theorem yc181_57 : block (columnOK true (flip 181) yv84 ws angular181) 57 1 = true := by decide +kernel
theorem yc181_58 : block (columnOK true (flip 181) yv84 ws angular181) 58 1 = true := by decide +kernel
theorem yc181_59 : block (columnOK true (flip 181) yv84 ws angular181) 59 1 = true := by decide +kernel
theorem yc181_60 : block (columnOK true (flip 181) yv84 ws angular181) 60 1 = true := by decide +kernel
theorem yc181 : every (columnOK true (flip 181) yv84 ws angular181) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc181_0 yc181_1 rfl rfl) yc181_2 rfl rfl) yc181_3 rfl rfl) yc181_4 rfl rfl) yc181_5 rfl rfl) yc181_6 rfl rfl) yc181_7 rfl rfl) yc181_8 rfl rfl) yc181_9 rfl rfl) yc181_10 rfl rfl) yc181_11 rfl rfl) yc181_12 rfl rfl) yc181_13 rfl rfl) yc181_14 rfl rfl) yc181_15 rfl rfl) yc181_16 rfl rfl) yc181_17 rfl rfl) yc181_18 rfl rfl) yc181_19 rfl rfl) yc181_20 rfl rfl) yc181_21 rfl rfl) yc181_22 rfl rfl) yc181_23 rfl rfl) yc181_24 rfl rfl) yc181_25 rfl rfl) yc181_26 rfl rfl) yc181_27 rfl rfl) yc181_28 rfl rfl) yc181_29 rfl rfl) yc181_30 rfl rfl) yc181_31 rfl rfl) yc181_32 rfl rfl) yc181_33 rfl rfl) yc181_34 rfl rfl) yc181_35 rfl rfl) yc181_36 rfl rfl) yc181_37 rfl rfl) yc181_38 rfl rfl) yc181_39 rfl rfl) yc181_40 rfl rfl) yc181_41 rfl rfl) yc181_42 rfl rfl) yc181_43 rfl rfl) yc181_44 rfl rfl) yc181_45 rfl rfl) yc181_46 rfl rfl) yc181_47 rfl rfl) yc181_48 rfl rfl) yc181_49 rfl rfl) yc181_50 rfl rfl) yc181_51 rfl rfl) yc181_52 rfl rfl) yc181_53 rfl rfl) yc181_54 rfl rfl) yc181_55 rfl rfl) yc181_56 rfl rfl) yc181_57 rfl rfl) yc181_58 rfl rfl) yc181_59 rfl rfl) yc181_60 rfl rfl)
theorem yl181 : link 1026 true (flip 181) (read b84) yv84 ws angular181 = true :=
  linkFull yt84 yc181 (by decide +kernel)
theorem mid181 : intermediateOK angular181 = true := by decide +kernel
