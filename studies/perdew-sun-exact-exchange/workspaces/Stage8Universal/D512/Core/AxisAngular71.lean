import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a71 : Data := yReal 71
def b71 : Data := yImag 71
theorem yr71_0 : block (angChecks 71 a71 b71) 0 34 = true := angBlock_to_block 71 a71 b71 0 34 (by decide +kernel)
theorem yr71_1 : block (angChecks 71 a71 b71) 34 34 = true := angBlock_to_block 71 a71 b71 34 34 (by decide +kernel)
theorem yr71_2 : block (angChecks 71 a71 b71) 68 34 = true := angBlock_to_block 71 a71 b71 68 34 (by decide +kernel)
theorem yr71_3 : block (angChecks 71 a71 b71) 102 34 = true := angBlock_to_block 71 a71 b71 102 34 (by decide +kernel)
theorem yr71_4 : block (angChecks 71 a71 b71) 136 34 = true := angBlock_to_block 71 a71 b71 136 34 (by decide +kernel)
theorem yr71_5 : block (angChecks 71 a71 b71) 170 34 = true := angBlock_to_block 71 a71 b71 170 34 (by decide +kernel)
theorem yr71_6 : block (angChecks 71 a71 b71) 204 34 = true := angBlock_to_block 71 a71 b71 204 34 (by decide +kernel)
theorem yr71_7 : block (angChecks 71 a71 b71) 238 34 = true := angBlock_to_block 71 a71 b71 238 34 (by decide +kernel)
theorem yr71_8 : block (angChecks 71 a71 b71) 272 34 = true := angBlock_to_block 71 a71 b71 272 34 (by decide +kernel)
theorem yr71_9 : block (angChecks 71 a71 b71) 306 34 = true := angBlock_to_block 71 a71 b71 306 34 (by decide +kernel)
theorem yr71_10 : block (angChecks 71 a71 b71) 340 34 = true := angBlock_to_block 71 a71 b71 340 34 (by decide +kernel)
theorem yr71_11 : block (angChecks 71 a71 b71) 374 34 = true := angBlock_to_block 71 a71 b71 374 34 (by decide +kernel)
theorem yr71_12 : block (angChecks 71 a71 b71) 408 34 = true := angBlock_to_block 71 a71 b71 408 34 (by decide +kernel)
theorem yr71_13 : block (angChecks 71 a71 b71) 442 34 = true := angBlock_to_block 71 a71 b71 442 34 (by decide +kernel)
theorem yr71_14 : block (angChecks 71 a71 b71) 476 34 = true := angBlock_to_block 71 a71 b71 476 34 (by decide +kernel)
theorem yr71_15 : block (angChecks 71 a71 b71) 510 34 = true := angBlock_to_block 71 a71 b71 510 34 (by decide +kernel)
theorem yr71_16 : block (angChecks 71 a71 b71) 544 34 = true := angBlock_to_block 71 a71 b71 544 34 (by decide +kernel)
theorem yr71_17 : block (angChecks 71 a71 b71) 578 34 = true := angBlock_to_block 71 a71 b71 578 34 (by decide +kernel)
theorem yr71_18 : block (angChecks 71 a71 b71) 612 34 = true := angBlock_to_block 71 a71 b71 612 34 (by decide +kernel)
theorem yr71_19 : block (angChecks 71 a71 b71) 646 34 = true := angBlock_to_block 71 a71 b71 646 34 (by decide +kernel)
theorem yr71_20 : block (angChecks 71 a71 b71) 680 34 = true := angBlock_to_block 71 a71 b71 680 34 (by decide +kernel)
theorem yr71_21 : block (angChecks 71 a71 b71) 714 34 = true := angBlock_to_block 71 a71 b71 714 34 (by decide +kernel)
theorem yr71_22 : block (angChecks 71 a71 b71) 748 34 = true := angBlock_to_block 71 a71 b71 748 34 (by decide +kernel)
theorem yr71_23 : block (angChecks 71 a71 b71) 782 34 = true := angBlock_to_block 71 a71 b71 782 34 (by decide +kernel)
theorem yr71_24 : block (angChecks 71 a71 b71) 816 34 = true := angBlock_to_block 71 a71 b71 816 34 (by decide +kernel)
theorem yr71_25 : block (angChecks 71 a71 b71) 850 34 = true := angBlock_to_block 71 a71 b71 850 34 (by decide +kernel)
theorem yr71_26 : block (angChecks 71 a71 b71) 884 34 = true := angBlock_to_block 71 a71 b71 884 34 (by decide +kernel)
theorem yr71_27 : block (angChecks 71 a71 b71) 918 34 = true := angBlock_to_block 71 a71 b71 918 34 (by decide +kernel)
theorem yr71_28 : block (angChecks 71 a71 b71) 952 34 = true := angBlock_to_block 71 a71 b71 952 34 (by decide +kernel)
theorem yr71_29 : block (angChecks 71 a71 b71) 986 34 = true := angBlock_to_block 71 a71 b71 986 34 (by decide +kernel)
theorem yr71_30 : block (angChecks 71 a71 b71) 1020 6 = true := angBlock_to_block 71 a71 b71 1020 6 (by decide +kernel)
theorem yr71 : angularOK (ycell 71) (read a71) (read b71) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr71_0 yr71_1 rfl rfl) yr71_2 rfl rfl) yr71_3 rfl rfl) yr71_4 rfl rfl) yr71_5 rfl rfl) yr71_6 rfl rfl) yr71_7 rfl rfl) yr71_8 rfl rfl) yr71_9 rfl rfl) yr71_10 rfl rfl) yr71_11 rfl rfl) yr71_12 rfl rfl) yr71_13 rfl rfl) yr71_14 rfl rfl) yr71_15 rfl rfl) yr71_16 rfl rfl) yr71_17 rfl rfl) yr71_18 rfl rfl) yr71_19 rfl rfl) yr71_20 rfl rfl) yr71_21 rfl rfl) yr71_22 rfl rfl) yr71_23 rfl rfl) yr71_24 rfl rfl) yr71_25 rfl rfl) yr71_26 rfl rfl) yr71_27 rfl rfl) yr71_28 rfl rfl) yr71_29 rfl rfl) yr71_30 rfl rfl) (by decide +kernel)

def yv71 : PackedRows := yPacked 71
theorem yt71_0 : block (taylorOK (read b71) yv71) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 0 65 (by decide +kernel)
theorem yt71_1 : block (taylorOK (read b71) yv71) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 65 65 (by decide +kernel)
theorem yt71_2 : block (taylorOK (read b71) yv71) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 130 65 (by decide +kernel)
theorem yt71_3 : block (taylorOK (read b71) yv71) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 195 65 (by decide +kernel)
theorem yt71_4 : block (taylorOK (read b71) yv71) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 260 65 (by decide +kernel)
theorem yt71_5 : block (taylorOK (read b71) yv71) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 325 65 (by decide +kernel)
theorem yt71_6 : block (taylorOK (read b71) yv71) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 390 65 (by decide +kernel)
theorem yt71_7 : block (taylorOK (read b71) yv71) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 455 65 (by decide +kernel)
theorem yt71_8 : block (taylorOK (read b71) yv71) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 520 65 (by decide +kernel)
theorem yt71_9 : block (taylorOK (read b71) yv71) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 585 65 (by decide +kernel)
theorem yt71_10 : block (taylorOK (read b71) yv71) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 650 65 (by decide +kernel)
theorem yt71_11 : block (taylorOK (read b71) yv71) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 715 65 (by decide +kernel)
theorem yt71_12 : block (taylorOK (read b71) yv71) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 780 65 (by decide +kernel)
theorem yt71_13 : block (taylorOK (read b71) yv71) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 845 65 (by decide +kernel)
theorem yt71_14 : block (taylorOK (read b71) yv71) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 910 65 (by decide +kernel)
theorem yt71_15 : block (taylorOK (read b71) yv71) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b71 yv71 975 51 (by decide +kernel)
theorem yt71 : every (taylorOK (read b71) yv71) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt71_0 yt71_1 rfl rfl) yt71_2 rfl rfl) yt71_3 rfl rfl) yt71_4 rfl rfl) yt71_5 rfl rfl) yt71_6 rfl rfl) yt71_7 rfl rfl) yt71_8 rfl rfl) yt71_9 rfl rfl) yt71_10 rfl rfl) yt71_11 rfl rfl) yt71_12 rfl rfl) yt71_13 rfl rfl) yt71_14 rfl rfl) yt71_15 rfl rfl)
theorem yc71_0 : block (columnOK true (flip 71) yv71 ws angular71) 0 1 = true := by decide +kernel
theorem yc71_1 : block (columnOK true (flip 71) yv71 ws angular71) 1 1 = true := by decide +kernel
theorem yc71_2 : block (columnOK true (flip 71) yv71 ws angular71) 2 1 = true := by decide +kernel
theorem yc71_3 : block (columnOK true (flip 71) yv71 ws angular71) 3 1 = true := by decide +kernel
theorem yc71_4 : block (columnOK true (flip 71) yv71 ws angular71) 4 1 = true := by decide +kernel
theorem yc71_5 : block (columnOK true (flip 71) yv71 ws angular71) 5 1 = true := by decide +kernel
theorem yc71_6 : block (columnOK true (flip 71) yv71 ws angular71) 6 1 = true := by decide +kernel
theorem yc71_7 : block (columnOK true (flip 71) yv71 ws angular71) 7 1 = true := by decide +kernel
theorem yc71_8 : block (columnOK true (flip 71) yv71 ws angular71) 8 1 = true := by decide +kernel
theorem yc71_9 : block (columnOK true (flip 71) yv71 ws angular71) 9 1 = true := by decide +kernel
theorem yc71_10 : block (columnOK true (flip 71) yv71 ws angular71) 10 1 = true := by decide +kernel
theorem yc71_11 : block (columnOK true (flip 71) yv71 ws angular71) 11 1 = true := by decide +kernel
theorem yc71_12 : block (columnOK true (flip 71) yv71 ws angular71) 12 1 = true := by decide +kernel
theorem yc71_13 : block (columnOK true (flip 71) yv71 ws angular71) 13 1 = true := by decide +kernel
theorem yc71_14 : block (columnOK true (flip 71) yv71 ws angular71) 14 1 = true := by decide +kernel
theorem yc71_15 : block (columnOK true (flip 71) yv71 ws angular71) 15 1 = true := by decide +kernel
theorem yc71_16 : block (columnOK true (flip 71) yv71 ws angular71) 16 1 = true := by decide +kernel
theorem yc71_17 : block (columnOK true (flip 71) yv71 ws angular71) 17 1 = true := by decide +kernel
theorem yc71_18 : block (columnOK true (flip 71) yv71 ws angular71) 18 1 = true := by decide +kernel
theorem yc71_19 : block (columnOK true (flip 71) yv71 ws angular71) 19 1 = true := by decide +kernel
theorem yc71_20 : block (columnOK true (flip 71) yv71 ws angular71) 20 1 = true := by decide +kernel
theorem yc71_21 : block (columnOK true (flip 71) yv71 ws angular71) 21 1 = true := by decide +kernel
theorem yc71_22 : block (columnOK true (flip 71) yv71 ws angular71) 22 1 = true := by decide +kernel
theorem yc71_23 : block (columnOK true (flip 71) yv71 ws angular71) 23 1 = true := by decide +kernel
theorem yc71_24 : block (columnOK true (flip 71) yv71 ws angular71) 24 1 = true := by decide +kernel
theorem yc71_25 : block (columnOK true (flip 71) yv71 ws angular71) 25 1 = true := by decide +kernel
theorem yc71_26 : block (columnOK true (flip 71) yv71 ws angular71) 26 1 = true := by decide +kernel
theorem yc71_27 : block (columnOK true (flip 71) yv71 ws angular71) 27 1 = true := by decide +kernel
theorem yc71_28 : block (columnOK true (flip 71) yv71 ws angular71) 28 1 = true := by decide +kernel
theorem yc71_29 : block (columnOK true (flip 71) yv71 ws angular71) 29 1 = true := by decide +kernel
theorem yc71_30 : block (columnOK true (flip 71) yv71 ws angular71) 30 1 = true := by decide +kernel
theorem yc71_31 : block (columnOK true (flip 71) yv71 ws angular71) 31 1 = true := by decide +kernel
theorem yc71_32 : block (columnOK true (flip 71) yv71 ws angular71) 32 1 = true := by decide +kernel
theorem yc71_33 : block (columnOK true (flip 71) yv71 ws angular71) 33 1 = true := by decide +kernel
theorem yc71_34 : block (columnOK true (flip 71) yv71 ws angular71) 34 1 = true := by decide +kernel
theorem yc71_35 : block (columnOK true (flip 71) yv71 ws angular71) 35 1 = true := by decide +kernel
theorem yc71_36 : block (columnOK true (flip 71) yv71 ws angular71) 36 1 = true := by decide +kernel
theorem yc71_37 : block (columnOK true (flip 71) yv71 ws angular71) 37 1 = true := by decide +kernel
theorem yc71_38 : block (columnOK true (flip 71) yv71 ws angular71) 38 1 = true := by decide +kernel
theorem yc71_39 : block (columnOK true (flip 71) yv71 ws angular71) 39 1 = true := by decide +kernel
theorem yc71_40 : block (columnOK true (flip 71) yv71 ws angular71) 40 1 = true := by decide +kernel
theorem yc71_41 : block (columnOK true (flip 71) yv71 ws angular71) 41 1 = true := by decide +kernel
theorem yc71_42 : block (columnOK true (flip 71) yv71 ws angular71) 42 1 = true := by decide +kernel
theorem yc71_43 : block (columnOK true (flip 71) yv71 ws angular71) 43 1 = true := by decide +kernel
theorem yc71_44 : block (columnOK true (flip 71) yv71 ws angular71) 44 1 = true := by decide +kernel
theorem yc71_45 : block (columnOK true (flip 71) yv71 ws angular71) 45 1 = true := by decide +kernel
theorem yc71_46 : block (columnOK true (flip 71) yv71 ws angular71) 46 1 = true := by decide +kernel
theorem yc71_47 : block (columnOK true (flip 71) yv71 ws angular71) 47 1 = true := by decide +kernel
theorem yc71_48 : block (columnOK true (flip 71) yv71 ws angular71) 48 1 = true := by decide +kernel
theorem yc71_49 : block (columnOK true (flip 71) yv71 ws angular71) 49 1 = true := by decide +kernel
theorem yc71_50 : block (columnOK true (flip 71) yv71 ws angular71) 50 1 = true := by decide +kernel
theorem yc71_51 : block (columnOK true (flip 71) yv71 ws angular71) 51 1 = true := by decide +kernel
theorem yc71_52 : block (columnOK true (flip 71) yv71 ws angular71) 52 1 = true := by decide +kernel
theorem yc71_53 : block (columnOK true (flip 71) yv71 ws angular71) 53 1 = true := by decide +kernel
theorem yc71_54 : block (columnOK true (flip 71) yv71 ws angular71) 54 1 = true := by decide +kernel
theorem yc71_55 : block (columnOK true (flip 71) yv71 ws angular71) 55 1 = true := by decide +kernel
theorem yc71_56 : block (columnOK true (flip 71) yv71 ws angular71) 56 1 = true := by decide +kernel
theorem yc71_57 : block (columnOK true (flip 71) yv71 ws angular71) 57 1 = true := by decide +kernel
theorem yc71_58 : block (columnOK true (flip 71) yv71 ws angular71) 58 1 = true := by decide +kernel
theorem yc71_59 : block (columnOK true (flip 71) yv71 ws angular71) 59 1 = true := by decide +kernel
theorem yc71_60 : block (columnOK true (flip 71) yv71 ws angular71) 60 1 = true := by decide +kernel
theorem yc71 : every (columnOK true (flip 71) yv71 ws angular71) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc71_0 yc71_1 rfl rfl) yc71_2 rfl rfl) yc71_3 rfl rfl) yc71_4 rfl rfl) yc71_5 rfl rfl) yc71_6 rfl rfl) yc71_7 rfl rfl) yc71_8 rfl rfl) yc71_9 rfl rfl) yc71_10 rfl rfl) yc71_11 rfl rfl) yc71_12 rfl rfl) yc71_13 rfl rfl) yc71_14 rfl rfl) yc71_15 rfl rfl) yc71_16 rfl rfl) yc71_17 rfl rfl) yc71_18 rfl rfl) yc71_19 rfl rfl) yc71_20 rfl rfl) yc71_21 rfl rfl) yc71_22 rfl rfl) yc71_23 rfl rfl) yc71_24 rfl rfl) yc71_25 rfl rfl) yc71_26 rfl rfl) yc71_27 rfl rfl) yc71_28 rfl rfl) yc71_29 rfl rfl) yc71_30 rfl rfl) yc71_31 rfl rfl) yc71_32 rfl rfl) yc71_33 rfl rfl) yc71_34 rfl rfl) yc71_35 rfl rfl) yc71_36 rfl rfl) yc71_37 rfl rfl) yc71_38 rfl rfl) yc71_39 rfl rfl) yc71_40 rfl rfl) yc71_41 rfl rfl) yc71_42 rfl rfl) yc71_43 rfl rfl) yc71_44 rfl rfl) yc71_45 rfl rfl) yc71_46 rfl rfl) yc71_47 rfl rfl) yc71_48 rfl rfl) yc71_49 rfl rfl) yc71_50 rfl rfl) yc71_51 rfl rfl) yc71_52 rfl rfl) yc71_53 rfl rfl) yc71_54 rfl rfl) yc71_55 rfl rfl) yc71_56 rfl rfl) yc71_57 rfl rfl) yc71_58 rfl rfl) yc71_59 rfl rfl) yc71_60 rfl rfl)
theorem yl71 : link 1026 true (flip 71) (read b71) yv71 ws angular71 = true :=
  linkFull yt71 yc71 (by decide +kernel)
theorem mid71 : intermediateOK angular71 = true := by decide +kernel
theorem yc168_0 : block (columnOK true (flip 168) yv71 ws angular168) 0 1 = true := by decide +kernel
theorem yc168_1 : block (columnOK true (flip 168) yv71 ws angular168) 1 1 = true := by decide +kernel
theorem yc168_2 : block (columnOK true (flip 168) yv71 ws angular168) 2 1 = true := by decide +kernel
theorem yc168_3 : block (columnOK true (flip 168) yv71 ws angular168) 3 1 = true := by decide +kernel
theorem yc168_4 : block (columnOK true (flip 168) yv71 ws angular168) 4 1 = true := by decide +kernel
theorem yc168_5 : block (columnOK true (flip 168) yv71 ws angular168) 5 1 = true := by decide +kernel
theorem yc168_6 : block (columnOK true (flip 168) yv71 ws angular168) 6 1 = true := by decide +kernel
theorem yc168_7 : block (columnOK true (flip 168) yv71 ws angular168) 7 1 = true := by decide +kernel
theorem yc168_8 : block (columnOK true (flip 168) yv71 ws angular168) 8 1 = true := by decide +kernel
theorem yc168_9 : block (columnOK true (flip 168) yv71 ws angular168) 9 1 = true := by decide +kernel
theorem yc168_10 : block (columnOK true (flip 168) yv71 ws angular168) 10 1 = true := by decide +kernel
theorem yc168_11 : block (columnOK true (flip 168) yv71 ws angular168) 11 1 = true := by decide +kernel
theorem yc168_12 : block (columnOK true (flip 168) yv71 ws angular168) 12 1 = true := by decide +kernel
theorem yc168_13 : block (columnOK true (flip 168) yv71 ws angular168) 13 1 = true := by decide +kernel
theorem yc168_14 : block (columnOK true (flip 168) yv71 ws angular168) 14 1 = true := by decide +kernel
theorem yc168_15 : block (columnOK true (flip 168) yv71 ws angular168) 15 1 = true := by decide +kernel
theorem yc168_16 : block (columnOK true (flip 168) yv71 ws angular168) 16 1 = true := by decide +kernel
theorem yc168_17 : block (columnOK true (flip 168) yv71 ws angular168) 17 1 = true := by decide +kernel
theorem yc168_18 : block (columnOK true (flip 168) yv71 ws angular168) 18 1 = true := by decide +kernel
theorem yc168_19 : block (columnOK true (flip 168) yv71 ws angular168) 19 1 = true := by decide +kernel
theorem yc168_20 : block (columnOK true (flip 168) yv71 ws angular168) 20 1 = true := by decide +kernel
theorem yc168_21 : block (columnOK true (flip 168) yv71 ws angular168) 21 1 = true := by decide +kernel
theorem yc168_22 : block (columnOK true (flip 168) yv71 ws angular168) 22 1 = true := by decide +kernel
theorem yc168_23 : block (columnOK true (flip 168) yv71 ws angular168) 23 1 = true := by decide +kernel
theorem yc168_24 : block (columnOK true (flip 168) yv71 ws angular168) 24 1 = true := by decide +kernel
theorem yc168_25 : block (columnOK true (flip 168) yv71 ws angular168) 25 1 = true := by decide +kernel
theorem yc168_26 : block (columnOK true (flip 168) yv71 ws angular168) 26 1 = true := by decide +kernel
theorem yc168_27 : block (columnOK true (flip 168) yv71 ws angular168) 27 1 = true := by decide +kernel
theorem yc168_28 : block (columnOK true (flip 168) yv71 ws angular168) 28 1 = true := by decide +kernel
theorem yc168_29 : block (columnOK true (flip 168) yv71 ws angular168) 29 1 = true := by decide +kernel
theorem yc168_30 : block (columnOK true (flip 168) yv71 ws angular168) 30 1 = true := by decide +kernel
theorem yc168_31 : block (columnOK true (flip 168) yv71 ws angular168) 31 1 = true := by decide +kernel
theorem yc168_32 : block (columnOK true (flip 168) yv71 ws angular168) 32 1 = true := by decide +kernel
theorem yc168_33 : block (columnOK true (flip 168) yv71 ws angular168) 33 1 = true := by decide +kernel
theorem yc168_34 : block (columnOK true (flip 168) yv71 ws angular168) 34 1 = true := by decide +kernel
theorem yc168_35 : block (columnOK true (flip 168) yv71 ws angular168) 35 1 = true := by decide +kernel
theorem yc168_36 : block (columnOK true (flip 168) yv71 ws angular168) 36 1 = true := by decide +kernel
theorem yc168_37 : block (columnOK true (flip 168) yv71 ws angular168) 37 1 = true := by decide +kernel
theorem yc168_38 : block (columnOK true (flip 168) yv71 ws angular168) 38 1 = true := by decide +kernel
theorem yc168_39 : block (columnOK true (flip 168) yv71 ws angular168) 39 1 = true := by decide +kernel
theorem yc168_40 : block (columnOK true (flip 168) yv71 ws angular168) 40 1 = true := by decide +kernel
theorem yc168_41 : block (columnOK true (flip 168) yv71 ws angular168) 41 1 = true := by decide +kernel
theorem yc168_42 : block (columnOK true (flip 168) yv71 ws angular168) 42 1 = true := by decide +kernel
theorem yc168_43 : block (columnOK true (flip 168) yv71 ws angular168) 43 1 = true := by decide +kernel
theorem yc168_44 : block (columnOK true (flip 168) yv71 ws angular168) 44 1 = true := by decide +kernel
theorem yc168_45 : block (columnOK true (flip 168) yv71 ws angular168) 45 1 = true := by decide +kernel
theorem yc168_46 : block (columnOK true (flip 168) yv71 ws angular168) 46 1 = true := by decide +kernel
theorem yc168_47 : block (columnOK true (flip 168) yv71 ws angular168) 47 1 = true := by decide +kernel
theorem yc168_48 : block (columnOK true (flip 168) yv71 ws angular168) 48 1 = true := by decide +kernel
theorem yc168_49 : block (columnOK true (flip 168) yv71 ws angular168) 49 1 = true := by decide +kernel
theorem yc168_50 : block (columnOK true (flip 168) yv71 ws angular168) 50 1 = true := by decide +kernel
theorem yc168_51 : block (columnOK true (flip 168) yv71 ws angular168) 51 1 = true := by decide +kernel
theorem yc168_52 : block (columnOK true (flip 168) yv71 ws angular168) 52 1 = true := by decide +kernel
theorem yc168_53 : block (columnOK true (flip 168) yv71 ws angular168) 53 1 = true := by decide +kernel
theorem yc168_54 : block (columnOK true (flip 168) yv71 ws angular168) 54 1 = true := by decide +kernel
theorem yc168_55 : block (columnOK true (flip 168) yv71 ws angular168) 55 1 = true := by decide +kernel
theorem yc168_56 : block (columnOK true (flip 168) yv71 ws angular168) 56 1 = true := by decide +kernel
theorem yc168_57 : block (columnOK true (flip 168) yv71 ws angular168) 57 1 = true := by decide +kernel
theorem yc168_58 : block (columnOK true (flip 168) yv71 ws angular168) 58 1 = true := by decide +kernel
theorem yc168_59 : block (columnOK true (flip 168) yv71 ws angular168) 59 1 = true := by decide +kernel
theorem yc168_60 : block (columnOK true (flip 168) yv71 ws angular168) 60 1 = true := by decide +kernel
theorem yc168 : every (columnOK true (flip 168) yv71 ws angular168) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc168_0 yc168_1 rfl rfl) yc168_2 rfl rfl) yc168_3 rfl rfl) yc168_4 rfl rfl) yc168_5 rfl rfl) yc168_6 rfl rfl) yc168_7 rfl rfl) yc168_8 rfl rfl) yc168_9 rfl rfl) yc168_10 rfl rfl) yc168_11 rfl rfl) yc168_12 rfl rfl) yc168_13 rfl rfl) yc168_14 rfl rfl) yc168_15 rfl rfl) yc168_16 rfl rfl) yc168_17 rfl rfl) yc168_18 rfl rfl) yc168_19 rfl rfl) yc168_20 rfl rfl) yc168_21 rfl rfl) yc168_22 rfl rfl) yc168_23 rfl rfl) yc168_24 rfl rfl) yc168_25 rfl rfl) yc168_26 rfl rfl) yc168_27 rfl rfl) yc168_28 rfl rfl) yc168_29 rfl rfl) yc168_30 rfl rfl) yc168_31 rfl rfl) yc168_32 rfl rfl) yc168_33 rfl rfl) yc168_34 rfl rfl) yc168_35 rfl rfl) yc168_36 rfl rfl) yc168_37 rfl rfl) yc168_38 rfl rfl) yc168_39 rfl rfl) yc168_40 rfl rfl) yc168_41 rfl rfl) yc168_42 rfl rfl) yc168_43 rfl rfl) yc168_44 rfl rfl) yc168_45 rfl rfl) yc168_46 rfl rfl) yc168_47 rfl rfl) yc168_48 rfl rfl) yc168_49 rfl rfl) yc168_50 rfl rfl) yc168_51 rfl rfl) yc168_52 rfl rfl) yc168_53 rfl rfl) yc168_54 rfl rfl) yc168_55 rfl rfl) yc168_56 rfl rfl) yc168_57 rfl rfl) yc168_58 rfl rfl) yc168_59 rfl rfl) yc168_60 rfl rfl)
theorem yl168 : link 1026 true (flip 168) (read b71) yv71 ws angular168 = true :=
  linkFull yt71 yc168 (by decide +kernel)
theorem mid168 : intermediateOK angular168 = true := by decide +kernel
