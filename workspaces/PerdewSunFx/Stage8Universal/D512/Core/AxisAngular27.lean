import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a27 : Data := yReal 27
def b27 : Data := yImag 27
theorem yr27_0 : block (angChecks 27 a27 b27) 0 34 = true := angBlock_to_block 27 a27 b27 0 34 (by decide +kernel)
theorem yr27_1 : block (angChecks 27 a27 b27) 34 34 = true := angBlock_to_block 27 a27 b27 34 34 (by decide +kernel)
theorem yr27_2 : block (angChecks 27 a27 b27) 68 34 = true := angBlock_to_block 27 a27 b27 68 34 (by decide +kernel)
theorem yr27_3 : block (angChecks 27 a27 b27) 102 34 = true := angBlock_to_block 27 a27 b27 102 34 (by decide +kernel)
theorem yr27_4 : block (angChecks 27 a27 b27) 136 34 = true := angBlock_to_block 27 a27 b27 136 34 (by decide +kernel)
theorem yr27_5 : block (angChecks 27 a27 b27) 170 34 = true := angBlock_to_block 27 a27 b27 170 34 (by decide +kernel)
theorem yr27_6 : block (angChecks 27 a27 b27) 204 34 = true := angBlock_to_block 27 a27 b27 204 34 (by decide +kernel)
theorem yr27_7 : block (angChecks 27 a27 b27) 238 34 = true := angBlock_to_block 27 a27 b27 238 34 (by decide +kernel)
theorem yr27_8 : block (angChecks 27 a27 b27) 272 34 = true := angBlock_to_block 27 a27 b27 272 34 (by decide +kernel)
theorem yr27_9 : block (angChecks 27 a27 b27) 306 34 = true := angBlock_to_block 27 a27 b27 306 34 (by decide +kernel)
theorem yr27_10 : block (angChecks 27 a27 b27) 340 34 = true := angBlock_to_block 27 a27 b27 340 34 (by decide +kernel)
theorem yr27_11 : block (angChecks 27 a27 b27) 374 34 = true := angBlock_to_block 27 a27 b27 374 34 (by decide +kernel)
theorem yr27_12 : block (angChecks 27 a27 b27) 408 34 = true := angBlock_to_block 27 a27 b27 408 34 (by decide +kernel)
theorem yr27_13 : block (angChecks 27 a27 b27) 442 34 = true := angBlock_to_block 27 a27 b27 442 34 (by decide +kernel)
theorem yr27_14 : block (angChecks 27 a27 b27) 476 34 = true := angBlock_to_block 27 a27 b27 476 34 (by decide +kernel)
theorem yr27_15 : block (angChecks 27 a27 b27) 510 34 = true := angBlock_to_block 27 a27 b27 510 34 (by decide +kernel)
theorem yr27_16 : block (angChecks 27 a27 b27) 544 34 = true := angBlock_to_block 27 a27 b27 544 34 (by decide +kernel)
theorem yr27_17 : block (angChecks 27 a27 b27) 578 34 = true := angBlock_to_block 27 a27 b27 578 34 (by decide +kernel)
theorem yr27_18 : block (angChecks 27 a27 b27) 612 34 = true := angBlock_to_block 27 a27 b27 612 34 (by decide +kernel)
theorem yr27_19 : block (angChecks 27 a27 b27) 646 34 = true := angBlock_to_block 27 a27 b27 646 34 (by decide +kernel)
theorem yr27_20 : block (angChecks 27 a27 b27) 680 34 = true := angBlock_to_block 27 a27 b27 680 34 (by decide +kernel)
theorem yr27_21 : block (angChecks 27 a27 b27) 714 34 = true := angBlock_to_block 27 a27 b27 714 34 (by decide +kernel)
theorem yr27_22 : block (angChecks 27 a27 b27) 748 34 = true := angBlock_to_block 27 a27 b27 748 34 (by decide +kernel)
theorem yr27_23 : block (angChecks 27 a27 b27) 782 34 = true := angBlock_to_block 27 a27 b27 782 34 (by decide +kernel)
theorem yr27_24 : block (angChecks 27 a27 b27) 816 34 = true := angBlock_to_block 27 a27 b27 816 34 (by decide +kernel)
theorem yr27_25 : block (angChecks 27 a27 b27) 850 34 = true := angBlock_to_block 27 a27 b27 850 34 (by decide +kernel)
theorem yr27_26 : block (angChecks 27 a27 b27) 884 34 = true := angBlock_to_block 27 a27 b27 884 34 (by decide +kernel)
theorem yr27_27 : block (angChecks 27 a27 b27) 918 34 = true := angBlock_to_block 27 a27 b27 918 34 (by decide +kernel)
theorem yr27_28 : block (angChecks 27 a27 b27) 952 34 = true := angBlock_to_block 27 a27 b27 952 34 (by decide +kernel)
theorem yr27_29 : block (angChecks 27 a27 b27) 986 34 = true := angBlock_to_block 27 a27 b27 986 34 (by decide +kernel)
theorem yr27_30 : block (angChecks 27 a27 b27) 1020 6 = true := angBlock_to_block 27 a27 b27 1020 6 (by decide +kernel)
theorem yr27 : angularOK (ycell 27) (read a27) (read b27) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr27_0 yr27_1 rfl rfl) yr27_2 rfl rfl) yr27_3 rfl rfl) yr27_4 rfl rfl) yr27_5 rfl rfl) yr27_6 rfl rfl) yr27_7 rfl rfl) yr27_8 rfl rfl) yr27_9 rfl rfl) yr27_10 rfl rfl) yr27_11 rfl rfl) yr27_12 rfl rfl) yr27_13 rfl rfl) yr27_14 rfl rfl) yr27_15 rfl rfl) yr27_16 rfl rfl) yr27_17 rfl rfl) yr27_18 rfl rfl) yr27_19 rfl rfl) yr27_20 rfl rfl) yr27_21 rfl rfl) yr27_22 rfl rfl) yr27_23 rfl rfl) yr27_24 rfl rfl) yr27_25 rfl rfl) yr27_26 rfl rfl) yr27_27 rfl rfl) yr27_28 rfl rfl) yr27_29 rfl rfl) yr27_30 rfl rfl) (by decide +kernel)

def yv27 : PackedRows := yPacked 27
theorem yt27_0 : block (taylorOK (read b27) yv27) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 0 65 (by decide +kernel)
theorem yt27_1 : block (taylorOK (read b27) yv27) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 65 65 (by decide +kernel)
theorem yt27_2 : block (taylorOK (read b27) yv27) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 130 65 (by decide +kernel)
theorem yt27_3 : block (taylorOK (read b27) yv27) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 195 65 (by decide +kernel)
theorem yt27_4 : block (taylorOK (read b27) yv27) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 260 65 (by decide +kernel)
theorem yt27_5 : block (taylorOK (read b27) yv27) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 325 65 (by decide +kernel)
theorem yt27_6 : block (taylorOK (read b27) yv27) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 390 65 (by decide +kernel)
theorem yt27_7 : block (taylorOK (read b27) yv27) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 455 65 (by decide +kernel)
theorem yt27_8 : block (taylorOK (read b27) yv27) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 520 65 (by decide +kernel)
theorem yt27_9 : block (taylorOK (read b27) yv27) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 585 65 (by decide +kernel)
theorem yt27_10 : block (taylorOK (read b27) yv27) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 650 65 (by decide +kernel)
theorem yt27_11 : block (taylorOK (read b27) yv27) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 715 65 (by decide +kernel)
theorem yt27_12 : block (taylorOK (read b27) yv27) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 780 65 (by decide +kernel)
theorem yt27_13 : block (taylorOK (read b27) yv27) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 845 65 (by decide +kernel)
theorem yt27_14 : block (taylorOK (read b27) yv27) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 910 65 (by decide +kernel)
theorem yt27_15 : block (taylorOK (read b27) yv27) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b27 yv27 975 51 (by decide +kernel)
theorem yt27 : every (taylorOK (read b27) yv27) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt27_0 yt27_1 rfl rfl) yt27_2 rfl rfl) yt27_3 rfl rfl) yt27_4 rfl rfl) yt27_5 rfl rfl) yt27_6 rfl rfl) yt27_7 rfl rfl) yt27_8 rfl rfl) yt27_9 rfl rfl) yt27_10 rfl rfl) yt27_11 rfl rfl) yt27_12 rfl rfl) yt27_13 rfl rfl) yt27_14 rfl rfl) yt27_15 rfl rfl)
theorem yc27_0 : block (columnOK true (flip 27) yv27 ws angular27) 0 1 = true := by decide +kernel
theorem yc27_1 : block (columnOK true (flip 27) yv27 ws angular27) 1 1 = true := by decide +kernel
theorem yc27_2 : block (columnOK true (flip 27) yv27 ws angular27) 2 1 = true := by decide +kernel
theorem yc27_3 : block (columnOK true (flip 27) yv27 ws angular27) 3 1 = true := by decide +kernel
theorem yc27_4 : block (columnOK true (flip 27) yv27 ws angular27) 4 1 = true := by decide +kernel
theorem yc27_5 : block (columnOK true (flip 27) yv27 ws angular27) 5 1 = true := by decide +kernel
theorem yc27_6 : block (columnOK true (flip 27) yv27 ws angular27) 6 1 = true := by decide +kernel
theorem yc27_7 : block (columnOK true (flip 27) yv27 ws angular27) 7 1 = true := by decide +kernel
theorem yc27_8 : block (columnOK true (flip 27) yv27 ws angular27) 8 1 = true := by decide +kernel
theorem yc27_9 : block (columnOK true (flip 27) yv27 ws angular27) 9 1 = true := by decide +kernel
theorem yc27_10 : block (columnOK true (flip 27) yv27 ws angular27) 10 1 = true := by decide +kernel
theorem yc27_11 : block (columnOK true (flip 27) yv27 ws angular27) 11 1 = true := by decide +kernel
theorem yc27_12 : block (columnOK true (flip 27) yv27 ws angular27) 12 1 = true := by decide +kernel
theorem yc27_13 : block (columnOK true (flip 27) yv27 ws angular27) 13 1 = true := by decide +kernel
theorem yc27_14 : block (columnOK true (flip 27) yv27 ws angular27) 14 1 = true := by decide +kernel
theorem yc27_15 : block (columnOK true (flip 27) yv27 ws angular27) 15 1 = true := by decide +kernel
theorem yc27_16 : block (columnOK true (flip 27) yv27 ws angular27) 16 1 = true := by decide +kernel
theorem yc27_17 : block (columnOK true (flip 27) yv27 ws angular27) 17 1 = true := by decide +kernel
theorem yc27_18 : block (columnOK true (flip 27) yv27 ws angular27) 18 1 = true := by decide +kernel
theorem yc27_19 : block (columnOK true (flip 27) yv27 ws angular27) 19 1 = true := by decide +kernel
theorem yc27_20 : block (columnOK true (flip 27) yv27 ws angular27) 20 1 = true := by decide +kernel
theorem yc27_21 : block (columnOK true (flip 27) yv27 ws angular27) 21 1 = true := by decide +kernel
theorem yc27_22 : block (columnOK true (flip 27) yv27 ws angular27) 22 1 = true := by decide +kernel
theorem yc27_23 : block (columnOK true (flip 27) yv27 ws angular27) 23 1 = true := by decide +kernel
theorem yc27_24 : block (columnOK true (flip 27) yv27 ws angular27) 24 1 = true := by decide +kernel
theorem yc27_25 : block (columnOK true (flip 27) yv27 ws angular27) 25 1 = true := by decide +kernel
theorem yc27_26 : block (columnOK true (flip 27) yv27 ws angular27) 26 1 = true := by decide +kernel
theorem yc27_27 : block (columnOK true (flip 27) yv27 ws angular27) 27 1 = true := by decide +kernel
theorem yc27_28 : block (columnOK true (flip 27) yv27 ws angular27) 28 1 = true := by decide +kernel
theorem yc27_29 : block (columnOK true (flip 27) yv27 ws angular27) 29 1 = true := by decide +kernel
theorem yc27_30 : block (columnOK true (flip 27) yv27 ws angular27) 30 1 = true := by decide +kernel
theorem yc27_31 : block (columnOK true (flip 27) yv27 ws angular27) 31 1 = true := by decide +kernel
theorem yc27_32 : block (columnOK true (flip 27) yv27 ws angular27) 32 1 = true := by decide +kernel
theorem yc27_33 : block (columnOK true (flip 27) yv27 ws angular27) 33 1 = true := by decide +kernel
theorem yc27_34 : block (columnOK true (flip 27) yv27 ws angular27) 34 1 = true := by decide +kernel
theorem yc27_35 : block (columnOK true (flip 27) yv27 ws angular27) 35 1 = true := by decide +kernel
theorem yc27_36 : block (columnOK true (flip 27) yv27 ws angular27) 36 1 = true := by decide +kernel
theorem yc27_37 : block (columnOK true (flip 27) yv27 ws angular27) 37 1 = true := by decide +kernel
theorem yc27_38 : block (columnOK true (flip 27) yv27 ws angular27) 38 1 = true := by decide +kernel
theorem yc27_39 : block (columnOK true (flip 27) yv27 ws angular27) 39 1 = true := by decide +kernel
theorem yc27_40 : block (columnOK true (flip 27) yv27 ws angular27) 40 1 = true := by decide +kernel
theorem yc27_41 : block (columnOK true (flip 27) yv27 ws angular27) 41 1 = true := by decide +kernel
theorem yc27_42 : block (columnOK true (flip 27) yv27 ws angular27) 42 1 = true := by decide +kernel
theorem yc27_43 : block (columnOK true (flip 27) yv27 ws angular27) 43 1 = true := by decide +kernel
theorem yc27_44 : block (columnOK true (flip 27) yv27 ws angular27) 44 1 = true := by decide +kernel
theorem yc27_45 : block (columnOK true (flip 27) yv27 ws angular27) 45 1 = true := by decide +kernel
theorem yc27_46 : block (columnOK true (flip 27) yv27 ws angular27) 46 1 = true := by decide +kernel
theorem yc27_47 : block (columnOK true (flip 27) yv27 ws angular27) 47 1 = true := by decide +kernel
theorem yc27_48 : block (columnOK true (flip 27) yv27 ws angular27) 48 1 = true := by decide +kernel
theorem yc27_49 : block (columnOK true (flip 27) yv27 ws angular27) 49 1 = true := by decide +kernel
theorem yc27_50 : block (columnOK true (flip 27) yv27 ws angular27) 50 1 = true := by decide +kernel
theorem yc27_51 : block (columnOK true (flip 27) yv27 ws angular27) 51 1 = true := by decide +kernel
theorem yc27_52 : block (columnOK true (flip 27) yv27 ws angular27) 52 1 = true := by decide +kernel
theorem yc27_53 : block (columnOK true (flip 27) yv27 ws angular27) 53 1 = true := by decide +kernel
theorem yc27_54 : block (columnOK true (flip 27) yv27 ws angular27) 54 1 = true := by decide +kernel
theorem yc27_55 : block (columnOK true (flip 27) yv27 ws angular27) 55 1 = true := by decide +kernel
theorem yc27_56 : block (columnOK true (flip 27) yv27 ws angular27) 56 1 = true := by decide +kernel
theorem yc27_57 : block (columnOK true (flip 27) yv27 ws angular27) 57 1 = true := by decide +kernel
theorem yc27_58 : block (columnOK true (flip 27) yv27 ws angular27) 58 1 = true := by decide +kernel
theorem yc27_59 : block (columnOK true (flip 27) yv27 ws angular27) 59 1 = true := by decide +kernel
theorem yc27_60 : block (columnOK true (flip 27) yv27 ws angular27) 60 1 = true := by decide +kernel
theorem yc27 : every (columnOK true (flip 27) yv27 ws angular27) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc27_0 yc27_1 rfl rfl) yc27_2 rfl rfl) yc27_3 rfl rfl) yc27_4 rfl rfl) yc27_5 rfl rfl) yc27_6 rfl rfl) yc27_7 rfl rfl) yc27_8 rfl rfl) yc27_9 rfl rfl) yc27_10 rfl rfl) yc27_11 rfl rfl) yc27_12 rfl rfl) yc27_13 rfl rfl) yc27_14 rfl rfl) yc27_15 rfl rfl) yc27_16 rfl rfl) yc27_17 rfl rfl) yc27_18 rfl rfl) yc27_19 rfl rfl) yc27_20 rfl rfl) yc27_21 rfl rfl) yc27_22 rfl rfl) yc27_23 rfl rfl) yc27_24 rfl rfl) yc27_25 rfl rfl) yc27_26 rfl rfl) yc27_27 rfl rfl) yc27_28 rfl rfl) yc27_29 rfl rfl) yc27_30 rfl rfl) yc27_31 rfl rfl) yc27_32 rfl rfl) yc27_33 rfl rfl) yc27_34 rfl rfl) yc27_35 rfl rfl) yc27_36 rfl rfl) yc27_37 rfl rfl) yc27_38 rfl rfl) yc27_39 rfl rfl) yc27_40 rfl rfl) yc27_41 rfl rfl) yc27_42 rfl rfl) yc27_43 rfl rfl) yc27_44 rfl rfl) yc27_45 rfl rfl) yc27_46 rfl rfl) yc27_47 rfl rfl) yc27_48 rfl rfl) yc27_49 rfl rfl) yc27_50 rfl rfl) yc27_51 rfl rfl) yc27_52 rfl rfl) yc27_53 rfl rfl) yc27_54 rfl rfl) yc27_55 rfl rfl) yc27_56 rfl rfl) yc27_57 rfl rfl) yc27_58 rfl rfl) yc27_59 rfl rfl) yc27_60 rfl rfl)
theorem yl27 : link 1026 true (flip 27) (read b27) yv27 ws angular27 = true :=
  linkFull yt27 yc27 (by decide +kernel)
theorem mid27 : intermediateOK angular27 = true := by decide +kernel
theorem yc124_0 : block (columnOK true (flip 124) yv27 ws angular124) 0 1 = true := by decide +kernel
theorem yc124_1 : block (columnOK true (flip 124) yv27 ws angular124) 1 1 = true := by decide +kernel
theorem yc124_2 : block (columnOK true (flip 124) yv27 ws angular124) 2 1 = true := by decide +kernel
theorem yc124_3 : block (columnOK true (flip 124) yv27 ws angular124) 3 1 = true := by decide +kernel
theorem yc124_4 : block (columnOK true (flip 124) yv27 ws angular124) 4 1 = true := by decide +kernel
theorem yc124_5 : block (columnOK true (flip 124) yv27 ws angular124) 5 1 = true := by decide +kernel
theorem yc124_6 : block (columnOK true (flip 124) yv27 ws angular124) 6 1 = true := by decide +kernel
theorem yc124_7 : block (columnOK true (flip 124) yv27 ws angular124) 7 1 = true := by decide +kernel
theorem yc124_8 : block (columnOK true (flip 124) yv27 ws angular124) 8 1 = true := by decide +kernel
theorem yc124_9 : block (columnOK true (flip 124) yv27 ws angular124) 9 1 = true := by decide +kernel
theorem yc124_10 : block (columnOK true (flip 124) yv27 ws angular124) 10 1 = true := by decide +kernel
theorem yc124_11 : block (columnOK true (flip 124) yv27 ws angular124) 11 1 = true := by decide +kernel
theorem yc124_12 : block (columnOK true (flip 124) yv27 ws angular124) 12 1 = true := by decide +kernel
theorem yc124_13 : block (columnOK true (flip 124) yv27 ws angular124) 13 1 = true := by decide +kernel
theorem yc124_14 : block (columnOK true (flip 124) yv27 ws angular124) 14 1 = true := by decide +kernel
theorem yc124_15 : block (columnOK true (flip 124) yv27 ws angular124) 15 1 = true := by decide +kernel
theorem yc124_16 : block (columnOK true (flip 124) yv27 ws angular124) 16 1 = true := by decide +kernel
theorem yc124_17 : block (columnOK true (flip 124) yv27 ws angular124) 17 1 = true := by decide +kernel
theorem yc124_18 : block (columnOK true (flip 124) yv27 ws angular124) 18 1 = true := by decide +kernel
theorem yc124_19 : block (columnOK true (flip 124) yv27 ws angular124) 19 1 = true := by decide +kernel
theorem yc124_20 : block (columnOK true (flip 124) yv27 ws angular124) 20 1 = true := by decide +kernel
theorem yc124_21 : block (columnOK true (flip 124) yv27 ws angular124) 21 1 = true := by decide +kernel
theorem yc124_22 : block (columnOK true (flip 124) yv27 ws angular124) 22 1 = true := by decide +kernel
theorem yc124_23 : block (columnOK true (flip 124) yv27 ws angular124) 23 1 = true := by decide +kernel
theorem yc124_24 : block (columnOK true (flip 124) yv27 ws angular124) 24 1 = true := by decide +kernel
theorem yc124_25 : block (columnOK true (flip 124) yv27 ws angular124) 25 1 = true := by decide +kernel
theorem yc124_26 : block (columnOK true (flip 124) yv27 ws angular124) 26 1 = true := by decide +kernel
theorem yc124_27 : block (columnOK true (flip 124) yv27 ws angular124) 27 1 = true := by decide +kernel
theorem yc124_28 : block (columnOK true (flip 124) yv27 ws angular124) 28 1 = true := by decide +kernel
theorem yc124_29 : block (columnOK true (flip 124) yv27 ws angular124) 29 1 = true := by decide +kernel
theorem yc124_30 : block (columnOK true (flip 124) yv27 ws angular124) 30 1 = true := by decide +kernel
theorem yc124_31 : block (columnOK true (flip 124) yv27 ws angular124) 31 1 = true := by decide +kernel
theorem yc124_32 : block (columnOK true (flip 124) yv27 ws angular124) 32 1 = true := by decide +kernel
theorem yc124_33 : block (columnOK true (flip 124) yv27 ws angular124) 33 1 = true := by decide +kernel
theorem yc124_34 : block (columnOK true (flip 124) yv27 ws angular124) 34 1 = true := by decide +kernel
theorem yc124_35 : block (columnOK true (flip 124) yv27 ws angular124) 35 1 = true := by decide +kernel
theorem yc124_36 : block (columnOK true (flip 124) yv27 ws angular124) 36 1 = true := by decide +kernel
theorem yc124_37 : block (columnOK true (flip 124) yv27 ws angular124) 37 1 = true := by decide +kernel
theorem yc124_38 : block (columnOK true (flip 124) yv27 ws angular124) 38 1 = true := by decide +kernel
theorem yc124_39 : block (columnOK true (flip 124) yv27 ws angular124) 39 1 = true := by decide +kernel
theorem yc124_40 : block (columnOK true (flip 124) yv27 ws angular124) 40 1 = true := by decide +kernel
theorem yc124_41 : block (columnOK true (flip 124) yv27 ws angular124) 41 1 = true := by decide +kernel
theorem yc124_42 : block (columnOK true (flip 124) yv27 ws angular124) 42 1 = true := by decide +kernel
theorem yc124_43 : block (columnOK true (flip 124) yv27 ws angular124) 43 1 = true := by decide +kernel
theorem yc124_44 : block (columnOK true (flip 124) yv27 ws angular124) 44 1 = true := by decide +kernel
theorem yc124_45 : block (columnOK true (flip 124) yv27 ws angular124) 45 1 = true := by decide +kernel
theorem yc124_46 : block (columnOK true (flip 124) yv27 ws angular124) 46 1 = true := by decide +kernel
theorem yc124_47 : block (columnOK true (flip 124) yv27 ws angular124) 47 1 = true := by decide +kernel
theorem yc124_48 : block (columnOK true (flip 124) yv27 ws angular124) 48 1 = true := by decide +kernel
theorem yc124_49 : block (columnOK true (flip 124) yv27 ws angular124) 49 1 = true := by decide +kernel
theorem yc124_50 : block (columnOK true (flip 124) yv27 ws angular124) 50 1 = true := by decide +kernel
theorem yc124_51 : block (columnOK true (flip 124) yv27 ws angular124) 51 1 = true := by decide +kernel
theorem yc124_52 : block (columnOK true (flip 124) yv27 ws angular124) 52 1 = true := by decide +kernel
theorem yc124_53 : block (columnOK true (flip 124) yv27 ws angular124) 53 1 = true := by decide +kernel
theorem yc124_54 : block (columnOK true (flip 124) yv27 ws angular124) 54 1 = true := by decide +kernel
theorem yc124_55 : block (columnOK true (flip 124) yv27 ws angular124) 55 1 = true := by decide +kernel
theorem yc124_56 : block (columnOK true (flip 124) yv27 ws angular124) 56 1 = true := by decide +kernel
theorem yc124_57 : block (columnOK true (flip 124) yv27 ws angular124) 57 1 = true := by decide +kernel
theorem yc124_58 : block (columnOK true (flip 124) yv27 ws angular124) 58 1 = true := by decide +kernel
theorem yc124_59 : block (columnOK true (flip 124) yv27 ws angular124) 59 1 = true := by decide +kernel
theorem yc124_60 : block (columnOK true (flip 124) yv27 ws angular124) 60 1 = true := by decide +kernel
theorem yc124 : every (columnOK true (flip 124) yv27 ws angular124) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc124_0 yc124_1 rfl rfl) yc124_2 rfl rfl) yc124_3 rfl rfl) yc124_4 rfl rfl) yc124_5 rfl rfl) yc124_6 rfl rfl) yc124_7 rfl rfl) yc124_8 rfl rfl) yc124_9 rfl rfl) yc124_10 rfl rfl) yc124_11 rfl rfl) yc124_12 rfl rfl) yc124_13 rfl rfl) yc124_14 rfl rfl) yc124_15 rfl rfl) yc124_16 rfl rfl) yc124_17 rfl rfl) yc124_18 rfl rfl) yc124_19 rfl rfl) yc124_20 rfl rfl) yc124_21 rfl rfl) yc124_22 rfl rfl) yc124_23 rfl rfl) yc124_24 rfl rfl) yc124_25 rfl rfl) yc124_26 rfl rfl) yc124_27 rfl rfl) yc124_28 rfl rfl) yc124_29 rfl rfl) yc124_30 rfl rfl) yc124_31 rfl rfl) yc124_32 rfl rfl) yc124_33 rfl rfl) yc124_34 rfl rfl) yc124_35 rfl rfl) yc124_36 rfl rfl) yc124_37 rfl rfl) yc124_38 rfl rfl) yc124_39 rfl rfl) yc124_40 rfl rfl) yc124_41 rfl rfl) yc124_42 rfl rfl) yc124_43 rfl rfl) yc124_44 rfl rfl) yc124_45 rfl rfl) yc124_46 rfl rfl) yc124_47 rfl rfl) yc124_48 rfl rfl) yc124_49 rfl rfl) yc124_50 rfl rfl) yc124_51 rfl rfl) yc124_52 rfl rfl) yc124_53 rfl rfl) yc124_54 rfl rfl) yc124_55 rfl rfl) yc124_56 rfl rfl) yc124_57 rfl rfl) yc124_58 rfl rfl) yc124_59 rfl rfl) yc124_60 rfl rfl)
theorem yl124 : link 1026 true (flip 124) (read b27) yv27 ws angular124 = true :=
  linkFull yt27 yc124 (by decide +kernel)
theorem mid124 : intermediateOK angular124 = true := by decide +kernel
