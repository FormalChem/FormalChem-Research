import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a49 : Data := yReal 49
def b49 : Data := yImag 49
theorem yr49_0 : block (angChecks 49 a49 b49) 0 34 = true := angBlock_to_block 49 a49 b49 0 34 (by decide +kernel)
theorem yr49_1 : block (angChecks 49 a49 b49) 34 34 = true := angBlock_to_block 49 a49 b49 34 34 (by decide +kernel)
theorem yr49_2 : block (angChecks 49 a49 b49) 68 34 = true := angBlock_to_block 49 a49 b49 68 34 (by decide +kernel)
theorem yr49_3 : block (angChecks 49 a49 b49) 102 34 = true := angBlock_to_block 49 a49 b49 102 34 (by decide +kernel)
theorem yr49_4 : block (angChecks 49 a49 b49) 136 34 = true := angBlock_to_block 49 a49 b49 136 34 (by decide +kernel)
theorem yr49_5 : block (angChecks 49 a49 b49) 170 34 = true := angBlock_to_block 49 a49 b49 170 34 (by decide +kernel)
theorem yr49_6 : block (angChecks 49 a49 b49) 204 34 = true := angBlock_to_block 49 a49 b49 204 34 (by decide +kernel)
theorem yr49_7 : block (angChecks 49 a49 b49) 238 34 = true := angBlock_to_block 49 a49 b49 238 34 (by decide +kernel)
theorem yr49_8 : block (angChecks 49 a49 b49) 272 34 = true := angBlock_to_block 49 a49 b49 272 34 (by decide +kernel)
theorem yr49_9 : block (angChecks 49 a49 b49) 306 34 = true := angBlock_to_block 49 a49 b49 306 34 (by decide +kernel)
theorem yr49_10 : block (angChecks 49 a49 b49) 340 34 = true := angBlock_to_block 49 a49 b49 340 34 (by decide +kernel)
theorem yr49_11 : block (angChecks 49 a49 b49) 374 34 = true := angBlock_to_block 49 a49 b49 374 34 (by decide +kernel)
theorem yr49_12 : block (angChecks 49 a49 b49) 408 34 = true := angBlock_to_block 49 a49 b49 408 34 (by decide +kernel)
theorem yr49_13 : block (angChecks 49 a49 b49) 442 34 = true := angBlock_to_block 49 a49 b49 442 34 (by decide +kernel)
theorem yr49_14 : block (angChecks 49 a49 b49) 476 34 = true := angBlock_to_block 49 a49 b49 476 34 (by decide +kernel)
theorem yr49_15 : block (angChecks 49 a49 b49) 510 34 = true := angBlock_to_block 49 a49 b49 510 34 (by decide +kernel)
theorem yr49_16 : block (angChecks 49 a49 b49) 544 34 = true := angBlock_to_block 49 a49 b49 544 34 (by decide +kernel)
theorem yr49_17 : block (angChecks 49 a49 b49) 578 34 = true := angBlock_to_block 49 a49 b49 578 34 (by decide +kernel)
theorem yr49_18 : block (angChecks 49 a49 b49) 612 34 = true := angBlock_to_block 49 a49 b49 612 34 (by decide +kernel)
theorem yr49_19 : block (angChecks 49 a49 b49) 646 34 = true := angBlock_to_block 49 a49 b49 646 34 (by decide +kernel)
theorem yr49_20 : block (angChecks 49 a49 b49) 680 34 = true := angBlock_to_block 49 a49 b49 680 34 (by decide +kernel)
theorem yr49_21 : block (angChecks 49 a49 b49) 714 34 = true := angBlock_to_block 49 a49 b49 714 34 (by decide +kernel)
theorem yr49_22 : block (angChecks 49 a49 b49) 748 34 = true := angBlock_to_block 49 a49 b49 748 34 (by decide +kernel)
theorem yr49_23 : block (angChecks 49 a49 b49) 782 34 = true := angBlock_to_block 49 a49 b49 782 34 (by decide +kernel)
theorem yr49_24 : block (angChecks 49 a49 b49) 816 34 = true := angBlock_to_block 49 a49 b49 816 34 (by decide +kernel)
theorem yr49_25 : block (angChecks 49 a49 b49) 850 34 = true := angBlock_to_block 49 a49 b49 850 34 (by decide +kernel)
theorem yr49_26 : block (angChecks 49 a49 b49) 884 34 = true := angBlock_to_block 49 a49 b49 884 34 (by decide +kernel)
theorem yr49_27 : block (angChecks 49 a49 b49) 918 34 = true := angBlock_to_block 49 a49 b49 918 34 (by decide +kernel)
theorem yr49_28 : block (angChecks 49 a49 b49) 952 34 = true := angBlock_to_block 49 a49 b49 952 34 (by decide +kernel)
theorem yr49_29 : block (angChecks 49 a49 b49) 986 34 = true := angBlock_to_block 49 a49 b49 986 34 (by decide +kernel)
theorem yr49_30 : block (angChecks 49 a49 b49) 1020 6 = true := angBlock_to_block 49 a49 b49 1020 6 (by decide +kernel)
theorem yr49 : angularOK (ycell 49) (read a49) (read b49) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr49_0 yr49_1 rfl rfl) yr49_2 rfl rfl) yr49_3 rfl rfl) yr49_4 rfl rfl) yr49_5 rfl rfl) yr49_6 rfl rfl) yr49_7 rfl rfl) yr49_8 rfl rfl) yr49_9 rfl rfl) yr49_10 rfl rfl) yr49_11 rfl rfl) yr49_12 rfl rfl) yr49_13 rfl rfl) yr49_14 rfl rfl) yr49_15 rfl rfl) yr49_16 rfl rfl) yr49_17 rfl rfl) yr49_18 rfl rfl) yr49_19 rfl rfl) yr49_20 rfl rfl) yr49_21 rfl rfl) yr49_22 rfl rfl) yr49_23 rfl rfl) yr49_24 rfl rfl) yr49_25 rfl rfl) yr49_26 rfl rfl) yr49_27 rfl rfl) yr49_28 rfl rfl) yr49_29 rfl rfl) yr49_30 rfl rfl) (by decide +kernel)

def yv49 : PackedRows := yPacked 49
theorem yt49_0 : block (taylorOK (read b49) yv49) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 0 65 (by decide +kernel)
theorem yt49_1 : block (taylorOK (read b49) yv49) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 65 65 (by decide +kernel)
theorem yt49_2 : block (taylorOK (read b49) yv49) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 130 65 (by decide +kernel)
theorem yt49_3 : block (taylorOK (read b49) yv49) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 195 65 (by decide +kernel)
theorem yt49_4 : block (taylorOK (read b49) yv49) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 260 65 (by decide +kernel)
theorem yt49_5 : block (taylorOK (read b49) yv49) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 325 65 (by decide +kernel)
theorem yt49_6 : block (taylorOK (read b49) yv49) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 390 65 (by decide +kernel)
theorem yt49_7 : block (taylorOK (read b49) yv49) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 455 65 (by decide +kernel)
theorem yt49_8 : block (taylorOK (read b49) yv49) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 520 65 (by decide +kernel)
theorem yt49_9 : block (taylorOK (read b49) yv49) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 585 65 (by decide +kernel)
theorem yt49_10 : block (taylorOK (read b49) yv49) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 650 65 (by decide +kernel)
theorem yt49_11 : block (taylorOK (read b49) yv49) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 715 65 (by decide +kernel)
theorem yt49_12 : block (taylorOK (read b49) yv49) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 780 65 (by decide +kernel)
theorem yt49_13 : block (taylorOK (read b49) yv49) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 845 65 (by decide +kernel)
theorem yt49_14 : block (taylorOK (read b49) yv49) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 910 65 (by decide +kernel)
theorem yt49_15 : block (taylorOK (read b49) yv49) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b49 yv49 975 51 (by decide +kernel)
theorem yt49 : every (taylorOK (read b49) yv49) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt49_0 yt49_1 rfl rfl) yt49_2 rfl rfl) yt49_3 rfl rfl) yt49_4 rfl rfl) yt49_5 rfl rfl) yt49_6 rfl rfl) yt49_7 rfl rfl) yt49_8 rfl rfl) yt49_9 rfl rfl) yt49_10 rfl rfl) yt49_11 rfl rfl) yt49_12 rfl rfl) yt49_13 rfl rfl) yt49_14 rfl rfl) yt49_15 rfl rfl)
theorem yc49_0 : block (columnOK true (flip 49) yv49 ws angular49) 0 1 = true := by decide +kernel
theorem yc49_1 : block (columnOK true (flip 49) yv49 ws angular49) 1 1 = true := by decide +kernel
theorem yc49_2 : block (columnOK true (flip 49) yv49 ws angular49) 2 1 = true := by decide +kernel
theorem yc49_3 : block (columnOK true (flip 49) yv49 ws angular49) 3 1 = true := by decide +kernel
theorem yc49_4 : block (columnOK true (flip 49) yv49 ws angular49) 4 1 = true := by decide +kernel
theorem yc49_5 : block (columnOK true (flip 49) yv49 ws angular49) 5 1 = true := by decide +kernel
theorem yc49_6 : block (columnOK true (flip 49) yv49 ws angular49) 6 1 = true := by decide +kernel
theorem yc49_7 : block (columnOK true (flip 49) yv49 ws angular49) 7 1 = true := by decide +kernel
theorem yc49_8 : block (columnOK true (flip 49) yv49 ws angular49) 8 1 = true := by decide +kernel
theorem yc49_9 : block (columnOK true (flip 49) yv49 ws angular49) 9 1 = true := by decide +kernel
theorem yc49_10 : block (columnOK true (flip 49) yv49 ws angular49) 10 1 = true := by decide +kernel
theorem yc49_11 : block (columnOK true (flip 49) yv49 ws angular49) 11 1 = true := by decide +kernel
theorem yc49_12 : block (columnOK true (flip 49) yv49 ws angular49) 12 1 = true := by decide +kernel
theorem yc49_13 : block (columnOK true (flip 49) yv49 ws angular49) 13 1 = true := by decide +kernel
theorem yc49_14 : block (columnOK true (flip 49) yv49 ws angular49) 14 1 = true := by decide +kernel
theorem yc49_15 : block (columnOK true (flip 49) yv49 ws angular49) 15 1 = true := by decide +kernel
theorem yc49_16 : block (columnOK true (flip 49) yv49 ws angular49) 16 1 = true := by decide +kernel
theorem yc49_17 : block (columnOK true (flip 49) yv49 ws angular49) 17 1 = true := by decide +kernel
theorem yc49_18 : block (columnOK true (flip 49) yv49 ws angular49) 18 1 = true := by decide +kernel
theorem yc49_19 : block (columnOK true (flip 49) yv49 ws angular49) 19 1 = true := by decide +kernel
theorem yc49_20 : block (columnOK true (flip 49) yv49 ws angular49) 20 1 = true := by decide +kernel
theorem yc49_21 : block (columnOK true (flip 49) yv49 ws angular49) 21 1 = true := by decide +kernel
theorem yc49_22 : block (columnOK true (flip 49) yv49 ws angular49) 22 1 = true := by decide +kernel
theorem yc49_23 : block (columnOK true (flip 49) yv49 ws angular49) 23 1 = true := by decide +kernel
theorem yc49_24 : block (columnOK true (flip 49) yv49 ws angular49) 24 1 = true := by decide +kernel
theorem yc49_25 : block (columnOK true (flip 49) yv49 ws angular49) 25 1 = true := by decide +kernel
theorem yc49_26 : block (columnOK true (flip 49) yv49 ws angular49) 26 1 = true := by decide +kernel
theorem yc49_27 : block (columnOK true (flip 49) yv49 ws angular49) 27 1 = true := by decide +kernel
theorem yc49_28 : block (columnOK true (flip 49) yv49 ws angular49) 28 1 = true := by decide +kernel
theorem yc49_29 : block (columnOK true (flip 49) yv49 ws angular49) 29 1 = true := by decide +kernel
theorem yc49_30 : block (columnOK true (flip 49) yv49 ws angular49) 30 1 = true := by decide +kernel
theorem yc49_31 : block (columnOK true (flip 49) yv49 ws angular49) 31 1 = true := by decide +kernel
theorem yc49_32 : block (columnOK true (flip 49) yv49 ws angular49) 32 1 = true := by decide +kernel
theorem yc49_33 : block (columnOK true (flip 49) yv49 ws angular49) 33 1 = true := by decide +kernel
theorem yc49_34 : block (columnOK true (flip 49) yv49 ws angular49) 34 1 = true := by decide +kernel
theorem yc49_35 : block (columnOK true (flip 49) yv49 ws angular49) 35 1 = true := by decide +kernel
theorem yc49_36 : block (columnOK true (flip 49) yv49 ws angular49) 36 1 = true := by decide +kernel
theorem yc49_37 : block (columnOK true (flip 49) yv49 ws angular49) 37 1 = true := by decide +kernel
theorem yc49_38 : block (columnOK true (flip 49) yv49 ws angular49) 38 1 = true := by decide +kernel
theorem yc49_39 : block (columnOK true (flip 49) yv49 ws angular49) 39 1 = true := by decide +kernel
theorem yc49_40 : block (columnOK true (flip 49) yv49 ws angular49) 40 1 = true := by decide +kernel
theorem yc49_41 : block (columnOK true (flip 49) yv49 ws angular49) 41 1 = true := by decide +kernel
theorem yc49_42 : block (columnOK true (flip 49) yv49 ws angular49) 42 1 = true := by decide +kernel
theorem yc49_43 : block (columnOK true (flip 49) yv49 ws angular49) 43 1 = true := by decide +kernel
theorem yc49_44 : block (columnOK true (flip 49) yv49 ws angular49) 44 1 = true := by decide +kernel
theorem yc49_45 : block (columnOK true (flip 49) yv49 ws angular49) 45 1 = true := by decide +kernel
theorem yc49_46 : block (columnOK true (flip 49) yv49 ws angular49) 46 1 = true := by decide +kernel
theorem yc49_47 : block (columnOK true (flip 49) yv49 ws angular49) 47 1 = true := by decide +kernel
theorem yc49_48 : block (columnOK true (flip 49) yv49 ws angular49) 48 1 = true := by decide +kernel
theorem yc49_49 : block (columnOK true (flip 49) yv49 ws angular49) 49 1 = true := by decide +kernel
theorem yc49_50 : block (columnOK true (flip 49) yv49 ws angular49) 50 1 = true := by decide +kernel
theorem yc49_51 : block (columnOK true (flip 49) yv49 ws angular49) 51 1 = true := by decide +kernel
theorem yc49_52 : block (columnOK true (flip 49) yv49 ws angular49) 52 1 = true := by decide +kernel
theorem yc49_53 : block (columnOK true (flip 49) yv49 ws angular49) 53 1 = true := by decide +kernel
theorem yc49_54 : block (columnOK true (flip 49) yv49 ws angular49) 54 1 = true := by decide +kernel
theorem yc49_55 : block (columnOK true (flip 49) yv49 ws angular49) 55 1 = true := by decide +kernel
theorem yc49_56 : block (columnOK true (flip 49) yv49 ws angular49) 56 1 = true := by decide +kernel
theorem yc49_57 : block (columnOK true (flip 49) yv49 ws angular49) 57 1 = true := by decide +kernel
theorem yc49_58 : block (columnOK true (flip 49) yv49 ws angular49) 58 1 = true := by decide +kernel
theorem yc49_59 : block (columnOK true (flip 49) yv49 ws angular49) 59 1 = true := by decide +kernel
theorem yc49_60 : block (columnOK true (flip 49) yv49 ws angular49) 60 1 = true := by decide +kernel
theorem yc49 : every (columnOK true (flip 49) yv49 ws angular49) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc49_0 yc49_1 rfl rfl) yc49_2 rfl rfl) yc49_3 rfl rfl) yc49_4 rfl rfl) yc49_5 rfl rfl) yc49_6 rfl rfl) yc49_7 rfl rfl) yc49_8 rfl rfl) yc49_9 rfl rfl) yc49_10 rfl rfl) yc49_11 rfl rfl) yc49_12 rfl rfl) yc49_13 rfl rfl) yc49_14 rfl rfl) yc49_15 rfl rfl) yc49_16 rfl rfl) yc49_17 rfl rfl) yc49_18 rfl rfl) yc49_19 rfl rfl) yc49_20 rfl rfl) yc49_21 rfl rfl) yc49_22 rfl rfl) yc49_23 rfl rfl) yc49_24 rfl rfl) yc49_25 rfl rfl) yc49_26 rfl rfl) yc49_27 rfl rfl) yc49_28 rfl rfl) yc49_29 rfl rfl) yc49_30 rfl rfl) yc49_31 rfl rfl) yc49_32 rfl rfl) yc49_33 rfl rfl) yc49_34 rfl rfl) yc49_35 rfl rfl) yc49_36 rfl rfl) yc49_37 rfl rfl) yc49_38 rfl rfl) yc49_39 rfl rfl) yc49_40 rfl rfl) yc49_41 rfl rfl) yc49_42 rfl rfl) yc49_43 rfl rfl) yc49_44 rfl rfl) yc49_45 rfl rfl) yc49_46 rfl rfl) yc49_47 rfl rfl) yc49_48 rfl rfl) yc49_49 rfl rfl) yc49_50 rfl rfl) yc49_51 rfl rfl) yc49_52 rfl rfl) yc49_53 rfl rfl) yc49_54 rfl rfl) yc49_55 rfl rfl) yc49_56 rfl rfl) yc49_57 rfl rfl) yc49_58 rfl rfl) yc49_59 rfl rfl) yc49_60 rfl rfl)
theorem yl49 : link 1026 true (flip 49) (read b49) yv49 ws angular49 = true :=
  linkFull yt49 yc49 (by decide +kernel)
theorem mid49 : intermediateOK angular49 = true := by decide +kernel
theorem yc146_0 : block (columnOK true (flip 146) yv49 ws angular146) 0 1 = true := by decide +kernel
theorem yc146_1 : block (columnOK true (flip 146) yv49 ws angular146) 1 1 = true := by decide +kernel
theorem yc146_2 : block (columnOK true (flip 146) yv49 ws angular146) 2 1 = true := by decide +kernel
theorem yc146_3 : block (columnOK true (flip 146) yv49 ws angular146) 3 1 = true := by decide +kernel
theorem yc146_4 : block (columnOK true (flip 146) yv49 ws angular146) 4 1 = true := by decide +kernel
theorem yc146_5 : block (columnOK true (flip 146) yv49 ws angular146) 5 1 = true := by decide +kernel
theorem yc146_6 : block (columnOK true (flip 146) yv49 ws angular146) 6 1 = true := by decide +kernel
theorem yc146_7 : block (columnOK true (flip 146) yv49 ws angular146) 7 1 = true := by decide +kernel
theorem yc146_8 : block (columnOK true (flip 146) yv49 ws angular146) 8 1 = true := by decide +kernel
theorem yc146_9 : block (columnOK true (flip 146) yv49 ws angular146) 9 1 = true := by decide +kernel
theorem yc146_10 : block (columnOK true (flip 146) yv49 ws angular146) 10 1 = true := by decide +kernel
theorem yc146_11 : block (columnOK true (flip 146) yv49 ws angular146) 11 1 = true := by decide +kernel
theorem yc146_12 : block (columnOK true (flip 146) yv49 ws angular146) 12 1 = true := by decide +kernel
theorem yc146_13 : block (columnOK true (flip 146) yv49 ws angular146) 13 1 = true := by decide +kernel
theorem yc146_14 : block (columnOK true (flip 146) yv49 ws angular146) 14 1 = true := by decide +kernel
theorem yc146_15 : block (columnOK true (flip 146) yv49 ws angular146) 15 1 = true := by decide +kernel
theorem yc146_16 : block (columnOK true (flip 146) yv49 ws angular146) 16 1 = true := by decide +kernel
theorem yc146_17 : block (columnOK true (flip 146) yv49 ws angular146) 17 1 = true := by decide +kernel
theorem yc146_18 : block (columnOK true (flip 146) yv49 ws angular146) 18 1 = true := by decide +kernel
theorem yc146_19 : block (columnOK true (flip 146) yv49 ws angular146) 19 1 = true := by decide +kernel
theorem yc146_20 : block (columnOK true (flip 146) yv49 ws angular146) 20 1 = true := by decide +kernel
theorem yc146_21 : block (columnOK true (flip 146) yv49 ws angular146) 21 1 = true := by decide +kernel
theorem yc146_22 : block (columnOK true (flip 146) yv49 ws angular146) 22 1 = true := by decide +kernel
theorem yc146_23 : block (columnOK true (flip 146) yv49 ws angular146) 23 1 = true := by decide +kernel
theorem yc146_24 : block (columnOK true (flip 146) yv49 ws angular146) 24 1 = true := by decide +kernel
theorem yc146_25 : block (columnOK true (flip 146) yv49 ws angular146) 25 1 = true := by decide +kernel
theorem yc146_26 : block (columnOK true (flip 146) yv49 ws angular146) 26 1 = true := by decide +kernel
theorem yc146_27 : block (columnOK true (flip 146) yv49 ws angular146) 27 1 = true := by decide +kernel
theorem yc146_28 : block (columnOK true (flip 146) yv49 ws angular146) 28 1 = true := by decide +kernel
theorem yc146_29 : block (columnOK true (flip 146) yv49 ws angular146) 29 1 = true := by decide +kernel
theorem yc146_30 : block (columnOK true (flip 146) yv49 ws angular146) 30 1 = true := by decide +kernel
theorem yc146_31 : block (columnOK true (flip 146) yv49 ws angular146) 31 1 = true := by decide +kernel
theorem yc146_32 : block (columnOK true (flip 146) yv49 ws angular146) 32 1 = true := by decide +kernel
theorem yc146_33 : block (columnOK true (flip 146) yv49 ws angular146) 33 1 = true := by decide +kernel
theorem yc146_34 : block (columnOK true (flip 146) yv49 ws angular146) 34 1 = true := by decide +kernel
theorem yc146_35 : block (columnOK true (flip 146) yv49 ws angular146) 35 1 = true := by decide +kernel
theorem yc146_36 : block (columnOK true (flip 146) yv49 ws angular146) 36 1 = true := by decide +kernel
theorem yc146_37 : block (columnOK true (flip 146) yv49 ws angular146) 37 1 = true := by decide +kernel
theorem yc146_38 : block (columnOK true (flip 146) yv49 ws angular146) 38 1 = true := by decide +kernel
theorem yc146_39 : block (columnOK true (flip 146) yv49 ws angular146) 39 1 = true := by decide +kernel
theorem yc146_40 : block (columnOK true (flip 146) yv49 ws angular146) 40 1 = true := by decide +kernel
theorem yc146_41 : block (columnOK true (flip 146) yv49 ws angular146) 41 1 = true := by decide +kernel
theorem yc146_42 : block (columnOK true (flip 146) yv49 ws angular146) 42 1 = true := by decide +kernel
theorem yc146_43 : block (columnOK true (flip 146) yv49 ws angular146) 43 1 = true := by decide +kernel
theorem yc146_44 : block (columnOK true (flip 146) yv49 ws angular146) 44 1 = true := by decide +kernel
theorem yc146_45 : block (columnOK true (flip 146) yv49 ws angular146) 45 1 = true := by decide +kernel
theorem yc146_46 : block (columnOK true (flip 146) yv49 ws angular146) 46 1 = true := by decide +kernel
theorem yc146_47 : block (columnOK true (flip 146) yv49 ws angular146) 47 1 = true := by decide +kernel
theorem yc146_48 : block (columnOK true (flip 146) yv49 ws angular146) 48 1 = true := by decide +kernel
theorem yc146_49 : block (columnOK true (flip 146) yv49 ws angular146) 49 1 = true := by decide +kernel
theorem yc146_50 : block (columnOK true (flip 146) yv49 ws angular146) 50 1 = true := by decide +kernel
theorem yc146_51 : block (columnOK true (flip 146) yv49 ws angular146) 51 1 = true := by decide +kernel
theorem yc146_52 : block (columnOK true (flip 146) yv49 ws angular146) 52 1 = true := by decide +kernel
theorem yc146_53 : block (columnOK true (flip 146) yv49 ws angular146) 53 1 = true := by decide +kernel
theorem yc146_54 : block (columnOK true (flip 146) yv49 ws angular146) 54 1 = true := by decide +kernel
theorem yc146_55 : block (columnOK true (flip 146) yv49 ws angular146) 55 1 = true := by decide +kernel
theorem yc146_56 : block (columnOK true (flip 146) yv49 ws angular146) 56 1 = true := by decide +kernel
theorem yc146_57 : block (columnOK true (flip 146) yv49 ws angular146) 57 1 = true := by decide +kernel
theorem yc146_58 : block (columnOK true (flip 146) yv49 ws angular146) 58 1 = true := by decide +kernel
theorem yc146_59 : block (columnOK true (flip 146) yv49 ws angular146) 59 1 = true := by decide +kernel
theorem yc146_60 : block (columnOK true (flip 146) yv49 ws angular146) 60 1 = true := by decide +kernel
theorem yc146 : every (columnOK true (flip 146) yv49 ws angular146) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc146_0 yc146_1 rfl rfl) yc146_2 rfl rfl) yc146_3 rfl rfl) yc146_4 rfl rfl) yc146_5 rfl rfl) yc146_6 rfl rfl) yc146_7 rfl rfl) yc146_8 rfl rfl) yc146_9 rfl rfl) yc146_10 rfl rfl) yc146_11 rfl rfl) yc146_12 rfl rfl) yc146_13 rfl rfl) yc146_14 rfl rfl) yc146_15 rfl rfl) yc146_16 rfl rfl) yc146_17 rfl rfl) yc146_18 rfl rfl) yc146_19 rfl rfl) yc146_20 rfl rfl) yc146_21 rfl rfl) yc146_22 rfl rfl) yc146_23 rfl rfl) yc146_24 rfl rfl) yc146_25 rfl rfl) yc146_26 rfl rfl) yc146_27 rfl rfl) yc146_28 rfl rfl) yc146_29 rfl rfl) yc146_30 rfl rfl) yc146_31 rfl rfl) yc146_32 rfl rfl) yc146_33 rfl rfl) yc146_34 rfl rfl) yc146_35 rfl rfl) yc146_36 rfl rfl) yc146_37 rfl rfl) yc146_38 rfl rfl) yc146_39 rfl rfl) yc146_40 rfl rfl) yc146_41 rfl rfl) yc146_42 rfl rfl) yc146_43 rfl rfl) yc146_44 rfl rfl) yc146_45 rfl rfl) yc146_46 rfl rfl) yc146_47 rfl rfl) yc146_48 rfl rfl) yc146_49 rfl rfl) yc146_50 rfl rfl) yc146_51 rfl rfl) yc146_52 rfl rfl) yc146_53 rfl rfl) yc146_54 rfl rfl) yc146_55 rfl rfl) yc146_56 rfl rfl) yc146_57 rfl rfl) yc146_58 rfl rfl) yc146_59 rfl rfl) yc146_60 rfl rfl)
theorem yl146 : link 1026 true (flip 146) (read b49) yv49 ws angular146 = true :=
  linkFull yt49 yc146 (by decide +kernel)
theorem mid146 : intermediateOK angular146 = true := by decide +kernel
