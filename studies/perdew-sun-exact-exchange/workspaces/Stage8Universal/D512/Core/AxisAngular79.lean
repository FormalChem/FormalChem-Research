import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a79 : Data := yReal 79
def b79 : Data := yImag 79
theorem yr79_0 : block (angChecks 79 a79 b79) 0 34 = true := angBlock_to_block 79 a79 b79 0 34 (by decide +kernel)
theorem yr79_1 : block (angChecks 79 a79 b79) 34 34 = true := angBlock_to_block 79 a79 b79 34 34 (by decide +kernel)
theorem yr79_2 : block (angChecks 79 a79 b79) 68 34 = true := angBlock_to_block 79 a79 b79 68 34 (by decide +kernel)
theorem yr79_3 : block (angChecks 79 a79 b79) 102 34 = true := angBlock_to_block 79 a79 b79 102 34 (by decide +kernel)
theorem yr79_4 : block (angChecks 79 a79 b79) 136 34 = true := angBlock_to_block 79 a79 b79 136 34 (by decide +kernel)
theorem yr79_5 : block (angChecks 79 a79 b79) 170 34 = true := angBlock_to_block 79 a79 b79 170 34 (by decide +kernel)
theorem yr79_6 : block (angChecks 79 a79 b79) 204 34 = true := angBlock_to_block 79 a79 b79 204 34 (by decide +kernel)
theorem yr79_7 : block (angChecks 79 a79 b79) 238 34 = true := angBlock_to_block 79 a79 b79 238 34 (by decide +kernel)
theorem yr79_8 : block (angChecks 79 a79 b79) 272 34 = true := angBlock_to_block 79 a79 b79 272 34 (by decide +kernel)
theorem yr79_9 : block (angChecks 79 a79 b79) 306 34 = true := angBlock_to_block 79 a79 b79 306 34 (by decide +kernel)
theorem yr79_10 : block (angChecks 79 a79 b79) 340 34 = true := angBlock_to_block 79 a79 b79 340 34 (by decide +kernel)
theorem yr79_11 : block (angChecks 79 a79 b79) 374 34 = true := angBlock_to_block 79 a79 b79 374 34 (by decide +kernel)
theorem yr79_12 : block (angChecks 79 a79 b79) 408 34 = true := angBlock_to_block 79 a79 b79 408 34 (by decide +kernel)
theorem yr79_13 : block (angChecks 79 a79 b79) 442 34 = true := angBlock_to_block 79 a79 b79 442 34 (by decide +kernel)
theorem yr79_14 : block (angChecks 79 a79 b79) 476 34 = true := angBlock_to_block 79 a79 b79 476 34 (by decide +kernel)
theorem yr79_15 : block (angChecks 79 a79 b79) 510 34 = true := angBlock_to_block 79 a79 b79 510 34 (by decide +kernel)
theorem yr79_16 : block (angChecks 79 a79 b79) 544 34 = true := angBlock_to_block 79 a79 b79 544 34 (by decide +kernel)
theorem yr79_17 : block (angChecks 79 a79 b79) 578 34 = true := angBlock_to_block 79 a79 b79 578 34 (by decide +kernel)
theorem yr79_18 : block (angChecks 79 a79 b79) 612 34 = true := angBlock_to_block 79 a79 b79 612 34 (by decide +kernel)
theorem yr79_19 : block (angChecks 79 a79 b79) 646 34 = true := angBlock_to_block 79 a79 b79 646 34 (by decide +kernel)
theorem yr79_20 : block (angChecks 79 a79 b79) 680 34 = true := angBlock_to_block 79 a79 b79 680 34 (by decide +kernel)
theorem yr79_21 : block (angChecks 79 a79 b79) 714 34 = true := angBlock_to_block 79 a79 b79 714 34 (by decide +kernel)
theorem yr79_22 : block (angChecks 79 a79 b79) 748 34 = true := angBlock_to_block 79 a79 b79 748 34 (by decide +kernel)
theorem yr79_23 : block (angChecks 79 a79 b79) 782 34 = true := angBlock_to_block 79 a79 b79 782 34 (by decide +kernel)
theorem yr79_24 : block (angChecks 79 a79 b79) 816 34 = true := angBlock_to_block 79 a79 b79 816 34 (by decide +kernel)
theorem yr79_25 : block (angChecks 79 a79 b79) 850 34 = true := angBlock_to_block 79 a79 b79 850 34 (by decide +kernel)
theorem yr79_26 : block (angChecks 79 a79 b79) 884 34 = true := angBlock_to_block 79 a79 b79 884 34 (by decide +kernel)
theorem yr79_27 : block (angChecks 79 a79 b79) 918 34 = true := angBlock_to_block 79 a79 b79 918 34 (by decide +kernel)
theorem yr79_28 : block (angChecks 79 a79 b79) 952 34 = true := angBlock_to_block 79 a79 b79 952 34 (by decide +kernel)
theorem yr79_29 : block (angChecks 79 a79 b79) 986 34 = true := angBlock_to_block 79 a79 b79 986 34 (by decide +kernel)
theorem yr79_30 : block (angChecks 79 a79 b79) 1020 6 = true := angBlock_to_block 79 a79 b79 1020 6 (by decide +kernel)
theorem yr79 : angularOK (ycell 79) (read a79) (read b79) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr79_0 yr79_1 rfl rfl) yr79_2 rfl rfl) yr79_3 rfl rfl) yr79_4 rfl rfl) yr79_5 rfl rfl) yr79_6 rfl rfl) yr79_7 rfl rfl) yr79_8 rfl rfl) yr79_9 rfl rfl) yr79_10 rfl rfl) yr79_11 rfl rfl) yr79_12 rfl rfl) yr79_13 rfl rfl) yr79_14 rfl rfl) yr79_15 rfl rfl) yr79_16 rfl rfl) yr79_17 rfl rfl) yr79_18 rfl rfl) yr79_19 rfl rfl) yr79_20 rfl rfl) yr79_21 rfl rfl) yr79_22 rfl rfl) yr79_23 rfl rfl) yr79_24 rfl rfl) yr79_25 rfl rfl) yr79_26 rfl rfl) yr79_27 rfl rfl) yr79_28 rfl rfl) yr79_29 rfl rfl) yr79_30 rfl rfl) (by decide +kernel)

def yv79 : PackedRows := yPacked 79
theorem yt79_0 : block (taylorOK (read b79) yv79) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 0 65 (by decide +kernel)
theorem yt79_1 : block (taylorOK (read b79) yv79) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 65 65 (by decide +kernel)
theorem yt79_2 : block (taylorOK (read b79) yv79) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 130 65 (by decide +kernel)
theorem yt79_3 : block (taylorOK (read b79) yv79) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 195 65 (by decide +kernel)
theorem yt79_4 : block (taylorOK (read b79) yv79) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 260 65 (by decide +kernel)
theorem yt79_5 : block (taylorOK (read b79) yv79) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 325 65 (by decide +kernel)
theorem yt79_6 : block (taylorOK (read b79) yv79) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 390 65 (by decide +kernel)
theorem yt79_7 : block (taylorOK (read b79) yv79) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 455 65 (by decide +kernel)
theorem yt79_8 : block (taylorOK (read b79) yv79) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 520 65 (by decide +kernel)
theorem yt79_9 : block (taylorOK (read b79) yv79) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 585 65 (by decide +kernel)
theorem yt79_10 : block (taylorOK (read b79) yv79) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 650 65 (by decide +kernel)
theorem yt79_11 : block (taylorOK (read b79) yv79) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 715 65 (by decide +kernel)
theorem yt79_12 : block (taylorOK (read b79) yv79) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 780 65 (by decide +kernel)
theorem yt79_13 : block (taylorOK (read b79) yv79) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 845 65 (by decide +kernel)
theorem yt79_14 : block (taylorOK (read b79) yv79) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 910 65 (by decide +kernel)
theorem yt79_15 : block (taylorOK (read b79) yv79) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b79 yv79 975 51 (by decide +kernel)
theorem yt79 : every (taylorOK (read b79) yv79) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt79_0 yt79_1 rfl rfl) yt79_2 rfl rfl) yt79_3 rfl rfl) yt79_4 rfl rfl) yt79_5 rfl rfl) yt79_6 rfl rfl) yt79_7 rfl rfl) yt79_8 rfl rfl) yt79_9 rfl rfl) yt79_10 rfl rfl) yt79_11 rfl rfl) yt79_12 rfl rfl) yt79_13 rfl rfl) yt79_14 rfl rfl) yt79_15 rfl rfl)
theorem yc79_0 : block (columnOK true (flip 79) yv79 ws angular79) 0 1 = true := by decide +kernel
theorem yc79_1 : block (columnOK true (flip 79) yv79 ws angular79) 1 1 = true := by decide +kernel
theorem yc79_2 : block (columnOK true (flip 79) yv79 ws angular79) 2 1 = true := by decide +kernel
theorem yc79_3 : block (columnOK true (flip 79) yv79 ws angular79) 3 1 = true := by decide +kernel
theorem yc79_4 : block (columnOK true (flip 79) yv79 ws angular79) 4 1 = true := by decide +kernel
theorem yc79_5 : block (columnOK true (flip 79) yv79 ws angular79) 5 1 = true := by decide +kernel
theorem yc79_6 : block (columnOK true (flip 79) yv79 ws angular79) 6 1 = true := by decide +kernel
theorem yc79_7 : block (columnOK true (flip 79) yv79 ws angular79) 7 1 = true := by decide +kernel
theorem yc79_8 : block (columnOK true (flip 79) yv79 ws angular79) 8 1 = true := by decide +kernel
theorem yc79_9 : block (columnOK true (flip 79) yv79 ws angular79) 9 1 = true := by decide +kernel
theorem yc79_10 : block (columnOK true (flip 79) yv79 ws angular79) 10 1 = true := by decide +kernel
theorem yc79_11 : block (columnOK true (flip 79) yv79 ws angular79) 11 1 = true := by decide +kernel
theorem yc79_12 : block (columnOK true (flip 79) yv79 ws angular79) 12 1 = true := by decide +kernel
theorem yc79_13 : block (columnOK true (flip 79) yv79 ws angular79) 13 1 = true := by decide +kernel
theorem yc79_14 : block (columnOK true (flip 79) yv79 ws angular79) 14 1 = true := by decide +kernel
theorem yc79_15 : block (columnOK true (flip 79) yv79 ws angular79) 15 1 = true := by decide +kernel
theorem yc79_16 : block (columnOK true (flip 79) yv79 ws angular79) 16 1 = true := by decide +kernel
theorem yc79_17 : block (columnOK true (flip 79) yv79 ws angular79) 17 1 = true := by decide +kernel
theorem yc79_18 : block (columnOK true (flip 79) yv79 ws angular79) 18 1 = true := by decide +kernel
theorem yc79_19 : block (columnOK true (flip 79) yv79 ws angular79) 19 1 = true := by decide +kernel
theorem yc79_20 : block (columnOK true (flip 79) yv79 ws angular79) 20 1 = true := by decide +kernel
theorem yc79_21 : block (columnOK true (flip 79) yv79 ws angular79) 21 1 = true := by decide +kernel
theorem yc79_22 : block (columnOK true (flip 79) yv79 ws angular79) 22 1 = true := by decide +kernel
theorem yc79_23 : block (columnOK true (flip 79) yv79 ws angular79) 23 1 = true := by decide +kernel
theorem yc79_24 : block (columnOK true (flip 79) yv79 ws angular79) 24 1 = true := by decide +kernel
theorem yc79_25 : block (columnOK true (flip 79) yv79 ws angular79) 25 1 = true := by decide +kernel
theorem yc79_26 : block (columnOK true (flip 79) yv79 ws angular79) 26 1 = true := by decide +kernel
theorem yc79_27 : block (columnOK true (flip 79) yv79 ws angular79) 27 1 = true := by decide +kernel
theorem yc79_28 : block (columnOK true (flip 79) yv79 ws angular79) 28 1 = true := by decide +kernel
theorem yc79_29 : block (columnOK true (flip 79) yv79 ws angular79) 29 1 = true := by decide +kernel
theorem yc79_30 : block (columnOK true (flip 79) yv79 ws angular79) 30 1 = true := by decide +kernel
theorem yc79_31 : block (columnOK true (flip 79) yv79 ws angular79) 31 1 = true := by decide +kernel
theorem yc79_32 : block (columnOK true (flip 79) yv79 ws angular79) 32 1 = true := by decide +kernel
theorem yc79_33 : block (columnOK true (flip 79) yv79 ws angular79) 33 1 = true := by decide +kernel
theorem yc79_34 : block (columnOK true (flip 79) yv79 ws angular79) 34 1 = true := by decide +kernel
theorem yc79_35 : block (columnOK true (flip 79) yv79 ws angular79) 35 1 = true := by decide +kernel
theorem yc79_36 : block (columnOK true (flip 79) yv79 ws angular79) 36 1 = true := by decide +kernel
theorem yc79_37 : block (columnOK true (flip 79) yv79 ws angular79) 37 1 = true := by decide +kernel
theorem yc79_38 : block (columnOK true (flip 79) yv79 ws angular79) 38 1 = true := by decide +kernel
theorem yc79_39 : block (columnOK true (flip 79) yv79 ws angular79) 39 1 = true := by decide +kernel
theorem yc79_40 : block (columnOK true (flip 79) yv79 ws angular79) 40 1 = true := by decide +kernel
theorem yc79_41 : block (columnOK true (flip 79) yv79 ws angular79) 41 1 = true := by decide +kernel
theorem yc79_42 : block (columnOK true (flip 79) yv79 ws angular79) 42 1 = true := by decide +kernel
theorem yc79_43 : block (columnOK true (flip 79) yv79 ws angular79) 43 1 = true := by decide +kernel
theorem yc79_44 : block (columnOK true (flip 79) yv79 ws angular79) 44 1 = true := by decide +kernel
theorem yc79_45 : block (columnOK true (flip 79) yv79 ws angular79) 45 1 = true := by decide +kernel
theorem yc79_46 : block (columnOK true (flip 79) yv79 ws angular79) 46 1 = true := by decide +kernel
theorem yc79_47 : block (columnOK true (flip 79) yv79 ws angular79) 47 1 = true := by decide +kernel
theorem yc79_48 : block (columnOK true (flip 79) yv79 ws angular79) 48 1 = true := by decide +kernel
theorem yc79_49 : block (columnOK true (flip 79) yv79 ws angular79) 49 1 = true := by decide +kernel
theorem yc79_50 : block (columnOK true (flip 79) yv79 ws angular79) 50 1 = true := by decide +kernel
theorem yc79_51 : block (columnOK true (flip 79) yv79 ws angular79) 51 1 = true := by decide +kernel
theorem yc79_52 : block (columnOK true (flip 79) yv79 ws angular79) 52 1 = true := by decide +kernel
theorem yc79_53 : block (columnOK true (flip 79) yv79 ws angular79) 53 1 = true := by decide +kernel
theorem yc79_54 : block (columnOK true (flip 79) yv79 ws angular79) 54 1 = true := by decide +kernel
theorem yc79_55 : block (columnOK true (flip 79) yv79 ws angular79) 55 1 = true := by decide +kernel
theorem yc79_56 : block (columnOK true (flip 79) yv79 ws angular79) 56 1 = true := by decide +kernel
theorem yc79_57 : block (columnOK true (flip 79) yv79 ws angular79) 57 1 = true := by decide +kernel
theorem yc79_58 : block (columnOK true (flip 79) yv79 ws angular79) 58 1 = true := by decide +kernel
theorem yc79_59 : block (columnOK true (flip 79) yv79 ws angular79) 59 1 = true := by decide +kernel
theorem yc79_60 : block (columnOK true (flip 79) yv79 ws angular79) 60 1 = true := by decide +kernel
theorem yc79 : every (columnOK true (flip 79) yv79 ws angular79) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc79_0 yc79_1 rfl rfl) yc79_2 rfl rfl) yc79_3 rfl rfl) yc79_4 rfl rfl) yc79_5 rfl rfl) yc79_6 rfl rfl) yc79_7 rfl rfl) yc79_8 rfl rfl) yc79_9 rfl rfl) yc79_10 rfl rfl) yc79_11 rfl rfl) yc79_12 rfl rfl) yc79_13 rfl rfl) yc79_14 rfl rfl) yc79_15 rfl rfl) yc79_16 rfl rfl) yc79_17 rfl rfl) yc79_18 rfl rfl) yc79_19 rfl rfl) yc79_20 rfl rfl) yc79_21 rfl rfl) yc79_22 rfl rfl) yc79_23 rfl rfl) yc79_24 rfl rfl) yc79_25 rfl rfl) yc79_26 rfl rfl) yc79_27 rfl rfl) yc79_28 rfl rfl) yc79_29 rfl rfl) yc79_30 rfl rfl) yc79_31 rfl rfl) yc79_32 rfl rfl) yc79_33 rfl rfl) yc79_34 rfl rfl) yc79_35 rfl rfl) yc79_36 rfl rfl) yc79_37 rfl rfl) yc79_38 rfl rfl) yc79_39 rfl rfl) yc79_40 rfl rfl) yc79_41 rfl rfl) yc79_42 rfl rfl) yc79_43 rfl rfl) yc79_44 rfl rfl) yc79_45 rfl rfl) yc79_46 rfl rfl) yc79_47 rfl rfl) yc79_48 rfl rfl) yc79_49 rfl rfl) yc79_50 rfl rfl) yc79_51 rfl rfl) yc79_52 rfl rfl) yc79_53 rfl rfl) yc79_54 rfl rfl) yc79_55 rfl rfl) yc79_56 rfl rfl) yc79_57 rfl rfl) yc79_58 rfl rfl) yc79_59 rfl rfl) yc79_60 rfl rfl)
theorem yl79 : link 1026 true (flip 79) (read b79) yv79 ws angular79 = true :=
  linkFull yt79 yc79 (by decide +kernel)
theorem mid79 : intermediateOK angular79 = true := by decide +kernel
theorem yc176_0 : block (columnOK true (flip 176) yv79 ws angular176) 0 1 = true := by decide +kernel
theorem yc176_1 : block (columnOK true (flip 176) yv79 ws angular176) 1 1 = true := by decide +kernel
theorem yc176_2 : block (columnOK true (flip 176) yv79 ws angular176) 2 1 = true := by decide +kernel
theorem yc176_3 : block (columnOK true (flip 176) yv79 ws angular176) 3 1 = true := by decide +kernel
theorem yc176_4 : block (columnOK true (flip 176) yv79 ws angular176) 4 1 = true := by decide +kernel
theorem yc176_5 : block (columnOK true (flip 176) yv79 ws angular176) 5 1 = true := by decide +kernel
theorem yc176_6 : block (columnOK true (flip 176) yv79 ws angular176) 6 1 = true := by decide +kernel
theorem yc176_7 : block (columnOK true (flip 176) yv79 ws angular176) 7 1 = true := by decide +kernel
theorem yc176_8 : block (columnOK true (flip 176) yv79 ws angular176) 8 1 = true := by decide +kernel
theorem yc176_9 : block (columnOK true (flip 176) yv79 ws angular176) 9 1 = true := by decide +kernel
theorem yc176_10 : block (columnOK true (flip 176) yv79 ws angular176) 10 1 = true := by decide +kernel
theorem yc176_11 : block (columnOK true (flip 176) yv79 ws angular176) 11 1 = true := by decide +kernel
theorem yc176_12 : block (columnOK true (flip 176) yv79 ws angular176) 12 1 = true := by decide +kernel
theorem yc176_13 : block (columnOK true (flip 176) yv79 ws angular176) 13 1 = true := by decide +kernel
theorem yc176_14 : block (columnOK true (flip 176) yv79 ws angular176) 14 1 = true := by decide +kernel
theorem yc176_15 : block (columnOK true (flip 176) yv79 ws angular176) 15 1 = true := by decide +kernel
theorem yc176_16 : block (columnOK true (flip 176) yv79 ws angular176) 16 1 = true := by decide +kernel
theorem yc176_17 : block (columnOK true (flip 176) yv79 ws angular176) 17 1 = true := by decide +kernel
theorem yc176_18 : block (columnOK true (flip 176) yv79 ws angular176) 18 1 = true := by decide +kernel
theorem yc176_19 : block (columnOK true (flip 176) yv79 ws angular176) 19 1 = true := by decide +kernel
theorem yc176_20 : block (columnOK true (flip 176) yv79 ws angular176) 20 1 = true := by decide +kernel
theorem yc176_21 : block (columnOK true (flip 176) yv79 ws angular176) 21 1 = true := by decide +kernel
theorem yc176_22 : block (columnOK true (flip 176) yv79 ws angular176) 22 1 = true := by decide +kernel
theorem yc176_23 : block (columnOK true (flip 176) yv79 ws angular176) 23 1 = true := by decide +kernel
theorem yc176_24 : block (columnOK true (flip 176) yv79 ws angular176) 24 1 = true := by decide +kernel
theorem yc176_25 : block (columnOK true (flip 176) yv79 ws angular176) 25 1 = true := by decide +kernel
theorem yc176_26 : block (columnOK true (flip 176) yv79 ws angular176) 26 1 = true := by decide +kernel
theorem yc176_27 : block (columnOK true (flip 176) yv79 ws angular176) 27 1 = true := by decide +kernel
theorem yc176_28 : block (columnOK true (flip 176) yv79 ws angular176) 28 1 = true := by decide +kernel
theorem yc176_29 : block (columnOK true (flip 176) yv79 ws angular176) 29 1 = true := by decide +kernel
theorem yc176_30 : block (columnOK true (flip 176) yv79 ws angular176) 30 1 = true := by decide +kernel
theorem yc176_31 : block (columnOK true (flip 176) yv79 ws angular176) 31 1 = true := by decide +kernel
theorem yc176_32 : block (columnOK true (flip 176) yv79 ws angular176) 32 1 = true := by decide +kernel
theorem yc176_33 : block (columnOK true (flip 176) yv79 ws angular176) 33 1 = true := by decide +kernel
theorem yc176_34 : block (columnOK true (flip 176) yv79 ws angular176) 34 1 = true := by decide +kernel
theorem yc176_35 : block (columnOK true (flip 176) yv79 ws angular176) 35 1 = true := by decide +kernel
theorem yc176_36 : block (columnOK true (flip 176) yv79 ws angular176) 36 1 = true := by decide +kernel
theorem yc176_37 : block (columnOK true (flip 176) yv79 ws angular176) 37 1 = true := by decide +kernel
theorem yc176_38 : block (columnOK true (flip 176) yv79 ws angular176) 38 1 = true := by decide +kernel
theorem yc176_39 : block (columnOK true (flip 176) yv79 ws angular176) 39 1 = true := by decide +kernel
theorem yc176_40 : block (columnOK true (flip 176) yv79 ws angular176) 40 1 = true := by decide +kernel
theorem yc176_41 : block (columnOK true (flip 176) yv79 ws angular176) 41 1 = true := by decide +kernel
theorem yc176_42 : block (columnOK true (flip 176) yv79 ws angular176) 42 1 = true := by decide +kernel
theorem yc176_43 : block (columnOK true (flip 176) yv79 ws angular176) 43 1 = true := by decide +kernel
theorem yc176_44 : block (columnOK true (flip 176) yv79 ws angular176) 44 1 = true := by decide +kernel
theorem yc176_45 : block (columnOK true (flip 176) yv79 ws angular176) 45 1 = true := by decide +kernel
theorem yc176_46 : block (columnOK true (flip 176) yv79 ws angular176) 46 1 = true := by decide +kernel
theorem yc176_47 : block (columnOK true (flip 176) yv79 ws angular176) 47 1 = true := by decide +kernel
theorem yc176_48 : block (columnOK true (flip 176) yv79 ws angular176) 48 1 = true := by decide +kernel
theorem yc176_49 : block (columnOK true (flip 176) yv79 ws angular176) 49 1 = true := by decide +kernel
theorem yc176_50 : block (columnOK true (flip 176) yv79 ws angular176) 50 1 = true := by decide +kernel
theorem yc176_51 : block (columnOK true (flip 176) yv79 ws angular176) 51 1 = true := by decide +kernel
theorem yc176_52 : block (columnOK true (flip 176) yv79 ws angular176) 52 1 = true := by decide +kernel
theorem yc176_53 : block (columnOK true (flip 176) yv79 ws angular176) 53 1 = true := by decide +kernel
theorem yc176_54 : block (columnOK true (flip 176) yv79 ws angular176) 54 1 = true := by decide +kernel
theorem yc176_55 : block (columnOK true (flip 176) yv79 ws angular176) 55 1 = true := by decide +kernel
theorem yc176_56 : block (columnOK true (flip 176) yv79 ws angular176) 56 1 = true := by decide +kernel
theorem yc176_57 : block (columnOK true (flip 176) yv79 ws angular176) 57 1 = true := by decide +kernel
theorem yc176_58 : block (columnOK true (flip 176) yv79 ws angular176) 58 1 = true := by decide +kernel
theorem yc176_59 : block (columnOK true (flip 176) yv79 ws angular176) 59 1 = true := by decide +kernel
theorem yc176_60 : block (columnOK true (flip 176) yv79 ws angular176) 60 1 = true := by decide +kernel
theorem yc176 : every (columnOK true (flip 176) yv79 ws angular176) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc176_0 yc176_1 rfl rfl) yc176_2 rfl rfl) yc176_3 rfl rfl) yc176_4 rfl rfl) yc176_5 rfl rfl) yc176_6 rfl rfl) yc176_7 rfl rfl) yc176_8 rfl rfl) yc176_9 rfl rfl) yc176_10 rfl rfl) yc176_11 rfl rfl) yc176_12 rfl rfl) yc176_13 rfl rfl) yc176_14 rfl rfl) yc176_15 rfl rfl) yc176_16 rfl rfl) yc176_17 rfl rfl) yc176_18 rfl rfl) yc176_19 rfl rfl) yc176_20 rfl rfl) yc176_21 rfl rfl) yc176_22 rfl rfl) yc176_23 rfl rfl) yc176_24 rfl rfl) yc176_25 rfl rfl) yc176_26 rfl rfl) yc176_27 rfl rfl) yc176_28 rfl rfl) yc176_29 rfl rfl) yc176_30 rfl rfl) yc176_31 rfl rfl) yc176_32 rfl rfl) yc176_33 rfl rfl) yc176_34 rfl rfl) yc176_35 rfl rfl) yc176_36 rfl rfl) yc176_37 rfl rfl) yc176_38 rfl rfl) yc176_39 rfl rfl) yc176_40 rfl rfl) yc176_41 rfl rfl) yc176_42 rfl rfl) yc176_43 rfl rfl) yc176_44 rfl rfl) yc176_45 rfl rfl) yc176_46 rfl rfl) yc176_47 rfl rfl) yc176_48 rfl rfl) yc176_49 rfl rfl) yc176_50 rfl rfl) yc176_51 rfl rfl) yc176_52 rfl rfl) yc176_53 rfl rfl) yc176_54 rfl rfl) yc176_55 rfl rfl) yc176_56 rfl rfl) yc176_57 rfl rfl) yc176_58 rfl rfl) yc176_59 rfl rfl) yc176_60 rfl rfl)
theorem yl176 : link 1026 true (flip 176) (read b79) yv79 ws angular176 = true :=
  linkFull yt79 yc176 (by decide +kernel)
theorem mid176 : intermediateOK angular176 = true := by decide +kernel
