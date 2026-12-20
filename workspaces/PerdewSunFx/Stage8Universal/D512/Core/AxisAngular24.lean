import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a24 : Data := yReal 24
def b24 : Data := yImag 24
theorem yr24_0 : block (angChecks 24 a24 b24) 0 34 = true := angBlock_to_block 24 a24 b24 0 34 (by decide +kernel)
theorem yr24_1 : block (angChecks 24 a24 b24) 34 34 = true := angBlock_to_block 24 a24 b24 34 34 (by decide +kernel)
theorem yr24_2 : block (angChecks 24 a24 b24) 68 34 = true := angBlock_to_block 24 a24 b24 68 34 (by decide +kernel)
theorem yr24_3 : block (angChecks 24 a24 b24) 102 34 = true := angBlock_to_block 24 a24 b24 102 34 (by decide +kernel)
theorem yr24_4 : block (angChecks 24 a24 b24) 136 34 = true := angBlock_to_block 24 a24 b24 136 34 (by decide +kernel)
theorem yr24_5 : block (angChecks 24 a24 b24) 170 34 = true := angBlock_to_block 24 a24 b24 170 34 (by decide +kernel)
theorem yr24_6 : block (angChecks 24 a24 b24) 204 34 = true := angBlock_to_block 24 a24 b24 204 34 (by decide +kernel)
theorem yr24_7 : block (angChecks 24 a24 b24) 238 34 = true := angBlock_to_block 24 a24 b24 238 34 (by decide +kernel)
theorem yr24_8 : block (angChecks 24 a24 b24) 272 34 = true := angBlock_to_block 24 a24 b24 272 34 (by decide +kernel)
theorem yr24_9 : block (angChecks 24 a24 b24) 306 34 = true := angBlock_to_block 24 a24 b24 306 34 (by decide +kernel)
theorem yr24_10 : block (angChecks 24 a24 b24) 340 34 = true := angBlock_to_block 24 a24 b24 340 34 (by decide +kernel)
theorem yr24_11 : block (angChecks 24 a24 b24) 374 34 = true := angBlock_to_block 24 a24 b24 374 34 (by decide +kernel)
theorem yr24_12 : block (angChecks 24 a24 b24) 408 34 = true := angBlock_to_block 24 a24 b24 408 34 (by decide +kernel)
theorem yr24_13 : block (angChecks 24 a24 b24) 442 34 = true := angBlock_to_block 24 a24 b24 442 34 (by decide +kernel)
theorem yr24_14 : block (angChecks 24 a24 b24) 476 34 = true := angBlock_to_block 24 a24 b24 476 34 (by decide +kernel)
theorem yr24_15 : block (angChecks 24 a24 b24) 510 34 = true := angBlock_to_block 24 a24 b24 510 34 (by decide +kernel)
theorem yr24_16 : block (angChecks 24 a24 b24) 544 34 = true := angBlock_to_block 24 a24 b24 544 34 (by decide +kernel)
theorem yr24_17 : block (angChecks 24 a24 b24) 578 34 = true := angBlock_to_block 24 a24 b24 578 34 (by decide +kernel)
theorem yr24_18 : block (angChecks 24 a24 b24) 612 34 = true := angBlock_to_block 24 a24 b24 612 34 (by decide +kernel)
theorem yr24_19 : block (angChecks 24 a24 b24) 646 34 = true := angBlock_to_block 24 a24 b24 646 34 (by decide +kernel)
theorem yr24_20 : block (angChecks 24 a24 b24) 680 34 = true := angBlock_to_block 24 a24 b24 680 34 (by decide +kernel)
theorem yr24_21 : block (angChecks 24 a24 b24) 714 34 = true := angBlock_to_block 24 a24 b24 714 34 (by decide +kernel)
theorem yr24_22 : block (angChecks 24 a24 b24) 748 34 = true := angBlock_to_block 24 a24 b24 748 34 (by decide +kernel)
theorem yr24_23 : block (angChecks 24 a24 b24) 782 34 = true := angBlock_to_block 24 a24 b24 782 34 (by decide +kernel)
theorem yr24_24 : block (angChecks 24 a24 b24) 816 34 = true := angBlock_to_block 24 a24 b24 816 34 (by decide +kernel)
theorem yr24_25 : block (angChecks 24 a24 b24) 850 34 = true := angBlock_to_block 24 a24 b24 850 34 (by decide +kernel)
theorem yr24_26 : block (angChecks 24 a24 b24) 884 34 = true := angBlock_to_block 24 a24 b24 884 34 (by decide +kernel)
theorem yr24_27 : block (angChecks 24 a24 b24) 918 34 = true := angBlock_to_block 24 a24 b24 918 34 (by decide +kernel)
theorem yr24_28 : block (angChecks 24 a24 b24) 952 34 = true := angBlock_to_block 24 a24 b24 952 34 (by decide +kernel)
theorem yr24_29 : block (angChecks 24 a24 b24) 986 34 = true := angBlock_to_block 24 a24 b24 986 34 (by decide +kernel)
theorem yr24_30 : block (angChecks 24 a24 b24) 1020 6 = true := angBlock_to_block 24 a24 b24 1020 6 (by decide +kernel)
theorem yr24 : angularOK (ycell 24) (read a24) (read b24) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr24_0 yr24_1 rfl rfl) yr24_2 rfl rfl) yr24_3 rfl rfl) yr24_4 rfl rfl) yr24_5 rfl rfl) yr24_6 rfl rfl) yr24_7 rfl rfl) yr24_8 rfl rfl) yr24_9 rfl rfl) yr24_10 rfl rfl) yr24_11 rfl rfl) yr24_12 rfl rfl) yr24_13 rfl rfl) yr24_14 rfl rfl) yr24_15 rfl rfl) yr24_16 rfl rfl) yr24_17 rfl rfl) yr24_18 rfl rfl) yr24_19 rfl rfl) yr24_20 rfl rfl) yr24_21 rfl rfl) yr24_22 rfl rfl) yr24_23 rfl rfl) yr24_24 rfl rfl) yr24_25 rfl rfl) yr24_26 rfl rfl) yr24_27 rfl rfl) yr24_28 rfl rfl) yr24_29 rfl rfl) yr24_30 rfl rfl) (by decide +kernel)

def yv24 : PackedRows := yPacked 24
theorem yt24_0 : block (taylorOK (read b24) yv24) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 0 65 (by decide +kernel)
theorem yt24_1 : block (taylorOK (read b24) yv24) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 65 65 (by decide +kernel)
theorem yt24_2 : block (taylorOK (read b24) yv24) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 130 65 (by decide +kernel)
theorem yt24_3 : block (taylorOK (read b24) yv24) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 195 65 (by decide +kernel)
theorem yt24_4 : block (taylorOK (read b24) yv24) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 260 65 (by decide +kernel)
theorem yt24_5 : block (taylorOK (read b24) yv24) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 325 65 (by decide +kernel)
theorem yt24_6 : block (taylorOK (read b24) yv24) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 390 65 (by decide +kernel)
theorem yt24_7 : block (taylorOK (read b24) yv24) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 455 65 (by decide +kernel)
theorem yt24_8 : block (taylorOK (read b24) yv24) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 520 65 (by decide +kernel)
theorem yt24_9 : block (taylorOK (read b24) yv24) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 585 65 (by decide +kernel)
theorem yt24_10 : block (taylorOK (read b24) yv24) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 650 65 (by decide +kernel)
theorem yt24_11 : block (taylorOK (read b24) yv24) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 715 65 (by decide +kernel)
theorem yt24_12 : block (taylorOK (read b24) yv24) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 780 65 (by decide +kernel)
theorem yt24_13 : block (taylorOK (read b24) yv24) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 845 65 (by decide +kernel)
theorem yt24_14 : block (taylorOK (read b24) yv24) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 910 65 (by decide +kernel)
theorem yt24_15 : block (taylorOK (read b24) yv24) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b24 yv24 975 51 (by decide +kernel)
theorem yt24 : every (taylorOK (read b24) yv24) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt24_0 yt24_1 rfl rfl) yt24_2 rfl rfl) yt24_3 rfl rfl) yt24_4 rfl rfl) yt24_5 rfl rfl) yt24_6 rfl rfl) yt24_7 rfl rfl) yt24_8 rfl rfl) yt24_9 rfl rfl) yt24_10 rfl rfl) yt24_11 rfl rfl) yt24_12 rfl rfl) yt24_13 rfl rfl) yt24_14 rfl rfl) yt24_15 rfl rfl)
theorem yc24_0 : block (columnOK true (flip 24) yv24 ws angular24) 0 1 = true := by decide +kernel
theorem yc24_1 : block (columnOK true (flip 24) yv24 ws angular24) 1 1 = true := by decide +kernel
theorem yc24_2 : block (columnOK true (flip 24) yv24 ws angular24) 2 1 = true := by decide +kernel
theorem yc24_3 : block (columnOK true (flip 24) yv24 ws angular24) 3 1 = true := by decide +kernel
theorem yc24_4 : block (columnOK true (flip 24) yv24 ws angular24) 4 1 = true := by decide +kernel
theorem yc24_5 : block (columnOK true (flip 24) yv24 ws angular24) 5 1 = true := by decide +kernel
theorem yc24_6 : block (columnOK true (flip 24) yv24 ws angular24) 6 1 = true := by decide +kernel
theorem yc24_7 : block (columnOK true (flip 24) yv24 ws angular24) 7 1 = true := by decide +kernel
theorem yc24_8 : block (columnOK true (flip 24) yv24 ws angular24) 8 1 = true := by decide +kernel
theorem yc24_9 : block (columnOK true (flip 24) yv24 ws angular24) 9 1 = true := by decide +kernel
theorem yc24_10 : block (columnOK true (flip 24) yv24 ws angular24) 10 1 = true := by decide +kernel
theorem yc24_11 : block (columnOK true (flip 24) yv24 ws angular24) 11 1 = true := by decide +kernel
theorem yc24_12 : block (columnOK true (flip 24) yv24 ws angular24) 12 1 = true := by decide +kernel
theorem yc24_13 : block (columnOK true (flip 24) yv24 ws angular24) 13 1 = true := by decide +kernel
theorem yc24_14 : block (columnOK true (flip 24) yv24 ws angular24) 14 1 = true := by decide +kernel
theorem yc24_15 : block (columnOK true (flip 24) yv24 ws angular24) 15 1 = true := by decide +kernel
theorem yc24_16 : block (columnOK true (flip 24) yv24 ws angular24) 16 1 = true := by decide +kernel
theorem yc24_17 : block (columnOK true (flip 24) yv24 ws angular24) 17 1 = true := by decide +kernel
theorem yc24_18 : block (columnOK true (flip 24) yv24 ws angular24) 18 1 = true := by decide +kernel
theorem yc24_19 : block (columnOK true (flip 24) yv24 ws angular24) 19 1 = true := by decide +kernel
theorem yc24_20 : block (columnOK true (flip 24) yv24 ws angular24) 20 1 = true := by decide +kernel
theorem yc24_21 : block (columnOK true (flip 24) yv24 ws angular24) 21 1 = true := by decide +kernel
theorem yc24_22 : block (columnOK true (flip 24) yv24 ws angular24) 22 1 = true := by decide +kernel
theorem yc24_23 : block (columnOK true (flip 24) yv24 ws angular24) 23 1 = true := by decide +kernel
theorem yc24_24 : block (columnOK true (flip 24) yv24 ws angular24) 24 1 = true := by decide +kernel
theorem yc24_25 : block (columnOK true (flip 24) yv24 ws angular24) 25 1 = true := by decide +kernel
theorem yc24_26 : block (columnOK true (flip 24) yv24 ws angular24) 26 1 = true := by decide +kernel
theorem yc24_27 : block (columnOK true (flip 24) yv24 ws angular24) 27 1 = true := by decide +kernel
theorem yc24_28 : block (columnOK true (flip 24) yv24 ws angular24) 28 1 = true := by decide +kernel
theorem yc24_29 : block (columnOK true (flip 24) yv24 ws angular24) 29 1 = true := by decide +kernel
theorem yc24_30 : block (columnOK true (flip 24) yv24 ws angular24) 30 1 = true := by decide +kernel
theorem yc24_31 : block (columnOK true (flip 24) yv24 ws angular24) 31 1 = true := by decide +kernel
theorem yc24_32 : block (columnOK true (flip 24) yv24 ws angular24) 32 1 = true := by decide +kernel
theorem yc24_33 : block (columnOK true (flip 24) yv24 ws angular24) 33 1 = true := by decide +kernel
theorem yc24_34 : block (columnOK true (flip 24) yv24 ws angular24) 34 1 = true := by decide +kernel
theorem yc24_35 : block (columnOK true (flip 24) yv24 ws angular24) 35 1 = true := by decide +kernel
theorem yc24_36 : block (columnOK true (flip 24) yv24 ws angular24) 36 1 = true := by decide +kernel
theorem yc24_37 : block (columnOK true (flip 24) yv24 ws angular24) 37 1 = true := by decide +kernel
theorem yc24_38 : block (columnOK true (flip 24) yv24 ws angular24) 38 1 = true := by decide +kernel
theorem yc24_39 : block (columnOK true (flip 24) yv24 ws angular24) 39 1 = true := by decide +kernel
theorem yc24_40 : block (columnOK true (flip 24) yv24 ws angular24) 40 1 = true := by decide +kernel
theorem yc24_41 : block (columnOK true (flip 24) yv24 ws angular24) 41 1 = true := by decide +kernel
theorem yc24_42 : block (columnOK true (flip 24) yv24 ws angular24) 42 1 = true := by decide +kernel
theorem yc24_43 : block (columnOK true (flip 24) yv24 ws angular24) 43 1 = true := by decide +kernel
theorem yc24_44 : block (columnOK true (flip 24) yv24 ws angular24) 44 1 = true := by decide +kernel
theorem yc24_45 : block (columnOK true (flip 24) yv24 ws angular24) 45 1 = true := by decide +kernel
theorem yc24_46 : block (columnOK true (flip 24) yv24 ws angular24) 46 1 = true := by decide +kernel
theorem yc24_47 : block (columnOK true (flip 24) yv24 ws angular24) 47 1 = true := by decide +kernel
theorem yc24_48 : block (columnOK true (flip 24) yv24 ws angular24) 48 1 = true := by decide +kernel
theorem yc24_49 : block (columnOK true (flip 24) yv24 ws angular24) 49 1 = true := by decide +kernel
theorem yc24_50 : block (columnOK true (flip 24) yv24 ws angular24) 50 1 = true := by decide +kernel
theorem yc24_51 : block (columnOK true (flip 24) yv24 ws angular24) 51 1 = true := by decide +kernel
theorem yc24_52 : block (columnOK true (flip 24) yv24 ws angular24) 52 1 = true := by decide +kernel
theorem yc24_53 : block (columnOK true (flip 24) yv24 ws angular24) 53 1 = true := by decide +kernel
theorem yc24_54 : block (columnOK true (flip 24) yv24 ws angular24) 54 1 = true := by decide +kernel
theorem yc24_55 : block (columnOK true (flip 24) yv24 ws angular24) 55 1 = true := by decide +kernel
theorem yc24_56 : block (columnOK true (flip 24) yv24 ws angular24) 56 1 = true := by decide +kernel
theorem yc24_57 : block (columnOK true (flip 24) yv24 ws angular24) 57 1 = true := by decide +kernel
theorem yc24_58 : block (columnOK true (flip 24) yv24 ws angular24) 58 1 = true := by decide +kernel
theorem yc24_59 : block (columnOK true (flip 24) yv24 ws angular24) 59 1 = true := by decide +kernel
theorem yc24_60 : block (columnOK true (flip 24) yv24 ws angular24) 60 1 = true := by decide +kernel
theorem yc24 : every (columnOK true (flip 24) yv24 ws angular24) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc24_0 yc24_1 rfl rfl) yc24_2 rfl rfl) yc24_3 rfl rfl) yc24_4 rfl rfl) yc24_5 rfl rfl) yc24_6 rfl rfl) yc24_7 rfl rfl) yc24_8 rfl rfl) yc24_9 rfl rfl) yc24_10 rfl rfl) yc24_11 rfl rfl) yc24_12 rfl rfl) yc24_13 rfl rfl) yc24_14 rfl rfl) yc24_15 rfl rfl) yc24_16 rfl rfl) yc24_17 rfl rfl) yc24_18 rfl rfl) yc24_19 rfl rfl) yc24_20 rfl rfl) yc24_21 rfl rfl) yc24_22 rfl rfl) yc24_23 rfl rfl) yc24_24 rfl rfl) yc24_25 rfl rfl) yc24_26 rfl rfl) yc24_27 rfl rfl) yc24_28 rfl rfl) yc24_29 rfl rfl) yc24_30 rfl rfl) yc24_31 rfl rfl) yc24_32 rfl rfl) yc24_33 rfl rfl) yc24_34 rfl rfl) yc24_35 rfl rfl) yc24_36 rfl rfl) yc24_37 rfl rfl) yc24_38 rfl rfl) yc24_39 rfl rfl) yc24_40 rfl rfl) yc24_41 rfl rfl) yc24_42 rfl rfl) yc24_43 rfl rfl) yc24_44 rfl rfl) yc24_45 rfl rfl) yc24_46 rfl rfl) yc24_47 rfl rfl) yc24_48 rfl rfl) yc24_49 rfl rfl) yc24_50 rfl rfl) yc24_51 rfl rfl) yc24_52 rfl rfl) yc24_53 rfl rfl) yc24_54 rfl rfl) yc24_55 rfl rfl) yc24_56 rfl rfl) yc24_57 rfl rfl) yc24_58 rfl rfl) yc24_59 rfl rfl) yc24_60 rfl rfl)
theorem yl24 : link 1026 true (flip 24) (read b24) yv24 ws angular24 = true :=
  linkFull yt24 yc24 (by decide +kernel)
theorem mid24 : intermediateOK angular24 = true := by decide +kernel
theorem yc121_0 : block (columnOK true (flip 121) yv24 ws angular121) 0 1 = true := by decide +kernel
theorem yc121_1 : block (columnOK true (flip 121) yv24 ws angular121) 1 1 = true := by decide +kernel
theorem yc121_2 : block (columnOK true (flip 121) yv24 ws angular121) 2 1 = true := by decide +kernel
theorem yc121_3 : block (columnOK true (flip 121) yv24 ws angular121) 3 1 = true := by decide +kernel
theorem yc121_4 : block (columnOK true (flip 121) yv24 ws angular121) 4 1 = true := by decide +kernel
theorem yc121_5 : block (columnOK true (flip 121) yv24 ws angular121) 5 1 = true := by decide +kernel
theorem yc121_6 : block (columnOK true (flip 121) yv24 ws angular121) 6 1 = true := by decide +kernel
theorem yc121_7 : block (columnOK true (flip 121) yv24 ws angular121) 7 1 = true := by decide +kernel
theorem yc121_8 : block (columnOK true (flip 121) yv24 ws angular121) 8 1 = true := by decide +kernel
theorem yc121_9 : block (columnOK true (flip 121) yv24 ws angular121) 9 1 = true := by decide +kernel
theorem yc121_10 : block (columnOK true (flip 121) yv24 ws angular121) 10 1 = true := by decide +kernel
theorem yc121_11 : block (columnOK true (flip 121) yv24 ws angular121) 11 1 = true := by decide +kernel
theorem yc121_12 : block (columnOK true (flip 121) yv24 ws angular121) 12 1 = true := by decide +kernel
theorem yc121_13 : block (columnOK true (flip 121) yv24 ws angular121) 13 1 = true := by decide +kernel
theorem yc121_14 : block (columnOK true (flip 121) yv24 ws angular121) 14 1 = true := by decide +kernel
theorem yc121_15 : block (columnOK true (flip 121) yv24 ws angular121) 15 1 = true := by decide +kernel
theorem yc121_16 : block (columnOK true (flip 121) yv24 ws angular121) 16 1 = true := by decide +kernel
theorem yc121_17 : block (columnOK true (flip 121) yv24 ws angular121) 17 1 = true := by decide +kernel
theorem yc121_18 : block (columnOK true (flip 121) yv24 ws angular121) 18 1 = true := by decide +kernel
theorem yc121_19 : block (columnOK true (flip 121) yv24 ws angular121) 19 1 = true := by decide +kernel
theorem yc121_20 : block (columnOK true (flip 121) yv24 ws angular121) 20 1 = true := by decide +kernel
theorem yc121_21 : block (columnOK true (flip 121) yv24 ws angular121) 21 1 = true := by decide +kernel
theorem yc121_22 : block (columnOK true (flip 121) yv24 ws angular121) 22 1 = true := by decide +kernel
theorem yc121_23 : block (columnOK true (flip 121) yv24 ws angular121) 23 1 = true := by decide +kernel
theorem yc121_24 : block (columnOK true (flip 121) yv24 ws angular121) 24 1 = true := by decide +kernel
theorem yc121_25 : block (columnOK true (flip 121) yv24 ws angular121) 25 1 = true := by decide +kernel
theorem yc121_26 : block (columnOK true (flip 121) yv24 ws angular121) 26 1 = true := by decide +kernel
theorem yc121_27 : block (columnOK true (flip 121) yv24 ws angular121) 27 1 = true := by decide +kernel
theorem yc121_28 : block (columnOK true (flip 121) yv24 ws angular121) 28 1 = true := by decide +kernel
theorem yc121_29 : block (columnOK true (flip 121) yv24 ws angular121) 29 1 = true := by decide +kernel
theorem yc121_30 : block (columnOK true (flip 121) yv24 ws angular121) 30 1 = true := by decide +kernel
theorem yc121_31 : block (columnOK true (flip 121) yv24 ws angular121) 31 1 = true := by decide +kernel
theorem yc121_32 : block (columnOK true (flip 121) yv24 ws angular121) 32 1 = true := by decide +kernel
theorem yc121_33 : block (columnOK true (flip 121) yv24 ws angular121) 33 1 = true := by decide +kernel
theorem yc121_34 : block (columnOK true (flip 121) yv24 ws angular121) 34 1 = true := by decide +kernel
theorem yc121_35 : block (columnOK true (flip 121) yv24 ws angular121) 35 1 = true := by decide +kernel
theorem yc121_36 : block (columnOK true (flip 121) yv24 ws angular121) 36 1 = true := by decide +kernel
theorem yc121_37 : block (columnOK true (flip 121) yv24 ws angular121) 37 1 = true := by decide +kernel
theorem yc121_38 : block (columnOK true (flip 121) yv24 ws angular121) 38 1 = true := by decide +kernel
theorem yc121_39 : block (columnOK true (flip 121) yv24 ws angular121) 39 1 = true := by decide +kernel
theorem yc121_40 : block (columnOK true (flip 121) yv24 ws angular121) 40 1 = true := by decide +kernel
theorem yc121_41 : block (columnOK true (flip 121) yv24 ws angular121) 41 1 = true := by decide +kernel
theorem yc121_42 : block (columnOK true (flip 121) yv24 ws angular121) 42 1 = true := by decide +kernel
theorem yc121_43 : block (columnOK true (flip 121) yv24 ws angular121) 43 1 = true := by decide +kernel
theorem yc121_44 : block (columnOK true (flip 121) yv24 ws angular121) 44 1 = true := by decide +kernel
theorem yc121_45 : block (columnOK true (flip 121) yv24 ws angular121) 45 1 = true := by decide +kernel
theorem yc121_46 : block (columnOK true (flip 121) yv24 ws angular121) 46 1 = true := by decide +kernel
theorem yc121_47 : block (columnOK true (flip 121) yv24 ws angular121) 47 1 = true := by decide +kernel
theorem yc121_48 : block (columnOK true (flip 121) yv24 ws angular121) 48 1 = true := by decide +kernel
theorem yc121_49 : block (columnOK true (flip 121) yv24 ws angular121) 49 1 = true := by decide +kernel
theorem yc121_50 : block (columnOK true (flip 121) yv24 ws angular121) 50 1 = true := by decide +kernel
theorem yc121_51 : block (columnOK true (flip 121) yv24 ws angular121) 51 1 = true := by decide +kernel
theorem yc121_52 : block (columnOK true (flip 121) yv24 ws angular121) 52 1 = true := by decide +kernel
theorem yc121_53 : block (columnOK true (flip 121) yv24 ws angular121) 53 1 = true := by decide +kernel
theorem yc121_54 : block (columnOK true (flip 121) yv24 ws angular121) 54 1 = true := by decide +kernel
theorem yc121_55 : block (columnOK true (flip 121) yv24 ws angular121) 55 1 = true := by decide +kernel
theorem yc121_56 : block (columnOK true (flip 121) yv24 ws angular121) 56 1 = true := by decide +kernel
theorem yc121_57 : block (columnOK true (flip 121) yv24 ws angular121) 57 1 = true := by decide +kernel
theorem yc121_58 : block (columnOK true (flip 121) yv24 ws angular121) 58 1 = true := by decide +kernel
theorem yc121_59 : block (columnOK true (flip 121) yv24 ws angular121) 59 1 = true := by decide +kernel
theorem yc121_60 : block (columnOK true (flip 121) yv24 ws angular121) 60 1 = true := by decide +kernel
theorem yc121 : every (columnOK true (flip 121) yv24 ws angular121) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc121_0 yc121_1 rfl rfl) yc121_2 rfl rfl) yc121_3 rfl rfl) yc121_4 rfl rfl) yc121_5 rfl rfl) yc121_6 rfl rfl) yc121_7 rfl rfl) yc121_8 rfl rfl) yc121_9 rfl rfl) yc121_10 rfl rfl) yc121_11 rfl rfl) yc121_12 rfl rfl) yc121_13 rfl rfl) yc121_14 rfl rfl) yc121_15 rfl rfl) yc121_16 rfl rfl) yc121_17 rfl rfl) yc121_18 rfl rfl) yc121_19 rfl rfl) yc121_20 rfl rfl) yc121_21 rfl rfl) yc121_22 rfl rfl) yc121_23 rfl rfl) yc121_24 rfl rfl) yc121_25 rfl rfl) yc121_26 rfl rfl) yc121_27 rfl rfl) yc121_28 rfl rfl) yc121_29 rfl rfl) yc121_30 rfl rfl) yc121_31 rfl rfl) yc121_32 rfl rfl) yc121_33 rfl rfl) yc121_34 rfl rfl) yc121_35 rfl rfl) yc121_36 rfl rfl) yc121_37 rfl rfl) yc121_38 rfl rfl) yc121_39 rfl rfl) yc121_40 rfl rfl) yc121_41 rfl rfl) yc121_42 rfl rfl) yc121_43 rfl rfl) yc121_44 rfl rfl) yc121_45 rfl rfl) yc121_46 rfl rfl) yc121_47 rfl rfl) yc121_48 rfl rfl) yc121_49 rfl rfl) yc121_50 rfl rfl) yc121_51 rfl rfl) yc121_52 rfl rfl) yc121_53 rfl rfl) yc121_54 rfl rfl) yc121_55 rfl rfl) yc121_56 rfl rfl) yc121_57 rfl rfl) yc121_58 rfl rfl) yc121_59 rfl rfl) yc121_60 rfl rfl)
theorem yl121 : link 1026 true (flip 121) (read b24) yv24 ws angular121 = true :=
  linkFull yt24 yc121 (by decide +kernel)
theorem mid121 : intermediateOK angular121 = true := by decide +kernel
