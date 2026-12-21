import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a86 : Data := yReal 86
def b86 : Data := yImag 86
theorem yr86_0 : block (angChecks 86 a86 b86) 0 34 = true := angBlock_to_block 86 a86 b86 0 34 (by decide +kernel)
theorem yr86_1 : block (angChecks 86 a86 b86) 34 34 = true := angBlock_to_block 86 a86 b86 34 34 (by decide +kernel)
theorem yr86_2 : block (angChecks 86 a86 b86) 68 34 = true := angBlock_to_block 86 a86 b86 68 34 (by decide +kernel)
theorem yr86_3 : block (angChecks 86 a86 b86) 102 34 = true := angBlock_to_block 86 a86 b86 102 34 (by decide +kernel)
theorem yr86_4 : block (angChecks 86 a86 b86) 136 34 = true := angBlock_to_block 86 a86 b86 136 34 (by decide +kernel)
theorem yr86_5 : block (angChecks 86 a86 b86) 170 34 = true := angBlock_to_block 86 a86 b86 170 34 (by decide +kernel)
theorem yr86_6 : block (angChecks 86 a86 b86) 204 34 = true := angBlock_to_block 86 a86 b86 204 34 (by decide +kernel)
theorem yr86_7 : block (angChecks 86 a86 b86) 238 34 = true := angBlock_to_block 86 a86 b86 238 34 (by decide +kernel)
theorem yr86_8 : block (angChecks 86 a86 b86) 272 34 = true := angBlock_to_block 86 a86 b86 272 34 (by decide +kernel)
theorem yr86_9 : block (angChecks 86 a86 b86) 306 34 = true := angBlock_to_block 86 a86 b86 306 34 (by decide +kernel)
theorem yr86_10 : block (angChecks 86 a86 b86) 340 34 = true := angBlock_to_block 86 a86 b86 340 34 (by decide +kernel)
theorem yr86_11 : block (angChecks 86 a86 b86) 374 34 = true := angBlock_to_block 86 a86 b86 374 34 (by decide +kernel)
theorem yr86_12 : block (angChecks 86 a86 b86) 408 34 = true := angBlock_to_block 86 a86 b86 408 34 (by decide +kernel)
theorem yr86_13 : block (angChecks 86 a86 b86) 442 34 = true := angBlock_to_block 86 a86 b86 442 34 (by decide +kernel)
theorem yr86_14 : block (angChecks 86 a86 b86) 476 34 = true := angBlock_to_block 86 a86 b86 476 34 (by decide +kernel)
theorem yr86_15 : block (angChecks 86 a86 b86) 510 34 = true := angBlock_to_block 86 a86 b86 510 34 (by decide +kernel)
theorem yr86_16 : block (angChecks 86 a86 b86) 544 34 = true := angBlock_to_block 86 a86 b86 544 34 (by decide +kernel)
theorem yr86_17 : block (angChecks 86 a86 b86) 578 34 = true := angBlock_to_block 86 a86 b86 578 34 (by decide +kernel)
theorem yr86_18 : block (angChecks 86 a86 b86) 612 34 = true := angBlock_to_block 86 a86 b86 612 34 (by decide +kernel)
theorem yr86_19 : block (angChecks 86 a86 b86) 646 34 = true := angBlock_to_block 86 a86 b86 646 34 (by decide +kernel)
theorem yr86_20 : block (angChecks 86 a86 b86) 680 34 = true := angBlock_to_block 86 a86 b86 680 34 (by decide +kernel)
theorem yr86_21 : block (angChecks 86 a86 b86) 714 34 = true := angBlock_to_block 86 a86 b86 714 34 (by decide +kernel)
theorem yr86_22 : block (angChecks 86 a86 b86) 748 34 = true := angBlock_to_block 86 a86 b86 748 34 (by decide +kernel)
theorem yr86_23 : block (angChecks 86 a86 b86) 782 34 = true := angBlock_to_block 86 a86 b86 782 34 (by decide +kernel)
theorem yr86_24 : block (angChecks 86 a86 b86) 816 34 = true := angBlock_to_block 86 a86 b86 816 34 (by decide +kernel)
theorem yr86_25 : block (angChecks 86 a86 b86) 850 34 = true := angBlock_to_block 86 a86 b86 850 34 (by decide +kernel)
theorem yr86_26 : block (angChecks 86 a86 b86) 884 34 = true := angBlock_to_block 86 a86 b86 884 34 (by decide +kernel)
theorem yr86_27 : block (angChecks 86 a86 b86) 918 34 = true := angBlock_to_block 86 a86 b86 918 34 (by decide +kernel)
theorem yr86_28 : block (angChecks 86 a86 b86) 952 34 = true := angBlock_to_block 86 a86 b86 952 34 (by decide +kernel)
theorem yr86_29 : block (angChecks 86 a86 b86) 986 34 = true := angBlock_to_block 86 a86 b86 986 34 (by decide +kernel)
theorem yr86_30 : block (angChecks 86 a86 b86) 1020 6 = true := angBlock_to_block 86 a86 b86 1020 6 (by decide +kernel)
theorem yr86 : angularOK (ycell 86) (read a86) (read b86) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr86_0 yr86_1 rfl rfl) yr86_2 rfl rfl) yr86_3 rfl rfl) yr86_4 rfl rfl) yr86_5 rfl rfl) yr86_6 rfl rfl) yr86_7 rfl rfl) yr86_8 rfl rfl) yr86_9 rfl rfl) yr86_10 rfl rfl) yr86_11 rfl rfl) yr86_12 rfl rfl) yr86_13 rfl rfl) yr86_14 rfl rfl) yr86_15 rfl rfl) yr86_16 rfl rfl) yr86_17 rfl rfl) yr86_18 rfl rfl) yr86_19 rfl rfl) yr86_20 rfl rfl) yr86_21 rfl rfl) yr86_22 rfl rfl) yr86_23 rfl rfl) yr86_24 rfl rfl) yr86_25 rfl rfl) yr86_26 rfl rfl) yr86_27 rfl rfl) yr86_28 rfl rfl) yr86_29 rfl rfl) yr86_30 rfl rfl) (by decide +kernel)

def yv86 : PackedRows := yPacked 86
theorem yt86_0 : block (taylorOK (read b86) yv86) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 0 65 (by decide +kernel)
theorem yt86_1 : block (taylorOK (read b86) yv86) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 65 65 (by decide +kernel)
theorem yt86_2 : block (taylorOK (read b86) yv86) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 130 65 (by decide +kernel)
theorem yt86_3 : block (taylorOK (read b86) yv86) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 195 65 (by decide +kernel)
theorem yt86_4 : block (taylorOK (read b86) yv86) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 260 65 (by decide +kernel)
theorem yt86_5 : block (taylorOK (read b86) yv86) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 325 65 (by decide +kernel)
theorem yt86_6 : block (taylorOK (read b86) yv86) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 390 65 (by decide +kernel)
theorem yt86_7 : block (taylorOK (read b86) yv86) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 455 65 (by decide +kernel)
theorem yt86_8 : block (taylorOK (read b86) yv86) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 520 65 (by decide +kernel)
theorem yt86_9 : block (taylorOK (read b86) yv86) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 585 65 (by decide +kernel)
theorem yt86_10 : block (taylorOK (read b86) yv86) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 650 65 (by decide +kernel)
theorem yt86_11 : block (taylorOK (read b86) yv86) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 715 65 (by decide +kernel)
theorem yt86_12 : block (taylorOK (read b86) yv86) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 780 65 (by decide +kernel)
theorem yt86_13 : block (taylorOK (read b86) yv86) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 845 65 (by decide +kernel)
theorem yt86_14 : block (taylorOK (read b86) yv86) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 910 65 (by decide +kernel)
theorem yt86_15 : block (taylorOK (read b86) yv86) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b86 yv86 975 51 (by decide +kernel)
theorem yt86 : every (taylorOK (read b86) yv86) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt86_0 yt86_1 rfl rfl) yt86_2 rfl rfl) yt86_3 rfl rfl) yt86_4 rfl rfl) yt86_5 rfl rfl) yt86_6 rfl rfl) yt86_7 rfl rfl) yt86_8 rfl rfl) yt86_9 rfl rfl) yt86_10 rfl rfl) yt86_11 rfl rfl) yt86_12 rfl rfl) yt86_13 rfl rfl) yt86_14 rfl rfl) yt86_15 rfl rfl)
theorem yc86_0 : block (columnOK true (flip 86) yv86 ws angular86) 0 1 = true := by decide +kernel
theorem yc86_1 : block (columnOK true (flip 86) yv86 ws angular86) 1 1 = true := by decide +kernel
theorem yc86_2 : block (columnOK true (flip 86) yv86 ws angular86) 2 1 = true := by decide +kernel
theorem yc86_3 : block (columnOK true (flip 86) yv86 ws angular86) 3 1 = true := by decide +kernel
theorem yc86_4 : block (columnOK true (flip 86) yv86 ws angular86) 4 1 = true := by decide +kernel
theorem yc86_5 : block (columnOK true (flip 86) yv86 ws angular86) 5 1 = true := by decide +kernel
theorem yc86_6 : block (columnOK true (flip 86) yv86 ws angular86) 6 1 = true := by decide +kernel
theorem yc86_7 : block (columnOK true (flip 86) yv86 ws angular86) 7 1 = true := by decide +kernel
theorem yc86_8 : block (columnOK true (flip 86) yv86 ws angular86) 8 1 = true := by decide +kernel
theorem yc86_9 : block (columnOK true (flip 86) yv86 ws angular86) 9 1 = true := by decide +kernel
theorem yc86_10 : block (columnOK true (flip 86) yv86 ws angular86) 10 1 = true := by decide +kernel
theorem yc86_11 : block (columnOK true (flip 86) yv86 ws angular86) 11 1 = true := by decide +kernel
theorem yc86_12 : block (columnOK true (flip 86) yv86 ws angular86) 12 1 = true := by decide +kernel
theorem yc86_13 : block (columnOK true (flip 86) yv86 ws angular86) 13 1 = true := by decide +kernel
theorem yc86_14 : block (columnOK true (flip 86) yv86 ws angular86) 14 1 = true := by decide +kernel
theorem yc86_15 : block (columnOK true (flip 86) yv86 ws angular86) 15 1 = true := by decide +kernel
theorem yc86_16 : block (columnOK true (flip 86) yv86 ws angular86) 16 1 = true := by decide +kernel
theorem yc86_17 : block (columnOK true (flip 86) yv86 ws angular86) 17 1 = true := by decide +kernel
theorem yc86_18 : block (columnOK true (flip 86) yv86 ws angular86) 18 1 = true := by decide +kernel
theorem yc86_19 : block (columnOK true (flip 86) yv86 ws angular86) 19 1 = true := by decide +kernel
theorem yc86_20 : block (columnOK true (flip 86) yv86 ws angular86) 20 1 = true := by decide +kernel
theorem yc86_21 : block (columnOK true (flip 86) yv86 ws angular86) 21 1 = true := by decide +kernel
theorem yc86_22 : block (columnOK true (flip 86) yv86 ws angular86) 22 1 = true := by decide +kernel
theorem yc86_23 : block (columnOK true (flip 86) yv86 ws angular86) 23 1 = true := by decide +kernel
theorem yc86_24 : block (columnOK true (flip 86) yv86 ws angular86) 24 1 = true := by decide +kernel
theorem yc86_25 : block (columnOK true (flip 86) yv86 ws angular86) 25 1 = true := by decide +kernel
theorem yc86_26 : block (columnOK true (flip 86) yv86 ws angular86) 26 1 = true := by decide +kernel
theorem yc86_27 : block (columnOK true (flip 86) yv86 ws angular86) 27 1 = true := by decide +kernel
theorem yc86_28 : block (columnOK true (flip 86) yv86 ws angular86) 28 1 = true := by decide +kernel
theorem yc86_29 : block (columnOK true (flip 86) yv86 ws angular86) 29 1 = true := by decide +kernel
theorem yc86_30 : block (columnOK true (flip 86) yv86 ws angular86) 30 1 = true := by decide +kernel
theorem yc86_31 : block (columnOK true (flip 86) yv86 ws angular86) 31 1 = true := by decide +kernel
theorem yc86_32 : block (columnOK true (flip 86) yv86 ws angular86) 32 1 = true := by decide +kernel
theorem yc86_33 : block (columnOK true (flip 86) yv86 ws angular86) 33 1 = true := by decide +kernel
theorem yc86_34 : block (columnOK true (flip 86) yv86 ws angular86) 34 1 = true := by decide +kernel
theorem yc86_35 : block (columnOK true (flip 86) yv86 ws angular86) 35 1 = true := by decide +kernel
theorem yc86_36 : block (columnOK true (flip 86) yv86 ws angular86) 36 1 = true := by decide +kernel
theorem yc86_37 : block (columnOK true (flip 86) yv86 ws angular86) 37 1 = true := by decide +kernel
theorem yc86_38 : block (columnOK true (flip 86) yv86 ws angular86) 38 1 = true := by decide +kernel
theorem yc86_39 : block (columnOK true (flip 86) yv86 ws angular86) 39 1 = true := by decide +kernel
theorem yc86_40 : block (columnOK true (flip 86) yv86 ws angular86) 40 1 = true := by decide +kernel
theorem yc86_41 : block (columnOK true (flip 86) yv86 ws angular86) 41 1 = true := by decide +kernel
theorem yc86_42 : block (columnOK true (flip 86) yv86 ws angular86) 42 1 = true := by decide +kernel
theorem yc86_43 : block (columnOK true (flip 86) yv86 ws angular86) 43 1 = true := by decide +kernel
theorem yc86_44 : block (columnOK true (flip 86) yv86 ws angular86) 44 1 = true := by decide +kernel
theorem yc86_45 : block (columnOK true (flip 86) yv86 ws angular86) 45 1 = true := by decide +kernel
theorem yc86_46 : block (columnOK true (flip 86) yv86 ws angular86) 46 1 = true := by decide +kernel
theorem yc86_47 : block (columnOK true (flip 86) yv86 ws angular86) 47 1 = true := by decide +kernel
theorem yc86_48 : block (columnOK true (flip 86) yv86 ws angular86) 48 1 = true := by decide +kernel
theorem yc86_49 : block (columnOK true (flip 86) yv86 ws angular86) 49 1 = true := by decide +kernel
theorem yc86_50 : block (columnOK true (flip 86) yv86 ws angular86) 50 1 = true := by decide +kernel
theorem yc86_51 : block (columnOK true (flip 86) yv86 ws angular86) 51 1 = true := by decide +kernel
theorem yc86_52 : block (columnOK true (flip 86) yv86 ws angular86) 52 1 = true := by decide +kernel
theorem yc86_53 : block (columnOK true (flip 86) yv86 ws angular86) 53 1 = true := by decide +kernel
theorem yc86_54 : block (columnOK true (flip 86) yv86 ws angular86) 54 1 = true := by decide +kernel
theorem yc86_55 : block (columnOK true (flip 86) yv86 ws angular86) 55 1 = true := by decide +kernel
theorem yc86_56 : block (columnOK true (flip 86) yv86 ws angular86) 56 1 = true := by decide +kernel
theorem yc86_57 : block (columnOK true (flip 86) yv86 ws angular86) 57 1 = true := by decide +kernel
theorem yc86_58 : block (columnOK true (flip 86) yv86 ws angular86) 58 1 = true := by decide +kernel
theorem yc86_59 : block (columnOK true (flip 86) yv86 ws angular86) 59 1 = true := by decide +kernel
theorem yc86_60 : block (columnOK true (flip 86) yv86 ws angular86) 60 1 = true := by decide +kernel
theorem yc86 : every (columnOK true (flip 86) yv86 ws angular86) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc86_0 yc86_1 rfl rfl) yc86_2 rfl rfl) yc86_3 rfl rfl) yc86_4 rfl rfl) yc86_5 rfl rfl) yc86_6 rfl rfl) yc86_7 rfl rfl) yc86_8 rfl rfl) yc86_9 rfl rfl) yc86_10 rfl rfl) yc86_11 rfl rfl) yc86_12 rfl rfl) yc86_13 rfl rfl) yc86_14 rfl rfl) yc86_15 rfl rfl) yc86_16 rfl rfl) yc86_17 rfl rfl) yc86_18 rfl rfl) yc86_19 rfl rfl) yc86_20 rfl rfl) yc86_21 rfl rfl) yc86_22 rfl rfl) yc86_23 rfl rfl) yc86_24 rfl rfl) yc86_25 rfl rfl) yc86_26 rfl rfl) yc86_27 rfl rfl) yc86_28 rfl rfl) yc86_29 rfl rfl) yc86_30 rfl rfl) yc86_31 rfl rfl) yc86_32 rfl rfl) yc86_33 rfl rfl) yc86_34 rfl rfl) yc86_35 rfl rfl) yc86_36 rfl rfl) yc86_37 rfl rfl) yc86_38 rfl rfl) yc86_39 rfl rfl) yc86_40 rfl rfl) yc86_41 rfl rfl) yc86_42 rfl rfl) yc86_43 rfl rfl) yc86_44 rfl rfl) yc86_45 rfl rfl) yc86_46 rfl rfl) yc86_47 rfl rfl) yc86_48 rfl rfl) yc86_49 rfl rfl) yc86_50 rfl rfl) yc86_51 rfl rfl) yc86_52 rfl rfl) yc86_53 rfl rfl) yc86_54 rfl rfl) yc86_55 rfl rfl) yc86_56 rfl rfl) yc86_57 rfl rfl) yc86_58 rfl rfl) yc86_59 rfl rfl) yc86_60 rfl rfl)
theorem yl86 : link 1026 true (flip 86) (read b86) yv86 ws angular86 = true :=
  linkFull yt86 yc86 (by decide +kernel)
theorem mid86 : intermediateOK angular86 = true := by decide +kernel
theorem yc183_0 : block (columnOK true (flip 183) yv86 ws angular183) 0 1 = true := by decide +kernel
theorem yc183_1 : block (columnOK true (flip 183) yv86 ws angular183) 1 1 = true := by decide +kernel
theorem yc183_2 : block (columnOK true (flip 183) yv86 ws angular183) 2 1 = true := by decide +kernel
theorem yc183_3 : block (columnOK true (flip 183) yv86 ws angular183) 3 1 = true := by decide +kernel
theorem yc183_4 : block (columnOK true (flip 183) yv86 ws angular183) 4 1 = true := by decide +kernel
theorem yc183_5 : block (columnOK true (flip 183) yv86 ws angular183) 5 1 = true := by decide +kernel
theorem yc183_6 : block (columnOK true (flip 183) yv86 ws angular183) 6 1 = true := by decide +kernel
theorem yc183_7 : block (columnOK true (flip 183) yv86 ws angular183) 7 1 = true := by decide +kernel
theorem yc183_8 : block (columnOK true (flip 183) yv86 ws angular183) 8 1 = true := by decide +kernel
theorem yc183_9 : block (columnOK true (flip 183) yv86 ws angular183) 9 1 = true := by decide +kernel
theorem yc183_10 : block (columnOK true (flip 183) yv86 ws angular183) 10 1 = true := by decide +kernel
theorem yc183_11 : block (columnOK true (flip 183) yv86 ws angular183) 11 1 = true := by decide +kernel
theorem yc183_12 : block (columnOK true (flip 183) yv86 ws angular183) 12 1 = true := by decide +kernel
theorem yc183_13 : block (columnOK true (flip 183) yv86 ws angular183) 13 1 = true := by decide +kernel
theorem yc183_14 : block (columnOK true (flip 183) yv86 ws angular183) 14 1 = true := by decide +kernel
theorem yc183_15 : block (columnOK true (flip 183) yv86 ws angular183) 15 1 = true := by decide +kernel
theorem yc183_16 : block (columnOK true (flip 183) yv86 ws angular183) 16 1 = true := by decide +kernel
theorem yc183_17 : block (columnOK true (flip 183) yv86 ws angular183) 17 1 = true := by decide +kernel
theorem yc183_18 : block (columnOK true (flip 183) yv86 ws angular183) 18 1 = true := by decide +kernel
theorem yc183_19 : block (columnOK true (flip 183) yv86 ws angular183) 19 1 = true := by decide +kernel
theorem yc183_20 : block (columnOK true (flip 183) yv86 ws angular183) 20 1 = true := by decide +kernel
theorem yc183_21 : block (columnOK true (flip 183) yv86 ws angular183) 21 1 = true := by decide +kernel
theorem yc183_22 : block (columnOK true (flip 183) yv86 ws angular183) 22 1 = true := by decide +kernel
theorem yc183_23 : block (columnOK true (flip 183) yv86 ws angular183) 23 1 = true := by decide +kernel
theorem yc183_24 : block (columnOK true (flip 183) yv86 ws angular183) 24 1 = true := by decide +kernel
theorem yc183_25 : block (columnOK true (flip 183) yv86 ws angular183) 25 1 = true := by decide +kernel
theorem yc183_26 : block (columnOK true (flip 183) yv86 ws angular183) 26 1 = true := by decide +kernel
theorem yc183_27 : block (columnOK true (flip 183) yv86 ws angular183) 27 1 = true := by decide +kernel
theorem yc183_28 : block (columnOK true (flip 183) yv86 ws angular183) 28 1 = true := by decide +kernel
theorem yc183_29 : block (columnOK true (flip 183) yv86 ws angular183) 29 1 = true := by decide +kernel
theorem yc183_30 : block (columnOK true (flip 183) yv86 ws angular183) 30 1 = true := by decide +kernel
theorem yc183_31 : block (columnOK true (flip 183) yv86 ws angular183) 31 1 = true := by decide +kernel
theorem yc183_32 : block (columnOK true (flip 183) yv86 ws angular183) 32 1 = true := by decide +kernel
theorem yc183_33 : block (columnOK true (flip 183) yv86 ws angular183) 33 1 = true := by decide +kernel
theorem yc183_34 : block (columnOK true (flip 183) yv86 ws angular183) 34 1 = true := by decide +kernel
theorem yc183_35 : block (columnOK true (flip 183) yv86 ws angular183) 35 1 = true := by decide +kernel
theorem yc183_36 : block (columnOK true (flip 183) yv86 ws angular183) 36 1 = true := by decide +kernel
theorem yc183_37 : block (columnOK true (flip 183) yv86 ws angular183) 37 1 = true := by decide +kernel
theorem yc183_38 : block (columnOK true (flip 183) yv86 ws angular183) 38 1 = true := by decide +kernel
theorem yc183_39 : block (columnOK true (flip 183) yv86 ws angular183) 39 1 = true := by decide +kernel
theorem yc183_40 : block (columnOK true (flip 183) yv86 ws angular183) 40 1 = true := by decide +kernel
theorem yc183_41 : block (columnOK true (flip 183) yv86 ws angular183) 41 1 = true := by decide +kernel
theorem yc183_42 : block (columnOK true (flip 183) yv86 ws angular183) 42 1 = true := by decide +kernel
theorem yc183_43 : block (columnOK true (flip 183) yv86 ws angular183) 43 1 = true := by decide +kernel
theorem yc183_44 : block (columnOK true (flip 183) yv86 ws angular183) 44 1 = true := by decide +kernel
theorem yc183_45 : block (columnOK true (flip 183) yv86 ws angular183) 45 1 = true := by decide +kernel
theorem yc183_46 : block (columnOK true (flip 183) yv86 ws angular183) 46 1 = true := by decide +kernel
theorem yc183_47 : block (columnOK true (flip 183) yv86 ws angular183) 47 1 = true := by decide +kernel
theorem yc183_48 : block (columnOK true (flip 183) yv86 ws angular183) 48 1 = true := by decide +kernel
theorem yc183_49 : block (columnOK true (flip 183) yv86 ws angular183) 49 1 = true := by decide +kernel
theorem yc183_50 : block (columnOK true (flip 183) yv86 ws angular183) 50 1 = true := by decide +kernel
theorem yc183_51 : block (columnOK true (flip 183) yv86 ws angular183) 51 1 = true := by decide +kernel
theorem yc183_52 : block (columnOK true (flip 183) yv86 ws angular183) 52 1 = true := by decide +kernel
theorem yc183_53 : block (columnOK true (flip 183) yv86 ws angular183) 53 1 = true := by decide +kernel
theorem yc183_54 : block (columnOK true (flip 183) yv86 ws angular183) 54 1 = true := by decide +kernel
theorem yc183_55 : block (columnOK true (flip 183) yv86 ws angular183) 55 1 = true := by decide +kernel
theorem yc183_56 : block (columnOK true (flip 183) yv86 ws angular183) 56 1 = true := by decide +kernel
theorem yc183_57 : block (columnOK true (flip 183) yv86 ws angular183) 57 1 = true := by decide +kernel
theorem yc183_58 : block (columnOK true (flip 183) yv86 ws angular183) 58 1 = true := by decide +kernel
theorem yc183_59 : block (columnOK true (flip 183) yv86 ws angular183) 59 1 = true := by decide +kernel
theorem yc183_60 : block (columnOK true (flip 183) yv86 ws angular183) 60 1 = true := by decide +kernel
theorem yc183 : every (columnOK true (flip 183) yv86 ws angular183) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc183_0 yc183_1 rfl rfl) yc183_2 rfl rfl) yc183_3 rfl rfl) yc183_4 rfl rfl) yc183_5 rfl rfl) yc183_6 rfl rfl) yc183_7 rfl rfl) yc183_8 rfl rfl) yc183_9 rfl rfl) yc183_10 rfl rfl) yc183_11 rfl rfl) yc183_12 rfl rfl) yc183_13 rfl rfl) yc183_14 rfl rfl) yc183_15 rfl rfl) yc183_16 rfl rfl) yc183_17 rfl rfl) yc183_18 rfl rfl) yc183_19 rfl rfl) yc183_20 rfl rfl) yc183_21 rfl rfl) yc183_22 rfl rfl) yc183_23 rfl rfl) yc183_24 rfl rfl) yc183_25 rfl rfl) yc183_26 rfl rfl) yc183_27 rfl rfl) yc183_28 rfl rfl) yc183_29 rfl rfl) yc183_30 rfl rfl) yc183_31 rfl rfl) yc183_32 rfl rfl) yc183_33 rfl rfl) yc183_34 rfl rfl) yc183_35 rfl rfl) yc183_36 rfl rfl) yc183_37 rfl rfl) yc183_38 rfl rfl) yc183_39 rfl rfl) yc183_40 rfl rfl) yc183_41 rfl rfl) yc183_42 rfl rfl) yc183_43 rfl rfl) yc183_44 rfl rfl) yc183_45 rfl rfl) yc183_46 rfl rfl) yc183_47 rfl rfl) yc183_48 rfl rfl) yc183_49 rfl rfl) yc183_50 rfl rfl) yc183_51 rfl rfl) yc183_52 rfl rfl) yc183_53 rfl rfl) yc183_54 rfl rfl) yc183_55 rfl rfl) yc183_56 rfl rfl) yc183_57 rfl rfl) yc183_58 rfl rfl) yc183_59 rfl rfl) yc183_60 rfl rfl)
theorem yl183 : link 1026 true (flip 183) (read b86) yv86 ws angular183 = true :=
  linkFull yt86 yc183 (by decide +kernel)
theorem mid183 : intermediateOK angular183 = true := by decide +kernel
