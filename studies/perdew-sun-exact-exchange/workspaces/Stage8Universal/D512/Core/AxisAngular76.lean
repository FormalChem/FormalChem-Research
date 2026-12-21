import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a76 : Data := yReal 76
def b76 : Data := yImag 76
theorem yr76_0 : block (angChecks 76 a76 b76) 0 34 = true := angBlock_to_block 76 a76 b76 0 34 (by decide +kernel)
theorem yr76_1 : block (angChecks 76 a76 b76) 34 34 = true := angBlock_to_block 76 a76 b76 34 34 (by decide +kernel)
theorem yr76_2 : block (angChecks 76 a76 b76) 68 34 = true := angBlock_to_block 76 a76 b76 68 34 (by decide +kernel)
theorem yr76_3 : block (angChecks 76 a76 b76) 102 34 = true := angBlock_to_block 76 a76 b76 102 34 (by decide +kernel)
theorem yr76_4 : block (angChecks 76 a76 b76) 136 34 = true := angBlock_to_block 76 a76 b76 136 34 (by decide +kernel)
theorem yr76_5 : block (angChecks 76 a76 b76) 170 34 = true := angBlock_to_block 76 a76 b76 170 34 (by decide +kernel)
theorem yr76_6 : block (angChecks 76 a76 b76) 204 34 = true := angBlock_to_block 76 a76 b76 204 34 (by decide +kernel)
theorem yr76_7 : block (angChecks 76 a76 b76) 238 34 = true := angBlock_to_block 76 a76 b76 238 34 (by decide +kernel)
theorem yr76_8 : block (angChecks 76 a76 b76) 272 34 = true := angBlock_to_block 76 a76 b76 272 34 (by decide +kernel)
theorem yr76_9 : block (angChecks 76 a76 b76) 306 34 = true := angBlock_to_block 76 a76 b76 306 34 (by decide +kernel)
theorem yr76_10 : block (angChecks 76 a76 b76) 340 34 = true := angBlock_to_block 76 a76 b76 340 34 (by decide +kernel)
theorem yr76_11 : block (angChecks 76 a76 b76) 374 34 = true := angBlock_to_block 76 a76 b76 374 34 (by decide +kernel)
theorem yr76_12 : block (angChecks 76 a76 b76) 408 34 = true := angBlock_to_block 76 a76 b76 408 34 (by decide +kernel)
theorem yr76_13 : block (angChecks 76 a76 b76) 442 34 = true := angBlock_to_block 76 a76 b76 442 34 (by decide +kernel)
theorem yr76_14 : block (angChecks 76 a76 b76) 476 34 = true := angBlock_to_block 76 a76 b76 476 34 (by decide +kernel)
theorem yr76_15 : block (angChecks 76 a76 b76) 510 34 = true := angBlock_to_block 76 a76 b76 510 34 (by decide +kernel)
theorem yr76_16 : block (angChecks 76 a76 b76) 544 34 = true := angBlock_to_block 76 a76 b76 544 34 (by decide +kernel)
theorem yr76_17 : block (angChecks 76 a76 b76) 578 34 = true := angBlock_to_block 76 a76 b76 578 34 (by decide +kernel)
theorem yr76_18 : block (angChecks 76 a76 b76) 612 34 = true := angBlock_to_block 76 a76 b76 612 34 (by decide +kernel)
theorem yr76_19 : block (angChecks 76 a76 b76) 646 34 = true := angBlock_to_block 76 a76 b76 646 34 (by decide +kernel)
theorem yr76_20 : block (angChecks 76 a76 b76) 680 34 = true := angBlock_to_block 76 a76 b76 680 34 (by decide +kernel)
theorem yr76_21 : block (angChecks 76 a76 b76) 714 34 = true := angBlock_to_block 76 a76 b76 714 34 (by decide +kernel)
theorem yr76_22 : block (angChecks 76 a76 b76) 748 34 = true := angBlock_to_block 76 a76 b76 748 34 (by decide +kernel)
theorem yr76_23 : block (angChecks 76 a76 b76) 782 34 = true := angBlock_to_block 76 a76 b76 782 34 (by decide +kernel)
theorem yr76_24 : block (angChecks 76 a76 b76) 816 34 = true := angBlock_to_block 76 a76 b76 816 34 (by decide +kernel)
theorem yr76_25 : block (angChecks 76 a76 b76) 850 34 = true := angBlock_to_block 76 a76 b76 850 34 (by decide +kernel)
theorem yr76_26 : block (angChecks 76 a76 b76) 884 34 = true := angBlock_to_block 76 a76 b76 884 34 (by decide +kernel)
theorem yr76_27 : block (angChecks 76 a76 b76) 918 34 = true := angBlock_to_block 76 a76 b76 918 34 (by decide +kernel)
theorem yr76_28 : block (angChecks 76 a76 b76) 952 34 = true := angBlock_to_block 76 a76 b76 952 34 (by decide +kernel)
theorem yr76_29 : block (angChecks 76 a76 b76) 986 34 = true := angBlock_to_block 76 a76 b76 986 34 (by decide +kernel)
theorem yr76_30 : block (angChecks 76 a76 b76) 1020 6 = true := angBlock_to_block 76 a76 b76 1020 6 (by decide +kernel)
theorem yr76 : angularOK (ycell 76) (read a76) (read b76) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr76_0 yr76_1 rfl rfl) yr76_2 rfl rfl) yr76_3 rfl rfl) yr76_4 rfl rfl) yr76_5 rfl rfl) yr76_6 rfl rfl) yr76_7 rfl rfl) yr76_8 rfl rfl) yr76_9 rfl rfl) yr76_10 rfl rfl) yr76_11 rfl rfl) yr76_12 rfl rfl) yr76_13 rfl rfl) yr76_14 rfl rfl) yr76_15 rfl rfl) yr76_16 rfl rfl) yr76_17 rfl rfl) yr76_18 rfl rfl) yr76_19 rfl rfl) yr76_20 rfl rfl) yr76_21 rfl rfl) yr76_22 rfl rfl) yr76_23 rfl rfl) yr76_24 rfl rfl) yr76_25 rfl rfl) yr76_26 rfl rfl) yr76_27 rfl rfl) yr76_28 rfl rfl) yr76_29 rfl rfl) yr76_30 rfl rfl) (by decide +kernel)

def yv76 : PackedRows := yPacked 76
theorem yt76_0 : block (taylorOK (read b76) yv76) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 0 65 (by decide +kernel)
theorem yt76_1 : block (taylorOK (read b76) yv76) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 65 65 (by decide +kernel)
theorem yt76_2 : block (taylorOK (read b76) yv76) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 130 65 (by decide +kernel)
theorem yt76_3 : block (taylorOK (read b76) yv76) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 195 65 (by decide +kernel)
theorem yt76_4 : block (taylorOK (read b76) yv76) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 260 65 (by decide +kernel)
theorem yt76_5 : block (taylorOK (read b76) yv76) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 325 65 (by decide +kernel)
theorem yt76_6 : block (taylorOK (read b76) yv76) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 390 65 (by decide +kernel)
theorem yt76_7 : block (taylorOK (read b76) yv76) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 455 65 (by decide +kernel)
theorem yt76_8 : block (taylorOK (read b76) yv76) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 520 65 (by decide +kernel)
theorem yt76_9 : block (taylorOK (read b76) yv76) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 585 65 (by decide +kernel)
theorem yt76_10 : block (taylorOK (read b76) yv76) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 650 65 (by decide +kernel)
theorem yt76_11 : block (taylorOK (read b76) yv76) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 715 65 (by decide +kernel)
theorem yt76_12 : block (taylorOK (read b76) yv76) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 780 65 (by decide +kernel)
theorem yt76_13 : block (taylorOK (read b76) yv76) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 845 65 (by decide +kernel)
theorem yt76_14 : block (taylorOK (read b76) yv76) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 910 65 (by decide +kernel)
theorem yt76_15 : block (taylorOK (read b76) yv76) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b76 yv76 975 51 (by decide +kernel)
theorem yt76 : every (taylorOK (read b76) yv76) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt76_0 yt76_1 rfl rfl) yt76_2 rfl rfl) yt76_3 rfl rfl) yt76_4 rfl rfl) yt76_5 rfl rfl) yt76_6 rfl rfl) yt76_7 rfl rfl) yt76_8 rfl rfl) yt76_9 rfl rfl) yt76_10 rfl rfl) yt76_11 rfl rfl) yt76_12 rfl rfl) yt76_13 rfl rfl) yt76_14 rfl rfl) yt76_15 rfl rfl)
theorem yc76_0 : block (columnOK true (flip 76) yv76 ws angular76) 0 1 = true := by decide +kernel
theorem yc76_1 : block (columnOK true (flip 76) yv76 ws angular76) 1 1 = true := by decide +kernel
theorem yc76_2 : block (columnOK true (flip 76) yv76 ws angular76) 2 1 = true := by decide +kernel
theorem yc76_3 : block (columnOK true (flip 76) yv76 ws angular76) 3 1 = true := by decide +kernel
theorem yc76_4 : block (columnOK true (flip 76) yv76 ws angular76) 4 1 = true := by decide +kernel
theorem yc76_5 : block (columnOK true (flip 76) yv76 ws angular76) 5 1 = true := by decide +kernel
theorem yc76_6 : block (columnOK true (flip 76) yv76 ws angular76) 6 1 = true := by decide +kernel
theorem yc76_7 : block (columnOK true (flip 76) yv76 ws angular76) 7 1 = true := by decide +kernel
theorem yc76_8 : block (columnOK true (flip 76) yv76 ws angular76) 8 1 = true := by decide +kernel
theorem yc76_9 : block (columnOK true (flip 76) yv76 ws angular76) 9 1 = true := by decide +kernel
theorem yc76_10 : block (columnOK true (flip 76) yv76 ws angular76) 10 1 = true := by decide +kernel
theorem yc76_11 : block (columnOK true (flip 76) yv76 ws angular76) 11 1 = true := by decide +kernel
theorem yc76_12 : block (columnOK true (flip 76) yv76 ws angular76) 12 1 = true := by decide +kernel
theorem yc76_13 : block (columnOK true (flip 76) yv76 ws angular76) 13 1 = true := by decide +kernel
theorem yc76_14 : block (columnOK true (flip 76) yv76 ws angular76) 14 1 = true := by decide +kernel
theorem yc76_15 : block (columnOK true (flip 76) yv76 ws angular76) 15 1 = true := by decide +kernel
theorem yc76_16 : block (columnOK true (flip 76) yv76 ws angular76) 16 1 = true := by decide +kernel
theorem yc76_17 : block (columnOK true (flip 76) yv76 ws angular76) 17 1 = true := by decide +kernel
theorem yc76_18 : block (columnOK true (flip 76) yv76 ws angular76) 18 1 = true := by decide +kernel
theorem yc76_19 : block (columnOK true (flip 76) yv76 ws angular76) 19 1 = true := by decide +kernel
theorem yc76_20 : block (columnOK true (flip 76) yv76 ws angular76) 20 1 = true := by decide +kernel
theorem yc76_21 : block (columnOK true (flip 76) yv76 ws angular76) 21 1 = true := by decide +kernel
theorem yc76_22 : block (columnOK true (flip 76) yv76 ws angular76) 22 1 = true := by decide +kernel
theorem yc76_23 : block (columnOK true (flip 76) yv76 ws angular76) 23 1 = true := by decide +kernel
theorem yc76_24 : block (columnOK true (flip 76) yv76 ws angular76) 24 1 = true := by decide +kernel
theorem yc76_25 : block (columnOK true (flip 76) yv76 ws angular76) 25 1 = true := by decide +kernel
theorem yc76_26 : block (columnOK true (flip 76) yv76 ws angular76) 26 1 = true := by decide +kernel
theorem yc76_27 : block (columnOK true (flip 76) yv76 ws angular76) 27 1 = true := by decide +kernel
theorem yc76_28 : block (columnOK true (flip 76) yv76 ws angular76) 28 1 = true := by decide +kernel
theorem yc76_29 : block (columnOK true (flip 76) yv76 ws angular76) 29 1 = true := by decide +kernel
theorem yc76_30 : block (columnOK true (flip 76) yv76 ws angular76) 30 1 = true := by decide +kernel
theorem yc76_31 : block (columnOK true (flip 76) yv76 ws angular76) 31 1 = true := by decide +kernel
theorem yc76_32 : block (columnOK true (flip 76) yv76 ws angular76) 32 1 = true := by decide +kernel
theorem yc76_33 : block (columnOK true (flip 76) yv76 ws angular76) 33 1 = true := by decide +kernel
theorem yc76_34 : block (columnOK true (flip 76) yv76 ws angular76) 34 1 = true := by decide +kernel
theorem yc76_35 : block (columnOK true (flip 76) yv76 ws angular76) 35 1 = true := by decide +kernel
theorem yc76_36 : block (columnOK true (flip 76) yv76 ws angular76) 36 1 = true := by decide +kernel
theorem yc76_37 : block (columnOK true (flip 76) yv76 ws angular76) 37 1 = true := by decide +kernel
theorem yc76_38 : block (columnOK true (flip 76) yv76 ws angular76) 38 1 = true := by decide +kernel
theorem yc76_39 : block (columnOK true (flip 76) yv76 ws angular76) 39 1 = true := by decide +kernel
theorem yc76_40 : block (columnOK true (flip 76) yv76 ws angular76) 40 1 = true := by decide +kernel
theorem yc76_41 : block (columnOK true (flip 76) yv76 ws angular76) 41 1 = true := by decide +kernel
theorem yc76_42 : block (columnOK true (flip 76) yv76 ws angular76) 42 1 = true := by decide +kernel
theorem yc76_43 : block (columnOK true (flip 76) yv76 ws angular76) 43 1 = true := by decide +kernel
theorem yc76_44 : block (columnOK true (flip 76) yv76 ws angular76) 44 1 = true := by decide +kernel
theorem yc76_45 : block (columnOK true (flip 76) yv76 ws angular76) 45 1 = true := by decide +kernel
theorem yc76_46 : block (columnOK true (flip 76) yv76 ws angular76) 46 1 = true := by decide +kernel
theorem yc76_47 : block (columnOK true (flip 76) yv76 ws angular76) 47 1 = true := by decide +kernel
theorem yc76_48 : block (columnOK true (flip 76) yv76 ws angular76) 48 1 = true := by decide +kernel
theorem yc76_49 : block (columnOK true (flip 76) yv76 ws angular76) 49 1 = true := by decide +kernel
theorem yc76_50 : block (columnOK true (flip 76) yv76 ws angular76) 50 1 = true := by decide +kernel
theorem yc76_51 : block (columnOK true (flip 76) yv76 ws angular76) 51 1 = true := by decide +kernel
theorem yc76_52 : block (columnOK true (flip 76) yv76 ws angular76) 52 1 = true := by decide +kernel
theorem yc76_53 : block (columnOK true (flip 76) yv76 ws angular76) 53 1 = true := by decide +kernel
theorem yc76_54 : block (columnOK true (flip 76) yv76 ws angular76) 54 1 = true := by decide +kernel
theorem yc76_55 : block (columnOK true (flip 76) yv76 ws angular76) 55 1 = true := by decide +kernel
theorem yc76_56 : block (columnOK true (flip 76) yv76 ws angular76) 56 1 = true := by decide +kernel
theorem yc76_57 : block (columnOK true (flip 76) yv76 ws angular76) 57 1 = true := by decide +kernel
theorem yc76_58 : block (columnOK true (flip 76) yv76 ws angular76) 58 1 = true := by decide +kernel
theorem yc76_59 : block (columnOK true (flip 76) yv76 ws angular76) 59 1 = true := by decide +kernel
theorem yc76_60 : block (columnOK true (flip 76) yv76 ws angular76) 60 1 = true := by decide +kernel
theorem yc76 : every (columnOK true (flip 76) yv76 ws angular76) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc76_0 yc76_1 rfl rfl) yc76_2 rfl rfl) yc76_3 rfl rfl) yc76_4 rfl rfl) yc76_5 rfl rfl) yc76_6 rfl rfl) yc76_7 rfl rfl) yc76_8 rfl rfl) yc76_9 rfl rfl) yc76_10 rfl rfl) yc76_11 rfl rfl) yc76_12 rfl rfl) yc76_13 rfl rfl) yc76_14 rfl rfl) yc76_15 rfl rfl) yc76_16 rfl rfl) yc76_17 rfl rfl) yc76_18 rfl rfl) yc76_19 rfl rfl) yc76_20 rfl rfl) yc76_21 rfl rfl) yc76_22 rfl rfl) yc76_23 rfl rfl) yc76_24 rfl rfl) yc76_25 rfl rfl) yc76_26 rfl rfl) yc76_27 rfl rfl) yc76_28 rfl rfl) yc76_29 rfl rfl) yc76_30 rfl rfl) yc76_31 rfl rfl) yc76_32 rfl rfl) yc76_33 rfl rfl) yc76_34 rfl rfl) yc76_35 rfl rfl) yc76_36 rfl rfl) yc76_37 rfl rfl) yc76_38 rfl rfl) yc76_39 rfl rfl) yc76_40 rfl rfl) yc76_41 rfl rfl) yc76_42 rfl rfl) yc76_43 rfl rfl) yc76_44 rfl rfl) yc76_45 rfl rfl) yc76_46 rfl rfl) yc76_47 rfl rfl) yc76_48 rfl rfl) yc76_49 rfl rfl) yc76_50 rfl rfl) yc76_51 rfl rfl) yc76_52 rfl rfl) yc76_53 rfl rfl) yc76_54 rfl rfl) yc76_55 rfl rfl) yc76_56 rfl rfl) yc76_57 rfl rfl) yc76_58 rfl rfl) yc76_59 rfl rfl) yc76_60 rfl rfl)
theorem yl76 : link 1026 true (flip 76) (read b76) yv76 ws angular76 = true :=
  linkFull yt76 yc76 (by decide +kernel)
theorem mid76 : intermediateOK angular76 = true := by decide +kernel
theorem yc173_0 : block (columnOK true (flip 173) yv76 ws angular173) 0 1 = true := by decide +kernel
theorem yc173_1 : block (columnOK true (flip 173) yv76 ws angular173) 1 1 = true := by decide +kernel
theorem yc173_2 : block (columnOK true (flip 173) yv76 ws angular173) 2 1 = true := by decide +kernel
theorem yc173_3 : block (columnOK true (flip 173) yv76 ws angular173) 3 1 = true := by decide +kernel
theorem yc173_4 : block (columnOK true (flip 173) yv76 ws angular173) 4 1 = true := by decide +kernel
theorem yc173_5 : block (columnOK true (flip 173) yv76 ws angular173) 5 1 = true := by decide +kernel
theorem yc173_6 : block (columnOK true (flip 173) yv76 ws angular173) 6 1 = true := by decide +kernel
theorem yc173_7 : block (columnOK true (flip 173) yv76 ws angular173) 7 1 = true := by decide +kernel
theorem yc173_8 : block (columnOK true (flip 173) yv76 ws angular173) 8 1 = true := by decide +kernel
theorem yc173_9 : block (columnOK true (flip 173) yv76 ws angular173) 9 1 = true := by decide +kernel
theorem yc173_10 : block (columnOK true (flip 173) yv76 ws angular173) 10 1 = true := by decide +kernel
theorem yc173_11 : block (columnOK true (flip 173) yv76 ws angular173) 11 1 = true := by decide +kernel
theorem yc173_12 : block (columnOK true (flip 173) yv76 ws angular173) 12 1 = true := by decide +kernel
theorem yc173_13 : block (columnOK true (flip 173) yv76 ws angular173) 13 1 = true := by decide +kernel
theorem yc173_14 : block (columnOK true (flip 173) yv76 ws angular173) 14 1 = true := by decide +kernel
theorem yc173_15 : block (columnOK true (flip 173) yv76 ws angular173) 15 1 = true := by decide +kernel
theorem yc173_16 : block (columnOK true (flip 173) yv76 ws angular173) 16 1 = true := by decide +kernel
theorem yc173_17 : block (columnOK true (flip 173) yv76 ws angular173) 17 1 = true := by decide +kernel
theorem yc173_18 : block (columnOK true (flip 173) yv76 ws angular173) 18 1 = true := by decide +kernel
theorem yc173_19 : block (columnOK true (flip 173) yv76 ws angular173) 19 1 = true := by decide +kernel
theorem yc173_20 : block (columnOK true (flip 173) yv76 ws angular173) 20 1 = true := by decide +kernel
theorem yc173_21 : block (columnOK true (flip 173) yv76 ws angular173) 21 1 = true := by decide +kernel
theorem yc173_22 : block (columnOK true (flip 173) yv76 ws angular173) 22 1 = true := by decide +kernel
theorem yc173_23 : block (columnOK true (flip 173) yv76 ws angular173) 23 1 = true := by decide +kernel
theorem yc173_24 : block (columnOK true (flip 173) yv76 ws angular173) 24 1 = true := by decide +kernel
theorem yc173_25 : block (columnOK true (flip 173) yv76 ws angular173) 25 1 = true := by decide +kernel
theorem yc173_26 : block (columnOK true (flip 173) yv76 ws angular173) 26 1 = true := by decide +kernel
theorem yc173_27 : block (columnOK true (flip 173) yv76 ws angular173) 27 1 = true := by decide +kernel
theorem yc173_28 : block (columnOK true (flip 173) yv76 ws angular173) 28 1 = true := by decide +kernel
theorem yc173_29 : block (columnOK true (flip 173) yv76 ws angular173) 29 1 = true := by decide +kernel
theorem yc173_30 : block (columnOK true (flip 173) yv76 ws angular173) 30 1 = true := by decide +kernel
theorem yc173_31 : block (columnOK true (flip 173) yv76 ws angular173) 31 1 = true := by decide +kernel
theorem yc173_32 : block (columnOK true (flip 173) yv76 ws angular173) 32 1 = true := by decide +kernel
theorem yc173_33 : block (columnOK true (flip 173) yv76 ws angular173) 33 1 = true := by decide +kernel
theorem yc173_34 : block (columnOK true (flip 173) yv76 ws angular173) 34 1 = true := by decide +kernel
theorem yc173_35 : block (columnOK true (flip 173) yv76 ws angular173) 35 1 = true := by decide +kernel
theorem yc173_36 : block (columnOK true (flip 173) yv76 ws angular173) 36 1 = true := by decide +kernel
theorem yc173_37 : block (columnOK true (flip 173) yv76 ws angular173) 37 1 = true := by decide +kernel
theorem yc173_38 : block (columnOK true (flip 173) yv76 ws angular173) 38 1 = true := by decide +kernel
theorem yc173_39 : block (columnOK true (flip 173) yv76 ws angular173) 39 1 = true := by decide +kernel
theorem yc173_40 : block (columnOK true (flip 173) yv76 ws angular173) 40 1 = true := by decide +kernel
theorem yc173_41 : block (columnOK true (flip 173) yv76 ws angular173) 41 1 = true := by decide +kernel
theorem yc173_42 : block (columnOK true (flip 173) yv76 ws angular173) 42 1 = true := by decide +kernel
theorem yc173_43 : block (columnOK true (flip 173) yv76 ws angular173) 43 1 = true := by decide +kernel
theorem yc173_44 : block (columnOK true (flip 173) yv76 ws angular173) 44 1 = true := by decide +kernel
theorem yc173_45 : block (columnOK true (flip 173) yv76 ws angular173) 45 1 = true := by decide +kernel
theorem yc173_46 : block (columnOK true (flip 173) yv76 ws angular173) 46 1 = true := by decide +kernel
theorem yc173_47 : block (columnOK true (flip 173) yv76 ws angular173) 47 1 = true := by decide +kernel
theorem yc173_48 : block (columnOK true (flip 173) yv76 ws angular173) 48 1 = true := by decide +kernel
theorem yc173_49 : block (columnOK true (flip 173) yv76 ws angular173) 49 1 = true := by decide +kernel
theorem yc173_50 : block (columnOK true (flip 173) yv76 ws angular173) 50 1 = true := by decide +kernel
theorem yc173_51 : block (columnOK true (flip 173) yv76 ws angular173) 51 1 = true := by decide +kernel
theorem yc173_52 : block (columnOK true (flip 173) yv76 ws angular173) 52 1 = true := by decide +kernel
theorem yc173_53 : block (columnOK true (flip 173) yv76 ws angular173) 53 1 = true := by decide +kernel
theorem yc173_54 : block (columnOK true (flip 173) yv76 ws angular173) 54 1 = true := by decide +kernel
theorem yc173_55 : block (columnOK true (flip 173) yv76 ws angular173) 55 1 = true := by decide +kernel
theorem yc173_56 : block (columnOK true (flip 173) yv76 ws angular173) 56 1 = true := by decide +kernel
theorem yc173_57 : block (columnOK true (flip 173) yv76 ws angular173) 57 1 = true := by decide +kernel
theorem yc173_58 : block (columnOK true (flip 173) yv76 ws angular173) 58 1 = true := by decide +kernel
theorem yc173_59 : block (columnOK true (flip 173) yv76 ws angular173) 59 1 = true := by decide +kernel
theorem yc173_60 : block (columnOK true (flip 173) yv76 ws angular173) 60 1 = true := by decide +kernel
theorem yc173 : every (columnOK true (flip 173) yv76 ws angular173) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc173_0 yc173_1 rfl rfl) yc173_2 rfl rfl) yc173_3 rfl rfl) yc173_4 rfl rfl) yc173_5 rfl rfl) yc173_6 rfl rfl) yc173_7 rfl rfl) yc173_8 rfl rfl) yc173_9 rfl rfl) yc173_10 rfl rfl) yc173_11 rfl rfl) yc173_12 rfl rfl) yc173_13 rfl rfl) yc173_14 rfl rfl) yc173_15 rfl rfl) yc173_16 rfl rfl) yc173_17 rfl rfl) yc173_18 rfl rfl) yc173_19 rfl rfl) yc173_20 rfl rfl) yc173_21 rfl rfl) yc173_22 rfl rfl) yc173_23 rfl rfl) yc173_24 rfl rfl) yc173_25 rfl rfl) yc173_26 rfl rfl) yc173_27 rfl rfl) yc173_28 rfl rfl) yc173_29 rfl rfl) yc173_30 rfl rfl) yc173_31 rfl rfl) yc173_32 rfl rfl) yc173_33 rfl rfl) yc173_34 rfl rfl) yc173_35 rfl rfl) yc173_36 rfl rfl) yc173_37 rfl rfl) yc173_38 rfl rfl) yc173_39 rfl rfl) yc173_40 rfl rfl) yc173_41 rfl rfl) yc173_42 rfl rfl) yc173_43 rfl rfl) yc173_44 rfl rfl) yc173_45 rfl rfl) yc173_46 rfl rfl) yc173_47 rfl rfl) yc173_48 rfl rfl) yc173_49 rfl rfl) yc173_50 rfl rfl) yc173_51 rfl rfl) yc173_52 rfl rfl) yc173_53 rfl rfl) yc173_54 rfl rfl) yc173_55 rfl rfl) yc173_56 rfl rfl) yc173_57 rfl rfl) yc173_58 rfl rfl) yc173_59 rfl rfl) yc173_60 rfl rfl)
theorem yl173 : link 1026 true (flip 173) (read b76) yv76 ws angular173 = true :=
  linkFull yt76 yc173 (by decide +kernel)
theorem mid173 : intermediateOK angular173 = true := by decide +kernel
