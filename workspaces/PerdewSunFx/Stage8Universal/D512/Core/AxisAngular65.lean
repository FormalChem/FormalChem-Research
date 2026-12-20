import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a65 : Data := yReal 65
def b65 : Data := yImag 65
theorem yr65_0 : block (angChecks 65 a65 b65) 0 34 = true := angBlock_to_block 65 a65 b65 0 34 (by decide +kernel)
theorem yr65_1 : block (angChecks 65 a65 b65) 34 34 = true := angBlock_to_block 65 a65 b65 34 34 (by decide +kernel)
theorem yr65_2 : block (angChecks 65 a65 b65) 68 34 = true := angBlock_to_block 65 a65 b65 68 34 (by decide +kernel)
theorem yr65_3 : block (angChecks 65 a65 b65) 102 34 = true := angBlock_to_block 65 a65 b65 102 34 (by decide +kernel)
theorem yr65_4 : block (angChecks 65 a65 b65) 136 34 = true := angBlock_to_block 65 a65 b65 136 34 (by decide +kernel)
theorem yr65_5 : block (angChecks 65 a65 b65) 170 34 = true := angBlock_to_block 65 a65 b65 170 34 (by decide +kernel)
theorem yr65_6 : block (angChecks 65 a65 b65) 204 34 = true := angBlock_to_block 65 a65 b65 204 34 (by decide +kernel)
theorem yr65_7 : block (angChecks 65 a65 b65) 238 34 = true := angBlock_to_block 65 a65 b65 238 34 (by decide +kernel)
theorem yr65_8 : block (angChecks 65 a65 b65) 272 34 = true := angBlock_to_block 65 a65 b65 272 34 (by decide +kernel)
theorem yr65_9 : block (angChecks 65 a65 b65) 306 34 = true := angBlock_to_block 65 a65 b65 306 34 (by decide +kernel)
theorem yr65_10 : block (angChecks 65 a65 b65) 340 34 = true := angBlock_to_block 65 a65 b65 340 34 (by decide +kernel)
theorem yr65_11 : block (angChecks 65 a65 b65) 374 34 = true := angBlock_to_block 65 a65 b65 374 34 (by decide +kernel)
theorem yr65_12 : block (angChecks 65 a65 b65) 408 34 = true := angBlock_to_block 65 a65 b65 408 34 (by decide +kernel)
theorem yr65_13 : block (angChecks 65 a65 b65) 442 34 = true := angBlock_to_block 65 a65 b65 442 34 (by decide +kernel)
theorem yr65_14 : block (angChecks 65 a65 b65) 476 34 = true := angBlock_to_block 65 a65 b65 476 34 (by decide +kernel)
theorem yr65_15 : block (angChecks 65 a65 b65) 510 34 = true := angBlock_to_block 65 a65 b65 510 34 (by decide +kernel)
theorem yr65_16 : block (angChecks 65 a65 b65) 544 34 = true := angBlock_to_block 65 a65 b65 544 34 (by decide +kernel)
theorem yr65_17 : block (angChecks 65 a65 b65) 578 34 = true := angBlock_to_block 65 a65 b65 578 34 (by decide +kernel)
theorem yr65_18 : block (angChecks 65 a65 b65) 612 34 = true := angBlock_to_block 65 a65 b65 612 34 (by decide +kernel)
theorem yr65_19 : block (angChecks 65 a65 b65) 646 34 = true := angBlock_to_block 65 a65 b65 646 34 (by decide +kernel)
theorem yr65_20 : block (angChecks 65 a65 b65) 680 34 = true := angBlock_to_block 65 a65 b65 680 34 (by decide +kernel)
theorem yr65_21 : block (angChecks 65 a65 b65) 714 34 = true := angBlock_to_block 65 a65 b65 714 34 (by decide +kernel)
theorem yr65_22 : block (angChecks 65 a65 b65) 748 34 = true := angBlock_to_block 65 a65 b65 748 34 (by decide +kernel)
theorem yr65_23 : block (angChecks 65 a65 b65) 782 34 = true := angBlock_to_block 65 a65 b65 782 34 (by decide +kernel)
theorem yr65_24 : block (angChecks 65 a65 b65) 816 34 = true := angBlock_to_block 65 a65 b65 816 34 (by decide +kernel)
theorem yr65_25 : block (angChecks 65 a65 b65) 850 34 = true := angBlock_to_block 65 a65 b65 850 34 (by decide +kernel)
theorem yr65_26 : block (angChecks 65 a65 b65) 884 34 = true := angBlock_to_block 65 a65 b65 884 34 (by decide +kernel)
theorem yr65_27 : block (angChecks 65 a65 b65) 918 34 = true := angBlock_to_block 65 a65 b65 918 34 (by decide +kernel)
theorem yr65_28 : block (angChecks 65 a65 b65) 952 34 = true := angBlock_to_block 65 a65 b65 952 34 (by decide +kernel)
theorem yr65_29 : block (angChecks 65 a65 b65) 986 34 = true := angBlock_to_block 65 a65 b65 986 34 (by decide +kernel)
theorem yr65_30 : block (angChecks 65 a65 b65) 1020 6 = true := angBlock_to_block 65 a65 b65 1020 6 (by decide +kernel)
theorem yr65 : angularOK (ycell 65) (read a65) (read b65) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr65_0 yr65_1 rfl rfl) yr65_2 rfl rfl) yr65_3 rfl rfl) yr65_4 rfl rfl) yr65_5 rfl rfl) yr65_6 rfl rfl) yr65_7 rfl rfl) yr65_8 rfl rfl) yr65_9 rfl rfl) yr65_10 rfl rfl) yr65_11 rfl rfl) yr65_12 rfl rfl) yr65_13 rfl rfl) yr65_14 rfl rfl) yr65_15 rfl rfl) yr65_16 rfl rfl) yr65_17 rfl rfl) yr65_18 rfl rfl) yr65_19 rfl rfl) yr65_20 rfl rfl) yr65_21 rfl rfl) yr65_22 rfl rfl) yr65_23 rfl rfl) yr65_24 rfl rfl) yr65_25 rfl rfl) yr65_26 rfl rfl) yr65_27 rfl rfl) yr65_28 rfl rfl) yr65_29 rfl rfl) yr65_30 rfl rfl) (by decide +kernel)

def yv65 : PackedRows := yPacked 65
theorem yt65_0 : block (taylorOK (read b65) yv65) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 0 65 (by decide +kernel)
theorem yt65_1 : block (taylorOK (read b65) yv65) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 65 65 (by decide +kernel)
theorem yt65_2 : block (taylorOK (read b65) yv65) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 130 65 (by decide +kernel)
theorem yt65_3 : block (taylorOK (read b65) yv65) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 195 65 (by decide +kernel)
theorem yt65_4 : block (taylorOK (read b65) yv65) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 260 65 (by decide +kernel)
theorem yt65_5 : block (taylorOK (read b65) yv65) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 325 65 (by decide +kernel)
theorem yt65_6 : block (taylorOK (read b65) yv65) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 390 65 (by decide +kernel)
theorem yt65_7 : block (taylorOK (read b65) yv65) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 455 65 (by decide +kernel)
theorem yt65_8 : block (taylorOK (read b65) yv65) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 520 65 (by decide +kernel)
theorem yt65_9 : block (taylorOK (read b65) yv65) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 585 65 (by decide +kernel)
theorem yt65_10 : block (taylorOK (read b65) yv65) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 650 65 (by decide +kernel)
theorem yt65_11 : block (taylorOK (read b65) yv65) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 715 65 (by decide +kernel)
theorem yt65_12 : block (taylorOK (read b65) yv65) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 780 65 (by decide +kernel)
theorem yt65_13 : block (taylorOK (read b65) yv65) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 845 65 (by decide +kernel)
theorem yt65_14 : block (taylorOK (read b65) yv65) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 910 65 (by decide +kernel)
theorem yt65_15 : block (taylorOK (read b65) yv65) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b65 yv65 975 51 (by decide +kernel)
theorem yt65 : every (taylorOK (read b65) yv65) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt65_0 yt65_1 rfl rfl) yt65_2 rfl rfl) yt65_3 rfl rfl) yt65_4 rfl rfl) yt65_5 rfl rfl) yt65_6 rfl rfl) yt65_7 rfl rfl) yt65_8 rfl rfl) yt65_9 rfl rfl) yt65_10 rfl rfl) yt65_11 rfl rfl) yt65_12 rfl rfl) yt65_13 rfl rfl) yt65_14 rfl rfl) yt65_15 rfl rfl)
theorem yc65_0 : block (columnOK true (flip 65) yv65 ws angular65) 0 1 = true := by decide +kernel
theorem yc65_1 : block (columnOK true (flip 65) yv65 ws angular65) 1 1 = true := by decide +kernel
theorem yc65_2 : block (columnOK true (flip 65) yv65 ws angular65) 2 1 = true := by decide +kernel
theorem yc65_3 : block (columnOK true (flip 65) yv65 ws angular65) 3 1 = true := by decide +kernel
theorem yc65_4 : block (columnOK true (flip 65) yv65 ws angular65) 4 1 = true := by decide +kernel
theorem yc65_5 : block (columnOK true (flip 65) yv65 ws angular65) 5 1 = true := by decide +kernel
theorem yc65_6 : block (columnOK true (flip 65) yv65 ws angular65) 6 1 = true := by decide +kernel
theorem yc65_7 : block (columnOK true (flip 65) yv65 ws angular65) 7 1 = true := by decide +kernel
theorem yc65_8 : block (columnOK true (flip 65) yv65 ws angular65) 8 1 = true := by decide +kernel
theorem yc65_9 : block (columnOK true (flip 65) yv65 ws angular65) 9 1 = true := by decide +kernel
theorem yc65_10 : block (columnOK true (flip 65) yv65 ws angular65) 10 1 = true := by decide +kernel
theorem yc65_11 : block (columnOK true (flip 65) yv65 ws angular65) 11 1 = true := by decide +kernel
theorem yc65_12 : block (columnOK true (flip 65) yv65 ws angular65) 12 1 = true := by decide +kernel
theorem yc65_13 : block (columnOK true (flip 65) yv65 ws angular65) 13 1 = true := by decide +kernel
theorem yc65_14 : block (columnOK true (flip 65) yv65 ws angular65) 14 1 = true := by decide +kernel
theorem yc65_15 : block (columnOK true (flip 65) yv65 ws angular65) 15 1 = true := by decide +kernel
theorem yc65_16 : block (columnOK true (flip 65) yv65 ws angular65) 16 1 = true := by decide +kernel
theorem yc65_17 : block (columnOK true (flip 65) yv65 ws angular65) 17 1 = true := by decide +kernel
theorem yc65_18 : block (columnOK true (flip 65) yv65 ws angular65) 18 1 = true := by decide +kernel
theorem yc65_19 : block (columnOK true (flip 65) yv65 ws angular65) 19 1 = true := by decide +kernel
theorem yc65_20 : block (columnOK true (flip 65) yv65 ws angular65) 20 1 = true := by decide +kernel
theorem yc65_21 : block (columnOK true (flip 65) yv65 ws angular65) 21 1 = true := by decide +kernel
theorem yc65_22 : block (columnOK true (flip 65) yv65 ws angular65) 22 1 = true := by decide +kernel
theorem yc65_23 : block (columnOK true (flip 65) yv65 ws angular65) 23 1 = true := by decide +kernel
theorem yc65_24 : block (columnOK true (flip 65) yv65 ws angular65) 24 1 = true := by decide +kernel
theorem yc65_25 : block (columnOK true (flip 65) yv65 ws angular65) 25 1 = true := by decide +kernel
theorem yc65_26 : block (columnOK true (flip 65) yv65 ws angular65) 26 1 = true := by decide +kernel
theorem yc65_27 : block (columnOK true (flip 65) yv65 ws angular65) 27 1 = true := by decide +kernel
theorem yc65_28 : block (columnOK true (flip 65) yv65 ws angular65) 28 1 = true := by decide +kernel
theorem yc65_29 : block (columnOK true (flip 65) yv65 ws angular65) 29 1 = true := by decide +kernel
theorem yc65_30 : block (columnOK true (flip 65) yv65 ws angular65) 30 1 = true := by decide +kernel
theorem yc65_31 : block (columnOK true (flip 65) yv65 ws angular65) 31 1 = true := by decide +kernel
theorem yc65_32 : block (columnOK true (flip 65) yv65 ws angular65) 32 1 = true := by decide +kernel
theorem yc65_33 : block (columnOK true (flip 65) yv65 ws angular65) 33 1 = true := by decide +kernel
theorem yc65_34 : block (columnOK true (flip 65) yv65 ws angular65) 34 1 = true := by decide +kernel
theorem yc65_35 : block (columnOK true (flip 65) yv65 ws angular65) 35 1 = true := by decide +kernel
theorem yc65_36 : block (columnOK true (flip 65) yv65 ws angular65) 36 1 = true := by decide +kernel
theorem yc65_37 : block (columnOK true (flip 65) yv65 ws angular65) 37 1 = true := by decide +kernel
theorem yc65_38 : block (columnOK true (flip 65) yv65 ws angular65) 38 1 = true := by decide +kernel
theorem yc65_39 : block (columnOK true (flip 65) yv65 ws angular65) 39 1 = true := by decide +kernel
theorem yc65_40 : block (columnOK true (flip 65) yv65 ws angular65) 40 1 = true := by decide +kernel
theorem yc65_41 : block (columnOK true (flip 65) yv65 ws angular65) 41 1 = true := by decide +kernel
theorem yc65_42 : block (columnOK true (flip 65) yv65 ws angular65) 42 1 = true := by decide +kernel
theorem yc65_43 : block (columnOK true (flip 65) yv65 ws angular65) 43 1 = true := by decide +kernel
theorem yc65_44 : block (columnOK true (flip 65) yv65 ws angular65) 44 1 = true := by decide +kernel
theorem yc65_45 : block (columnOK true (flip 65) yv65 ws angular65) 45 1 = true := by decide +kernel
theorem yc65_46 : block (columnOK true (flip 65) yv65 ws angular65) 46 1 = true := by decide +kernel
theorem yc65_47 : block (columnOK true (flip 65) yv65 ws angular65) 47 1 = true := by decide +kernel
theorem yc65_48 : block (columnOK true (flip 65) yv65 ws angular65) 48 1 = true := by decide +kernel
theorem yc65_49 : block (columnOK true (flip 65) yv65 ws angular65) 49 1 = true := by decide +kernel
theorem yc65_50 : block (columnOK true (flip 65) yv65 ws angular65) 50 1 = true := by decide +kernel
theorem yc65_51 : block (columnOK true (flip 65) yv65 ws angular65) 51 1 = true := by decide +kernel
theorem yc65_52 : block (columnOK true (flip 65) yv65 ws angular65) 52 1 = true := by decide +kernel
theorem yc65_53 : block (columnOK true (flip 65) yv65 ws angular65) 53 1 = true := by decide +kernel
theorem yc65_54 : block (columnOK true (flip 65) yv65 ws angular65) 54 1 = true := by decide +kernel
theorem yc65_55 : block (columnOK true (flip 65) yv65 ws angular65) 55 1 = true := by decide +kernel
theorem yc65_56 : block (columnOK true (flip 65) yv65 ws angular65) 56 1 = true := by decide +kernel
theorem yc65_57 : block (columnOK true (flip 65) yv65 ws angular65) 57 1 = true := by decide +kernel
theorem yc65_58 : block (columnOK true (flip 65) yv65 ws angular65) 58 1 = true := by decide +kernel
theorem yc65_59 : block (columnOK true (flip 65) yv65 ws angular65) 59 1 = true := by decide +kernel
theorem yc65_60 : block (columnOK true (flip 65) yv65 ws angular65) 60 1 = true := by decide +kernel
theorem yc65 : every (columnOK true (flip 65) yv65 ws angular65) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc65_0 yc65_1 rfl rfl) yc65_2 rfl rfl) yc65_3 rfl rfl) yc65_4 rfl rfl) yc65_5 rfl rfl) yc65_6 rfl rfl) yc65_7 rfl rfl) yc65_8 rfl rfl) yc65_9 rfl rfl) yc65_10 rfl rfl) yc65_11 rfl rfl) yc65_12 rfl rfl) yc65_13 rfl rfl) yc65_14 rfl rfl) yc65_15 rfl rfl) yc65_16 rfl rfl) yc65_17 rfl rfl) yc65_18 rfl rfl) yc65_19 rfl rfl) yc65_20 rfl rfl) yc65_21 rfl rfl) yc65_22 rfl rfl) yc65_23 rfl rfl) yc65_24 rfl rfl) yc65_25 rfl rfl) yc65_26 rfl rfl) yc65_27 rfl rfl) yc65_28 rfl rfl) yc65_29 rfl rfl) yc65_30 rfl rfl) yc65_31 rfl rfl) yc65_32 rfl rfl) yc65_33 rfl rfl) yc65_34 rfl rfl) yc65_35 rfl rfl) yc65_36 rfl rfl) yc65_37 rfl rfl) yc65_38 rfl rfl) yc65_39 rfl rfl) yc65_40 rfl rfl) yc65_41 rfl rfl) yc65_42 rfl rfl) yc65_43 rfl rfl) yc65_44 rfl rfl) yc65_45 rfl rfl) yc65_46 rfl rfl) yc65_47 rfl rfl) yc65_48 rfl rfl) yc65_49 rfl rfl) yc65_50 rfl rfl) yc65_51 rfl rfl) yc65_52 rfl rfl) yc65_53 rfl rfl) yc65_54 rfl rfl) yc65_55 rfl rfl) yc65_56 rfl rfl) yc65_57 rfl rfl) yc65_58 rfl rfl) yc65_59 rfl rfl) yc65_60 rfl rfl)
theorem yl65 : link 1026 true (flip 65) (read b65) yv65 ws angular65 = true :=
  linkFull yt65 yc65 (by decide +kernel)
theorem mid65 : intermediateOK angular65 = true := by decide +kernel
theorem yc162_0 : block (columnOK true (flip 162) yv65 ws angular162) 0 1 = true := by decide +kernel
theorem yc162_1 : block (columnOK true (flip 162) yv65 ws angular162) 1 1 = true := by decide +kernel
theorem yc162_2 : block (columnOK true (flip 162) yv65 ws angular162) 2 1 = true := by decide +kernel
theorem yc162_3 : block (columnOK true (flip 162) yv65 ws angular162) 3 1 = true := by decide +kernel
theorem yc162_4 : block (columnOK true (flip 162) yv65 ws angular162) 4 1 = true := by decide +kernel
theorem yc162_5 : block (columnOK true (flip 162) yv65 ws angular162) 5 1 = true := by decide +kernel
theorem yc162_6 : block (columnOK true (flip 162) yv65 ws angular162) 6 1 = true := by decide +kernel
theorem yc162_7 : block (columnOK true (flip 162) yv65 ws angular162) 7 1 = true := by decide +kernel
theorem yc162_8 : block (columnOK true (flip 162) yv65 ws angular162) 8 1 = true := by decide +kernel
theorem yc162_9 : block (columnOK true (flip 162) yv65 ws angular162) 9 1 = true := by decide +kernel
theorem yc162_10 : block (columnOK true (flip 162) yv65 ws angular162) 10 1 = true := by decide +kernel
theorem yc162_11 : block (columnOK true (flip 162) yv65 ws angular162) 11 1 = true := by decide +kernel
theorem yc162_12 : block (columnOK true (flip 162) yv65 ws angular162) 12 1 = true := by decide +kernel
theorem yc162_13 : block (columnOK true (flip 162) yv65 ws angular162) 13 1 = true := by decide +kernel
theorem yc162_14 : block (columnOK true (flip 162) yv65 ws angular162) 14 1 = true := by decide +kernel
theorem yc162_15 : block (columnOK true (flip 162) yv65 ws angular162) 15 1 = true := by decide +kernel
theorem yc162_16 : block (columnOK true (flip 162) yv65 ws angular162) 16 1 = true := by decide +kernel
theorem yc162_17 : block (columnOK true (flip 162) yv65 ws angular162) 17 1 = true := by decide +kernel
theorem yc162_18 : block (columnOK true (flip 162) yv65 ws angular162) 18 1 = true := by decide +kernel
theorem yc162_19 : block (columnOK true (flip 162) yv65 ws angular162) 19 1 = true := by decide +kernel
theorem yc162_20 : block (columnOK true (flip 162) yv65 ws angular162) 20 1 = true := by decide +kernel
theorem yc162_21 : block (columnOK true (flip 162) yv65 ws angular162) 21 1 = true := by decide +kernel
theorem yc162_22 : block (columnOK true (flip 162) yv65 ws angular162) 22 1 = true := by decide +kernel
theorem yc162_23 : block (columnOK true (flip 162) yv65 ws angular162) 23 1 = true := by decide +kernel
theorem yc162_24 : block (columnOK true (flip 162) yv65 ws angular162) 24 1 = true := by decide +kernel
theorem yc162_25 : block (columnOK true (flip 162) yv65 ws angular162) 25 1 = true := by decide +kernel
theorem yc162_26 : block (columnOK true (flip 162) yv65 ws angular162) 26 1 = true := by decide +kernel
theorem yc162_27 : block (columnOK true (flip 162) yv65 ws angular162) 27 1 = true := by decide +kernel
theorem yc162_28 : block (columnOK true (flip 162) yv65 ws angular162) 28 1 = true := by decide +kernel
theorem yc162_29 : block (columnOK true (flip 162) yv65 ws angular162) 29 1 = true := by decide +kernel
theorem yc162_30 : block (columnOK true (flip 162) yv65 ws angular162) 30 1 = true := by decide +kernel
theorem yc162_31 : block (columnOK true (flip 162) yv65 ws angular162) 31 1 = true := by decide +kernel
theorem yc162_32 : block (columnOK true (flip 162) yv65 ws angular162) 32 1 = true := by decide +kernel
theorem yc162_33 : block (columnOK true (flip 162) yv65 ws angular162) 33 1 = true := by decide +kernel
theorem yc162_34 : block (columnOK true (flip 162) yv65 ws angular162) 34 1 = true := by decide +kernel
theorem yc162_35 : block (columnOK true (flip 162) yv65 ws angular162) 35 1 = true := by decide +kernel
theorem yc162_36 : block (columnOK true (flip 162) yv65 ws angular162) 36 1 = true := by decide +kernel
theorem yc162_37 : block (columnOK true (flip 162) yv65 ws angular162) 37 1 = true := by decide +kernel
theorem yc162_38 : block (columnOK true (flip 162) yv65 ws angular162) 38 1 = true := by decide +kernel
theorem yc162_39 : block (columnOK true (flip 162) yv65 ws angular162) 39 1 = true := by decide +kernel
theorem yc162_40 : block (columnOK true (flip 162) yv65 ws angular162) 40 1 = true := by decide +kernel
theorem yc162_41 : block (columnOK true (flip 162) yv65 ws angular162) 41 1 = true := by decide +kernel
theorem yc162_42 : block (columnOK true (flip 162) yv65 ws angular162) 42 1 = true := by decide +kernel
theorem yc162_43 : block (columnOK true (flip 162) yv65 ws angular162) 43 1 = true := by decide +kernel
theorem yc162_44 : block (columnOK true (flip 162) yv65 ws angular162) 44 1 = true := by decide +kernel
theorem yc162_45 : block (columnOK true (flip 162) yv65 ws angular162) 45 1 = true := by decide +kernel
theorem yc162_46 : block (columnOK true (flip 162) yv65 ws angular162) 46 1 = true := by decide +kernel
theorem yc162_47 : block (columnOK true (flip 162) yv65 ws angular162) 47 1 = true := by decide +kernel
theorem yc162_48 : block (columnOK true (flip 162) yv65 ws angular162) 48 1 = true := by decide +kernel
theorem yc162_49 : block (columnOK true (flip 162) yv65 ws angular162) 49 1 = true := by decide +kernel
theorem yc162_50 : block (columnOK true (flip 162) yv65 ws angular162) 50 1 = true := by decide +kernel
theorem yc162_51 : block (columnOK true (flip 162) yv65 ws angular162) 51 1 = true := by decide +kernel
theorem yc162_52 : block (columnOK true (flip 162) yv65 ws angular162) 52 1 = true := by decide +kernel
theorem yc162_53 : block (columnOK true (flip 162) yv65 ws angular162) 53 1 = true := by decide +kernel
theorem yc162_54 : block (columnOK true (flip 162) yv65 ws angular162) 54 1 = true := by decide +kernel
theorem yc162_55 : block (columnOK true (flip 162) yv65 ws angular162) 55 1 = true := by decide +kernel
theorem yc162_56 : block (columnOK true (flip 162) yv65 ws angular162) 56 1 = true := by decide +kernel
theorem yc162_57 : block (columnOK true (flip 162) yv65 ws angular162) 57 1 = true := by decide +kernel
theorem yc162_58 : block (columnOK true (flip 162) yv65 ws angular162) 58 1 = true := by decide +kernel
theorem yc162_59 : block (columnOK true (flip 162) yv65 ws angular162) 59 1 = true := by decide +kernel
theorem yc162_60 : block (columnOK true (flip 162) yv65 ws angular162) 60 1 = true := by decide +kernel
theorem yc162 : every (columnOK true (flip 162) yv65 ws angular162) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc162_0 yc162_1 rfl rfl) yc162_2 rfl rfl) yc162_3 rfl rfl) yc162_4 rfl rfl) yc162_5 rfl rfl) yc162_6 rfl rfl) yc162_7 rfl rfl) yc162_8 rfl rfl) yc162_9 rfl rfl) yc162_10 rfl rfl) yc162_11 rfl rfl) yc162_12 rfl rfl) yc162_13 rfl rfl) yc162_14 rfl rfl) yc162_15 rfl rfl) yc162_16 rfl rfl) yc162_17 rfl rfl) yc162_18 rfl rfl) yc162_19 rfl rfl) yc162_20 rfl rfl) yc162_21 rfl rfl) yc162_22 rfl rfl) yc162_23 rfl rfl) yc162_24 rfl rfl) yc162_25 rfl rfl) yc162_26 rfl rfl) yc162_27 rfl rfl) yc162_28 rfl rfl) yc162_29 rfl rfl) yc162_30 rfl rfl) yc162_31 rfl rfl) yc162_32 rfl rfl) yc162_33 rfl rfl) yc162_34 rfl rfl) yc162_35 rfl rfl) yc162_36 rfl rfl) yc162_37 rfl rfl) yc162_38 rfl rfl) yc162_39 rfl rfl) yc162_40 rfl rfl) yc162_41 rfl rfl) yc162_42 rfl rfl) yc162_43 rfl rfl) yc162_44 rfl rfl) yc162_45 rfl rfl) yc162_46 rfl rfl) yc162_47 rfl rfl) yc162_48 rfl rfl) yc162_49 rfl rfl) yc162_50 rfl rfl) yc162_51 rfl rfl) yc162_52 rfl rfl) yc162_53 rfl rfl) yc162_54 rfl rfl) yc162_55 rfl rfl) yc162_56 rfl rfl) yc162_57 rfl rfl) yc162_58 rfl rfl) yc162_59 rfl rfl) yc162_60 rfl rfl)
theorem yl162 : link 1026 true (flip 162) (read b65) yv65 ws angular162 = true :=
  linkFull yt65 yc162 (by decide +kernel)
theorem mid162 : intermediateOK angular162 = true := by decide +kernel
