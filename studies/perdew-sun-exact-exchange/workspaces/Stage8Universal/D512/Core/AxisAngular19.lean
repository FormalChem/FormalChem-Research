import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a19 : Data := yReal 19
def b19 : Data := yImag 19
theorem yr19_0 : block (angChecks 19 a19 b19) 0 34 = true := angBlock_to_block 19 a19 b19 0 34 (by decide +kernel)
theorem yr19_1 : block (angChecks 19 a19 b19) 34 34 = true := angBlock_to_block 19 a19 b19 34 34 (by decide +kernel)
theorem yr19_2 : block (angChecks 19 a19 b19) 68 34 = true := angBlock_to_block 19 a19 b19 68 34 (by decide +kernel)
theorem yr19_3 : block (angChecks 19 a19 b19) 102 34 = true := angBlock_to_block 19 a19 b19 102 34 (by decide +kernel)
theorem yr19_4 : block (angChecks 19 a19 b19) 136 34 = true := angBlock_to_block 19 a19 b19 136 34 (by decide +kernel)
theorem yr19_5 : block (angChecks 19 a19 b19) 170 34 = true := angBlock_to_block 19 a19 b19 170 34 (by decide +kernel)
theorem yr19_6 : block (angChecks 19 a19 b19) 204 34 = true := angBlock_to_block 19 a19 b19 204 34 (by decide +kernel)
theorem yr19_7 : block (angChecks 19 a19 b19) 238 34 = true := angBlock_to_block 19 a19 b19 238 34 (by decide +kernel)
theorem yr19_8 : block (angChecks 19 a19 b19) 272 34 = true := angBlock_to_block 19 a19 b19 272 34 (by decide +kernel)
theorem yr19_9 : block (angChecks 19 a19 b19) 306 34 = true := angBlock_to_block 19 a19 b19 306 34 (by decide +kernel)
theorem yr19_10 : block (angChecks 19 a19 b19) 340 34 = true := angBlock_to_block 19 a19 b19 340 34 (by decide +kernel)
theorem yr19_11 : block (angChecks 19 a19 b19) 374 34 = true := angBlock_to_block 19 a19 b19 374 34 (by decide +kernel)
theorem yr19_12 : block (angChecks 19 a19 b19) 408 34 = true := angBlock_to_block 19 a19 b19 408 34 (by decide +kernel)
theorem yr19_13 : block (angChecks 19 a19 b19) 442 34 = true := angBlock_to_block 19 a19 b19 442 34 (by decide +kernel)
theorem yr19_14 : block (angChecks 19 a19 b19) 476 34 = true := angBlock_to_block 19 a19 b19 476 34 (by decide +kernel)
theorem yr19_15 : block (angChecks 19 a19 b19) 510 34 = true := angBlock_to_block 19 a19 b19 510 34 (by decide +kernel)
theorem yr19_16 : block (angChecks 19 a19 b19) 544 34 = true := angBlock_to_block 19 a19 b19 544 34 (by decide +kernel)
theorem yr19_17 : block (angChecks 19 a19 b19) 578 34 = true := angBlock_to_block 19 a19 b19 578 34 (by decide +kernel)
theorem yr19_18 : block (angChecks 19 a19 b19) 612 34 = true := angBlock_to_block 19 a19 b19 612 34 (by decide +kernel)
theorem yr19_19 : block (angChecks 19 a19 b19) 646 34 = true := angBlock_to_block 19 a19 b19 646 34 (by decide +kernel)
theorem yr19_20 : block (angChecks 19 a19 b19) 680 34 = true := angBlock_to_block 19 a19 b19 680 34 (by decide +kernel)
theorem yr19_21 : block (angChecks 19 a19 b19) 714 34 = true := angBlock_to_block 19 a19 b19 714 34 (by decide +kernel)
theorem yr19_22 : block (angChecks 19 a19 b19) 748 34 = true := angBlock_to_block 19 a19 b19 748 34 (by decide +kernel)
theorem yr19_23 : block (angChecks 19 a19 b19) 782 34 = true := angBlock_to_block 19 a19 b19 782 34 (by decide +kernel)
theorem yr19_24 : block (angChecks 19 a19 b19) 816 34 = true := angBlock_to_block 19 a19 b19 816 34 (by decide +kernel)
theorem yr19_25 : block (angChecks 19 a19 b19) 850 34 = true := angBlock_to_block 19 a19 b19 850 34 (by decide +kernel)
theorem yr19_26 : block (angChecks 19 a19 b19) 884 34 = true := angBlock_to_block 19 a19 b19 884 34 (by decide +kernel)
theorem yr19_27 : block (angChecks 19 a19 b19) 918 34 = true := angBlock_to_block 19 a19 b19 918 34 (by decide +kernel)
theorem yr19_28 : block (angChecks 19 a19 b19) 952 34 = true := angBlock_to_block 19 a19 b19 952 34 (by decide +kernel)
theorem yr19_29 : block (angChecks 19 a19 b19) 986 34 = true := angBlock_to_block 19 a19 b19 986 34 (by decide +kernel)
theorem yr19_30 : block (angChecks 19 a19 b19) 1020 6 = true := angBlock_to_block 19 a19 b19 1020 6 (by decide +kernel)
theorem yr19 : angularOK (ycell 19) (read a19) (read b19) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr19_0 yr19_1 rfl rfl) yr19_2 rfl rfl) yr19_3 rfl rfl) yr19_4 rfl rfl) yr19_5 rfl rfl) yr19_6 rfl rfl) yr19_7 rfl rfl) yr19_8 rfl rfl) yr19_9 rfl rfl) yr19_10 rfl rfl) yr19_11 rfl rfl) yr19_12 rfl rfl) yr19_13 rfl rfl) yr19_14 rfl rfl) yr19_15 rfl rfl) yr19_16 rfl rfl) yr19_17 rfl rfl) yr19_18 rfl rfl) yr19_19 rfl rfl) yr19_20 rfl rfl) yr19_21 rfl rfl) yr19_22 rfl rfl) yr19_23 rfl rfl) yr19_24 rfl rfl) yr19_25 rfl rfl) yr19_26 rfl rfl) yr19_27 rfl rfl) yr19_28 rfl rfl) yr19_29 rfl rfl) yr19_30 rfl rfl) (by decide +kernel)

def yv19 : PackedRows := yPacked 19
theorem yt19_0 : block (taylorOK (read b19) yv19) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 0 65 (by decide +kernel)
theorem yt19_1 : block (taylorOK (read b19) yv19) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 65 65 (by decide +kernel)
theorem yt19_2 : block (taylorOK (read b19) yv19) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 130 65 (by decide +kernel)
theorem yt19_3 : block (taylorOK (read b19) yv19) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 195 65 (by decide +kernel)
theorem yt19_4 : block (taylorOK (read b19) yv19) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 260 65 (by decide +kernel)
theorem yt19_5 : block (taylorOK (read b19) yv19) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 325 65 (by decide +kernel)
theorem yt19_6 : block (taylorOK (read b19) yv19) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 390 65 (by decide +kernel)
theorem yt19_7 : block (taylorOK (read b19) yv19) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 455 65 (by decide +kernel)
theorem yt19_8 : block (taylorOK (read b19) yv19) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 520 65 (by decide +kernel)
theorem yt19_9 : block (taylorOK (read b19) yv19) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 585 65 (by decide +kernel)
theorem yt19_10 : block (taylorOK (read b19) yv19) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 650 65 (by decide +kernel)
theorem yt19_11 : block (taylorOK (read b19) yv19) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 715 65 (by decide +kernel)
theorem yt19_12 : block (taylorOK (read b19) yv19) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 780 65 (by decide +kernel)
theorem yt19_13 : block (taylorOK (read b19) yv19) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 845 65 (by decide +kernel)
theorem yt19_14 : block (taylorOK (read b19) yv19) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 910 65 (by decide +kernel)
theorem yt19_15 : block (taylorOK (read b19) yv19) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b19 yv19 975 51 (by decide +kernel)
theorem yt19 : every (taylorOK (read b19) yv19) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt19_0 yt19_1 rfl rfl) yt19_2 rfl rfl) yt19_3 rfl rfl) yt19_4 rfl rfl) yt19_5 rfl rfl) yt19_6 rfl rfl) yt19_7 rfl rfl) yt19_8 rfl rfl) yt19_9 rfl rfl) yt19_10 rfl rfl) yt19_11 rfl rfl) yt19_12 rfl rfl) yt19_13 rfl rfl) yt19_14 rfl rfl) yt19_15 rfl rfl)
theorem yc19_0 : block (columnOK true (flip 19) yv19 ws angular19) 0 1 = true := by decide +kernel
theorem yc19_1 : block (columnOK true (flip 19) yv19 ws angular19) 1 1 = true := by decide +kernel
theorem yc19_2 : block (columnOK true (flip 19) yv19 ws angular19) 2 1 = true := by decide +kernel
theorem yc19_3 : block (columnOK true (flip 19) yv19 ws angular19) 3 1 = true := by decide +kernel
theorem yc19_4 : block (columnOK true (flip 19) yv19 ws angular19) 4 1 = true := by decide +kernel
theorem yc19_5 : block (columnOK true (flip 19) yv19 ws angular19) 5 1 = true := by decide +kernel
theorem yc19_6 : block (columnOK true (flip 19) yv19 ws angular19) 6 1 = true := by decide +kernel
theorem yc19_7 : block (columnOK true (flip 19) yv19 ws angular19) 7 1 = true := by decide +kernel
theorem yc19_8 : block (columnOK true (flip 19) yv19 ws angular19) 8 1 = true := by decide +kernel
theorem yc19_9 : block (columnOK true (flip 19) yv19 ws angular19) 9 1 = true := by decide +kernel
theorem yc19_10 : block (columnOK true (flip 19) yv19 ws angular19) 10 1 = true := by decide +kernel
theorem yc19_11 : block (columnOK true (flip 19) yv19 ws angular19) 11 1 = true := by decide +kernel
theorem yc19_12 : block (columnOK true (flip 19) yv19 ws angular19) 12 1 = true := by decide +kernel
theorem yc19_13 : block (columnOK true (flip 19) yv19 ws angular19) 13 1 = true := by decide +kernel
theorem yc19_14 : block (columnOK true (flip 19) yv19 ws angular19) 14 1 = true := by decide +kernel
theorem yc19_15 : block (columnOK true (flip 19) yv19 ws angular19) 15 1 = true := by decide +kernel
theorem yc19_16 : block (columnOK true (flip 19) yv19 ws angular19) 16 1 = true := by decide +kernel
theorem yc19_17 : block (columnOK true (flip 19) yv19 ws angular19) 17 1 = true := by decide +kernel
theorem yc19_18 : block (columnOK true (flip 19) yv19 ws angular19) 18 1 = true := by decide +kernel
theorem yc19_19 : block (columnOK true (flip 19) yv19 ws angular19) 19 1 = true := by decide +kernel
theorem yc19_20 : block (columnOK true (flip 19) yv19 ws angular19) 20 1 = true := by decide +kernel
theorem yc19_21 : block (columnOK true (flip 19) yv19 ws angular19) 21 1 = true := by decide +kernel
theorem yc19_22 : block (columnOK true (flip 19) yv19 ws angular19) 22 1 = true := by decide +kernel
theorem yc19_23 : block (columnOK true (flip 19) yv19 ws angular19) 23 1 = true := by decide +kernel
theorem yc19_24 : block (columnOK true (flip 19) yv19 ws angular19) 24 1 = true := by decide +kernel
theorem yc19_25 : block (columnOK true (flip 19) yv19 ws angular19) 25 1 = true := by decide +kernel
theorem yc19_26 : block (columnOK true (flip 19) yv19 ws angular19) 26 1 = true := by decide +kernel
theorem yc19_27 : block (columnOK true (flip 19) yv19 ws angular19) 27 1 = true := by decide +kernel
theorem yc19_28 : block (columnOK true (flip 19) yv19 ws angular19) 28 1 = true := by decide +kernel
theorem yc19_29 : block (columnOK true (flip 19) yv19 ws angular19) 29 1 = true := by decide +kernel
theorem yc19_30 : block (columnOK true (flip 19) yv19 ws angular19) 30 1 = true := by decide +kernel
theorem yc19_31 : block (columnOK true (flip 19) yv19 ws angular19) 31 1 = true := by decide +kernel
theorem yc19_32 : block (columnOK true (flip 19) yv19 ws angular19) 32 1 = true := by decide +kernel
theorem yc19_33 : block (columnOK true (flip 19) yv19 ws angular19) 33 1 = true := by decide +kernel
theorem yc19_34 : block (columnOK true (flip 19) yv19 ws angular19) 34 1 = true := by decide +kernel
theorem yc19_35 : block (columnOK true (flip 19) yv19 ws angular19) 35 1 = true := by decide +kernel
theorem yc19_36 : block (columnOK true (flip 19) yv19 ws angular19) 36 1 = true := by decide +kernel
theorem yc19_37 : block (columnOK true (flip 19) yv19 ws angular19) 37 1 = true := by decide +kernel
theorem yc19_38 : block (columnOK true (flip 19) yv19 ws angular19) 38 1 = true := by decide +kernel
theorem yc19_39 : block (columnOK true (flip 19) yv19 ws angular19) 39 1 = true := by decide +kernel
theorem yc19_40 : block (columnOK true (flip 19) yv19 ws angular19) 40 1 = true := by decide +kernel
theorem yc19_41 : block (columnOK true (flip 19) yv19 ws angular19) 41 1 = true := by decide +kernel
theorem yc19_42 : block (columnOK true (flip 19) yv19 ws angular19) 42 1 = true := by decide +kernel
theorem yc19_43 : block (columnOK true (flip 19) yv19 ws angular19) 43 1 = true := by decide +kernel
theorem yc19_44 : block (columnOK true (flip 19) yv19 ws angular19) 44 1 = true := by decide +kernel
theorem yc19_45 : block (columnOK true (flip 19) yv19 ws angular19) 45 1 = true := by decide +kernel
theorem yc19_46 : block (columnOK true (flip 19) yv19 ws angular19) 46 1 = true := by decide +kernel
theorem yc19_47 : block (columnOK true (flip 19) yv19 ws angular19) 47 1 = true := by decide +kernel
theorem yc19_48 : block (columnOK true (flip 19) yv19 ws angular19) 48 1 = true := by decide +kernel
theorem yc19_49 : block (columnOK true (flip 19) yv19 ws angular19) 49 1 = true := by decide +kernel
theorem yc19_50 : block (columnOK true (flip 19) yv19 ws angular19) 50 1 = true := by decide +kernel
theorem yc19_51 : block (columnOK true (flip 19) yv19 ws angular19) 51 1 = true := by decide +kernel
theorem yc19_52 : block (columnOK true (flip 19) yv19 ws angular19) 52 1 = true := by decide +kernel
theorem yc19_53 : block (columnOK true (flip 19) yv19 ws angular19) 53 1 = true := by decide +kernel
theorem yc19_54 : block (columnOK true (flip 19) yv19 ws angular19) 54 1 = true := by decide +kernel
theorem yc19_55 : block (columnOK true (flip 19) yv19 ws angular19) 55 1 = true := by decide +kernel
theorem yc19_56 : block (columnOK true (flip 19) yv19 ws angular19) 56 1 = true := by decide +kernel
theorem yc19_57 : block (columnOK true (flip 19) yv19 ws angular19) 57 1 = true := by decide +kernel
theorem yc19_58 : block (columnOK true (flip 19) yv19 ws angular19) 58 1 = true := by decide +kernel
theorem yc19_59 : block (columnOK true (flip 19) yv19 ws angular19) 59 1 = true := by decide +kernel
theorem yc19_60 : block (columnOK true (flip 19) yv19 ws angular19) 60 1 = true := by decide +kernel
theorem yc19 : every (columnOK true (flip 19) yv19 ws angular19) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc19_0 yc19_1 rfl rfl) yc19_2 rfl rfl) yc19_3 rfl rfl) yc19_4 rfl rfl) yc19_5 rfl rfl) yc19_6 rfl rfl) yc19_7 rfl rfl) yc19_8 rfl rfl) yc19_9 rfl rfl) yc19_10 rfl rfl) yc19_11 rfl rfl) yc19_12 rfl rfl) yc19_13 rfl rfl) yc19_14 rfl rfl) yc19_15 rfl rfl) yc19_16 rfl rfl) yc19_17 rfl rfl) yc19_18 rfl rfl) yc19_19 rfl rfl) yc19_20 rfl rfl) yc19_21 rfl rfl) yc19_22 rfl rfl) yc19_23 rfl rfl) yc19_24 rfl rfl) yc19_25 rfl rfl) yc19_26 rfl rfl) yc19_27 rfl rfl) yc19_28 rfl rfl) yc19_29 rfl rfl) yc19_30 rfl rfl) yc19_31 rfl rfl) yc19_32 rfl rfl) yc19_33 rfl rfl) yc19_34 rfl rfl) yc19_35 rfl rfl) yc19_36 rfl rfl) yc19_37 rfl rfl) yc19_38 rfl rfl) yc19_39 rfl rfl) yc19_40 rfl rfl) yc19_41 rfl rfl) yc19_42 rfl rfl) yc19_43 rfl rfl) yc19_44 rfl rfl) yc19_45 rfl rfl) yc19_46 rfl rfl) yc19_47 rfl rfl) yc19_48 rfl rfl) yc19_49 rfl rfl) yc19_50 rfl rfl) yc19_51 rfl rfl) yc19_52 rfl rfl) yc19_53 rfl rfl) yc19_54 rfl rfl) yc19_55 rfl rfl) yc19_56 rfl rfl) yc19_57 rfl rfl) yc19_58 rfl rfl) yc19_59 rfl rfl) yc19_60 rfl rfl)
theorem yl19 : link 1026 true (flip 19) (read b19) yv19 ws angular19 = true :=
  linkFull yt19 yc19 (by decide +kernel)
theorem mid19 : intermediateOK angular19 = true := by decide +kernel
theorem yc116_0 : block (columnOK true (flip 116) yv19 ws angular116) 0 1 = true := by decide +kernel
theorem yc116_1 : block (columnOK true (flip 116) yv19 ws angular116) 1 1 = true := by decide +kernel
theorem yc116_2 : block (columnOK true (flip 116) yv19 ws angular116) 2 1 = true := by decide +kernel
theorem yc116_3 : block (columnOK true (flip 116) yv19 ws angular116) 3 1 = true := by decide +kernel
theorem yc116_4 : block (columnOK true (flip 116) yv19 ws angular116) 4 1 = true := by decide +kernel
theorem yc116_5 : block (columnOK true (flip 116) yv19 ws angular116) 5 1 = true := by decide +kernel
theorem yc116_6 : block (columnOK true (flip 116) yv19 ws angular116) 6 1 = true := by decide +kernel
theorem yc116_7 : block (columnOK true (flip 116) yv19 ws angular116) 7 1 = true := by decide +kernel
theorem yc116_8 : block (columnOK true (flip 116) yv19 ws angular116) 8 1 = true := by decide +kernel
theorem yc116_9 : block (columnOK true (flip 116) yv19 ws angular116) 9 1 = true := by decide +kernel
theorem yc116_10 : block (columnOK true (flip 116) yv19 ws angular116) 10 1 = true := by decide +kernel
theorem yc116_11 : block (columnOK true (flip 116) yv19 ws angular116) 11 1 = true := by decide +kernel
theorem yc116_12 : block (columnOK true (flip 116) yv19 ws angular116) 12 1 = true := by decide +kernel
theorem yc116_13 : block (columnOK true (flip 116) yv19 ws angular116) 13 1 = true := by decide +kernel
theorem yc116_14 : block (columnOK true (flip 116) yv19 ws angular116) 14 1 = true := by decide +kernel
theorem yc116_15 : block (columnOK true (flip 116) yv19 ws angular116) 15 1 = true := by decide +kernel
theorem yc116_16 : block (columnOK true (flip 116) yv19 ws angular116) 16 1 = true := by decide +kernel
theorem yc116_17 : block (columnOK true (flip 116) yv19 ws angular116) 17 1 = true := by decide +kernel
theorem yc116_18 : block (columnOK true (flip 116) yv19 ws angular116) 18 1 = true := by decide +kernel
theorem yc116_19 : block (columnOK true (flip 116) yv19 ws angular116) 19 1 = true := by decide +kernel
theorem yc116_20 : block (columnOK true (flip 116) yv19 ws angular116) 20 1 = true := by decide +kernel
theorem yc116_21 : block (columnOK true (flip 116) yv19 ws angular116) 21 1 = true := by decide +kernel
theorem yc116_22 : block (columnOK true (flip 116) yv19 ws angular116) 22 1 = true := by decide +kernel
theorem yc116_23 : block (columnOK true (flip 116) yv19 ws angular116) 23 1 = true := by decide +kernel
theorem yc116_24 : block (columnOK true (flip 116) yv19 ws angular116) 24 1 = true := by decide +kernel
theorem yc116_25 : block (columnOK true (flip 116) yv19 ws angular116) 25 1 = true := by decide +kernel
theorem yc116_26 : block (columnOK true (flip 116) yv19 ws angular116) 26 1 = true := by decide +kernel
theorem yc116_27 : block (columnOK true (flip 116) yv19 ws angular116) 27 1 = true := by decide +kernel
theorem yc116_28 : block (columnOK true (flip 116) yv19 ws angular116) 28 1 = true := by decide +kernel
theorem yc116_29 : block (columnOK true (flip 116) yv19 ws angular116) 29 1 = true := by decide +kernel
theorem yc116_30 : block (columnOK true (flip 116) yv19 ws angular116) 30 1 = true := by decide +kernel
theorem yc116_31 : block (columnOK true (flip 116) yv19 ws angular116) 31 1 = true := by decide +kernel
theorem yc116_32 : block (columnOK true (flip 116) yv19 ws angular116) 32 1 = true := by decide +kernel
theorem yc116_33 : block (columnOK true (flip 116) yv19 ws angular116) 33 1 = true := by decide +kernel
theorem yc116_34 : block (columnOK true (flip 116) yv19 ws angular116) 34 1 = true := by decide +kernel
theorem yc116_35 : block (columnOK true (flip 116) yv19 ws angular116) 35 1 = true := by decide +kernel
theorem yc116_36 : block (columnOK true (flip 116) yv19 ws angular116) 36 1 = true := by decide +kernel
theorem yc116_37 : block (columnOK true (flip 116) yv19 ws angular116) 37 1 = true := by decide +kernel
theorem yc116_38 : block (columnOK true (flip 116) yv19 ws angular116) 38 1 = true := by decide +kernel
theorem yc116_39 : block (columnOK true (flip 116) yv19 ws angular116) 39 1 = true := by decide +kernel
theorem yc116_40 : block (columnOK true (flip 116) yv19 ws angular116) 40 1 = true := by decide +kernel
theorem yc116_41 : block (columnOK true (flip 116) yv19 ws angular116) 41 1 = true := by decide +kernel
theorem yc116_42 : block (columnOK true (flip 116) yv19 ws angular116) 42 1 = true := by decide +kernel
theorem yc116_43 : block (columnOK true (flip 116) yv19 ws angular116) 43 1 = true := by decide +kernel
theorem yc116_44 : block (columnOK true (flip 116) yv19 ws angular116) 44 1 = true := by decide +kernel
theorem yc116_45 : block (columnOK true (flip 116) yv19 ws angular116) 45 1 = true := by decide +kernel
theorem yc116_46 : block (columnOK true (flip 116) yv19 ws angular116) 46 1 = true := by decide +kernel
theorem yc116_47 : block (columnOK true (flip 116) yv19 ws angular116) 47 1 = true := by decide +kernel
theorem yc116_48 : block (columnOK true (flip 116) yv19 ws angular116) 48 1 = true := by decide +kernel
theorem yc116_49 : block (columnOK true (flip 116) yv19 ws angular116) 49 1 = true := by decide +kernel
theorem yc116_50 : block (columnOK true (flip 116) yv19 ws angular116) 50 1 = true := by decide +kernel
theorem yc116_51 : block (columnOK true (flip 116) yv19 ws angular116) 51 1 = true := by decide +kernel
theorem yc116_52 : block (columnOK true (flip 116) yv19 ws angular116) 52 1 = true := by decide +kernel
theorem yc116_53 : block (columnOK true (flip 116) yv19 ws angular116) 53 1 = true := by decide +kernel
theorem yc116_54 : block (columnOK true (flip 116) yv19 ws angular116) 54 1 = true := by decide +kernel
theorem yc116_55 : block (columnOK true (flip 116) yv19 ws angular116) 55 1 = true := by decide +kernel
theorem yc116_56 : block (columnOK true (flip 116) yv19 ws angular116) 56 1 = true := by decide +kernel
theorem yc116_57 : block (columnOK true (flip 116) yv19 ws angular116) 57 1 = true := by decide +kernel
theorem yc116_58 : block (columnOK true (flip 116) yv19 ws angular116) 58 1 = true := by decide +kernel
theorem yc116_59 : block (columnOK true (flip 116) yv19 ws angular116) 59 1 = true := by decide +kernel
theorem yc116_60 : block (columnOK true (flip 116) yv19 ws angular116) 60 1 = true := by decide +kernel
theorem yc116 : every (columnOK true (flip 116) yv19 ws angular116) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc116_0 yc116_1 rfl rfl) yc116_2 rfl rfl) yc116_3 rfl rfl) yc116_4 rfl rfl) yc116_5 rfl rfl) yc116_6 rfl rfl) yc116_7 rfl rfl) yc116_8 rfl rfl) yc116_9 rfl rfl) yc116_10 rfl rfl) yc116_11 rfl rfl) yc116_12 rfl rfl) yc116_13 rfl rfl) yc116_14 rfl rfl) yc116_15 rfl rfl) yc116_16 rfl rfl) yc116_17 rfl rfl) yc116_18 rfl rfl) yc116_19 rfl rfl) yc116_20 rfl rfl) yc116_21 rfl rfl) yc116_22 rfl rfl) yc116_23 rfl rfl) yc116_24 rfl rfl) yc116_25 rfl rfl) yc116_26 rfl rfl) yc116_27 rfl rfl) yc116_28 rfl rfl) yc116_29 rfl rfl) yc116_30 rfl rfl) yc116_31 rfl rfl) yc116_32 rfl rfl) yc116_33 rfl rfl) yc116_34 rfl rfl) yc116_35 rfl rfl) yc116_36 rfl rfl) yc116_37 rfl rfl) yc116_38 rfl rfl) yc116_39 rfl rfl) yc116_40 rfl rfl) yc116_41 rfl rfl) yc116_42 rfl rfl) yc116_43 rfl rfl) yc116_44 rfl rfl) yc116_45 rfl rfl) yc116_46 rfl rfl) yc116_47 rfl rfl) yc116_48 rfl rfl) yc116_49 rfl rfl) yc116_50 rfl rfl) yc116_51 rfl rfl) yc116_52 rfl rfl) yc116_53 rfl rfl) yc116_54 rfl rfl) yc116_55 rfl rfl) yc116_56 rfl rfl) yc116_57 rfl rfl) yc116_58 rfl rfl) yc116_59 rfl rfl) yc116_60 rfl rfl)
theorem yl116 : link 1026 true (flip 116) (read b19) yv19 ws angular116 = true :=
  linkFull yt19 yc116 (by decide +kernel)
theorem mid116 : intermediateOK angular116 = true := by decide +kernel
