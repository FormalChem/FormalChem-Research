import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a53 : Data := yReal 53
def b53 : Data := yImag 53
theorem yr53_0 : block (angChecks 53 a53 b53) 0 34 = true := angBlock_to_block 53 a53 b53 0 34 (by decide +kernel)
theorem yr53_1 : block (angChecks 53 a53 b53) 34 34 = true := angBlock_to_block 53 a53 b53 34 34 (by decide +kernel)
theorem yr53_2 : block (angChecks 53 a53 b53) 68 34 = true := angBlock_to_block 53 a53 b53 68 34 (by decide +kernel)
theorem yr53_3 : block (angChecks 53 a53 b53) 102 34 = true := angBlock_to_block 53 a53 b53 102 34 (by decide +kernel)
theorem yr53_4 : block (angChecks 53 a53 b53) 136 34 = true := angBlock_to_block 53 a53 b53 136 34 (by decide +kernel)
theorem yr53_5 : block (angChecks 53 a53 b53) 170 34 = true := angBlock_to_block 53 a53 b53 170 34 (by decide +kernel)
theorem yr53_6 : block (angChecks 53 a53 b53) 204 34 = true := angBlock_to_block 53 a53 b53 204 34 (by decide +kernel)
theorem yr53_7 : block (angChecks 53 a53 b53) 238 34 = true := angBlock_to_block 53 a53 b53 238 34 (by decide +kernel)
theorem yr53_8 : block (angChecks 53 a53 b53) 272 34 = true := angBlock_to_block 53 a53 b53 272 34 (by decide +kernel)
theorem yr53_9 : block (angChecks 53 a53 b53) 306 34 = true := angBlock_to_block 53 a53 b53 306 34 (by decide +kernel)
theorem yr53_10 : block (angChecks 53 a53 b53) 340 34 = true := angBlock_to_block 53 a53 b53 340 34 (by decide +kernel)
theorem yr53_11 : block (angChecks 53 a53 b53) 374 34 = true := angBlock_to_block 53 a53 b53 374 34 (by decide +kernel)
theorem yr53_12 : block (angChecks 53 a53 b53) 408 34 = true := angBlock_to_block 53 a53 b53 408 34 (by decide +kernel)
theorem yr53_13 : block (angChecks 53 a53 b53) 442 34 = true := angBlock_to_block 53 a53 b53 442 34 (by decide +kernel)
theorem yr53_14 : block (angChecks 53 a53 b53) 476 34 = true := angBlock_to_block 53 a53 b53 476 34 (by decide +kernel)
theorem yr53_15 : block (angChecks 53 a53 b53) 510 34 = true := angBlock_to_block 53 a53 b53 510 34 (by decide +kernel)
theorem yr53_16 : block (angChecks 53 a53 b53) 544 34 = true := angBlock_to_block 53 a53 b53 544 34 (by decide +kernel)
theorem yr53_17 : block (angChecks 53 a53 b53) 578 34 = true := angBlock_to_block 53 a53 b53 578 34 (by decide +kernel)
theorem yr53_18 : block (angChecks 53 a53 b53) 612 34 = true := angBlock_to_block 53 a53 b53 612 34 (by decide +kernel)
theorem yr53_19 : block (angChecks 53 a53 b53) 646 34 = true := angBlock_to_block 53 a53 b53 646 34 (by decide +kernel)
theorem yr53_20 : block (angChecks 53 a53 b53) 680 34 = true := angBlock_to_block 53 a53 b53 680 34 (by decide +kernel)
theorem yr53_21 : block (angChecks 53 a53 b53) 714 34 = true := angBlock_to_block 53 a53 b53 714 34 (by decide +kernel)
theorem yr53_22 : block (angChecks 53 a53 b53) 748 34 = true := angBlock_to_block 53 a53 b53 748 34 (by decide +kernel)
theorem yr53_23 : block (angChecks 53 a53 b53) 782 34 = true := angBlock_to_block 53 a53 b53 782 34 (by decide +kernel)
theorem yr53_24 : block (angChecks 53 a53 b53) 816 34 = true := angBlock_to_block 53 a53 b53 816 34 (by decide +kernel)
theorem yr53_25 : block (angChecks 53 a53 b53) 850 34 = true := angBlock_to_block 53 a53 b53 850 34 (by decide +kernel)
theorem yr53_26 : block (angChecks 53 a53 b53) 884 34 = true := angBlock_to_block 53 a53 b53 884 34 (by decide +kernel)
theorem yr53_27 : block (angChecks 53 a53 b53) 918 34 = true := angBlock_to_block 53 a53 b53 918 34 (by decide +kernel)
theorem yr53_28 : block (angChecks 53 a53 b53) 952 34 = true := angBlock_to_block 53 a53 b53 952 34 (by decide +kernel)
theorem yr53_29 : block (angChecks 53 a53 b53) 986 34 = true := angBlock_to_block 53 a53 b53 986 34 (by decide +kernel)
theorem yr53_30 : block (angChecks 53 a53 b53) 1020 6 = true := angBlock_to_block 53 a53 b53 1020 6 (by decide +kernel)
theorem yr53 : angularOK (ycell 53) (read a53) (read b53) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr53_0 yr53_1 rfl rfl) yr53_2 rfl rfl) yr53_3 rfl rfl) yr53_4 rfl rfl) yr53_5 rfl rfl) yr53_6 rfl rfl) yr53_7 rfl rfl) yr53_8 rfl rfl) yr53_9 rfl rfl) yr53_10 rfl rfl) yr53_11 rfl rfl) yr53_12 rfl rfl) yr53_13 rfl rfl) yr53_14 rfl rfl) yr53_15 rfl rfl) yr53_16 rfl rfl) yr53_17 rfl rfl) yr53_18 rfl rfl) yr53_19 rfl rfl) yr53_20 rfl rfl) yr53_21 rfl rfl) yr53_22 rfl rfl) yr53_23 rfl rfl) yr53_24 rfl rfl) yr53_25 rfl rfl) yr53_26 rfl rfl) yr53_27 rfl rfl) yr53_28 rfl rfl) yr53_29 rfl rfl) yr53_30 rfl rfl) (by decide +kernel)

def yv53 : PackedRows := yPacked 53
theorem yt53_0 : block (taylorOK (read b53) yv53) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 0 65 (by decide +kernel)
theorem yt53_1 : block (taylorOK (read b53) yv53) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 65 65 (by decide +kernel)
theorem yt53_2 : block (taylorOK (read b53) yv53) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 130 65 (by decide +kernel)
theorem yt53_3 : block (taylorOK (read b53) yv53) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 195 65 (by decide +kernel)
theorem yt53_4 : block (taylorOK (read b53) yv53) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 260 65 (by decide +kernel)
theorem yt53_5 : block (taylorOK (read b53) yv53) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 325 65 (by decide +kernel)
theorem yt53_6 : block (taylorOK (read b53) yv53) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 390 65 (by decide +kernel)
theorem yt53_7 : block (taylorOK (read b53) yv53) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 455 65 (by decide +kernel)
theorem yt53_8 : block (taylorOK (read b53) yv53) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 520 65 (by decide +kernel)
theorem yt53_9 : block (taylorOK (read b53) yv53) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 585 65 (by decide +kernel)
theorem yt53_10 : block (taylorOK (read b53) yv53) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 650 65 (by decide +kernel)
theorem yt53_11 : block (taylorOK (read b53) yv53) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 715 65 (by decide +kernel)
theorem yt53_12 : block (taylorOK (read b53) yv53) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 780 65 (by decide +kernel)
theorem yt53_13 : block (taylorOK (read b53) yv53) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 845 65 (by decide +kernel)
theorem yt53_14 : block (taylorOK (read b53) yv53) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 910 65 (by decide +kernel)
theorem yt53_15 : block (taylorOK (read b53) yv53) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b53 yv53 975 51 (by decide +kernel)
theorem yt53 : every (taylorOK (read b53) yv53) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt53_0 yt53_1 rfl rfl) yt53_2 rfl rfl) yt53_3 rfl rfl) yt53_4 rfl rfl) yt53_5 rfl rfl) yt53_6 rfl rfl) yt53_7 rfl rfl) yt53_8 rfl rfl) yt53_9 rfl rfl) yt53_10 rfl rfl) yt53_11 rfl rfl) yt53_12 rfl rfl) yt53_13 rfl rfl) yt53_14 rfl rfl) yt53_15 rfl rfl)
theorem yc53_0 : block (columnOK true (flip 53) yv53 ws angular53) 0 1 = true := by decide +kernel
theorem yc53_1 : block (columnOK true (flip 53) yv53 ws angular53) 1 1 = true := by decide +kernel
theorem yc53_2 : block (columnOK true (flip 53) yv53 ws angular53) 2 1 = true := by decide +kernel
theorem yc53_3 : block (columnOK true (flip 53) yv53 ws angular53) 3 1 = true := by decide +kernel
theorem yc53_4 : block (columnOK true (flip 53) yv53 ws angular53) 4 1 = true := by decide +kernel
theorem yc53_5 : block (columnOK true (flip 53) yv53 ws angular53) 5 1 = true := by decide +kernel
theorem yc53_6 : block (columnOK true (flip 53) yv53 ws angular53) 6 1 = true := by decide +kernel
theorem yc53_7 : block (columnOK true (flip 53) yv53 ws angular53) 7 1 = true := by decide +kernel
theorem yc53_8 : block (columnOK true (flip 53) yv53 ws angular53) 8 1 = true := by decide +kernel
theorem yc53_9 : block (columnOK true (flip 53) yv53 ws angular53) 9 1 = true := by decide +kernel
theorem yc53_10 : block (columnOK true (flip 53) yv53 ws angular53) 10 1 = true := by decide +kernel
theorem yc53_11 : block (columnOK true (flip 53) yv53 ws angular53) 11 1 = true := by decide +kernel
theorem yc53_12 : block (columnOK true (flip 53) yv53 ws angular53) 12 1 = true := by decide +kernel
theorem yc53_13 : block (columnOK true (flip 53) yv53 ws angular53) 13 1 = true := by decide +kernel
theorem yc53_14 : block (columnOK true (flip 53) yv53 ws angular53) 14 1 = true := by decide +kernel
theorem yc53_15 : block (columnOK true (flip 53) yv53 ws angular53) 15 1 = true := by decide +kernel
theorem yc53_16 : block (columnOK true (flip 53) yv53 ws angular53) 16 1 = true := by decide +kernel
theorem yc53_17 : block (columnOK true (flip 53) yv53 ws angular53) 17 1 = true := by decide +kernel
theorem yc53_18 : block (columnOK true (flip 53) yv53 ws angular53) 18 1 = true := by decide +kernel
theorem yc53_19 : block (columnOK true (flip 53) yv53 ws angular53) 19 1 = true := by decide +kernel
theorem yc53_20 : block (columnOK true (flip 53) yv53 ws angular53) 20 1 = true := by decide +kernel
theorem yc53_21 : block (columnOK true (flip 53) yv53 ws angular53) 21 1 = true := by decide +kernel
theorem yc53_22 : block (columnOK true (flip 53) yv53 ws angular53) 22 1 = true := by decide +kernel
theorem yc53_23 : block (columnOK true (flip 53) yv53 ws angular53) 23 1 = true := by decide +kernel
theorem yc53_24 : block (columnOK true (flip 53) yv53 ws angular53) 24 1 = true := by decide +kernel
theorem yc53_25 : block (columnOK true (flip 53) yv53 ws angular53) 25 1 = true := by decide +kernel
theorem yc53_26 : block (columnOK true (flip 53) yv53 ws angular53) 26 1 = true := by decide +kernel
theorem yc53_27 : block (columnOK true (flip 53) yv53 ws angular53) 27 1 = true := by decide +kernel
theorem yc53_28 : block (columnOK true (flip 53) yv53 ws angular53) 28 1 = true := by decide +kernel
theorem yc53_29 : block (columnOK true (flip 53) yv53 ws angular53) 29 1 = true := by decide +kernel
theorem yc53_30 : block (columnOK true (flip 53) yv53 ws angular53) 30 1 = true := by decide +kernel
theorem yc53_31 : block (columnOK true (flip 53) yv53 ws angular53) 31 1 = true := by decide +kernel
theorem yc53_32 : block (columnOK true (flip 53) yv53 ws angular53) 32 1 = true := by decide +kernel
theorem yc53_33 : block (columnOK true (flip 53) yv53 ws angular53) 33 1 = true := by decide +kernel
theorem yc53_34 : block (columnOK true (flip 53) yv53 ws angular53) 34 1 = true := by decide +kernel
theorem yc53_35 : block (columnOK true (flip 53) yv53 ws angular53) 35 1 = true := by decide +kernel
theorem yc53_36 : block (columnOK true (flip 53) yv53 ws angular53) 36 1 = true := by decide +kernel
theorem yc53_37 : block (columnOK true (flip 53) yv53 ws angular53) 37 1 = true := by decide +kernel
theorem yc53_38 : block (columnOK true (flip 53) yv53 ws angular53) 38 1 = true := by decide +kernel
theorem yc53_39 : block (columnOK true (flip 53) yv53 ws angular53) 39 1 = true := by decide +kernel
theorem yc53_40 : block (columnOK true (flip 53) yv53 ws angular53) 40 1 = true := by decide +kernel
theorem yc53_41 : block (columnOK true (flip 53) yv53 ws angular53) 41 1 = true := by decide +kernel
theorem yc53_42 : block (columnOK true (flip 53) yv53 ws angular53) 42 1 = true := by decide +kernel
theorem yc53_43 : block (columnOK true (flip 53) yv53 ws angular53) 43 1 = true := by decide +kernel
theorem yc53_44 : block (columnOK true (flip 53) yv53 ws angular53) 44 1 = true := by decide +kernel
theorem yc53_45 : block (columnOK true (flip 53) yv53 ws angular53) 45 1 = true := by decide +kernel
theorem yc53_46 : block (columnOK true (flip 53) yv53 ws angular53) 46 1 = true := by decide +kernel
theorem yc53_47 : block (columnOK true (flip 53) yv53 ws angular53) 47 1 = true := by decide +kernel
theorem yc53_48 : block (columnOK true (flip 53) yv53 ws angular53) 48 1 = true := by decide +kernel
theorem yc53_49 : block (columnOK true (flip 53) yv53 ws angular53) 49 1 = true := by decide +kernel
theorem yc53_50 : block (columnOK true (flip 53) yv53 ws angular53) 50 1 = true := by decide +kernel
theorem yc53_51 : block (columnOK true (flip 53) yv53 ws angular53) 51 1 = true := by decide +kernel
theorem yc53_52 : block (columnOK true (flip 53) yv53 ws angular53) 52 1 = true := by decide +kernel
theorem yc53_53 : block (columnOK true (flip 53) yv53 ws angular53) 53 1 = true := by decide +kernel
theorem yc53_54 : block (columnOK true (flip 53) yv53 ws angular53) 54 1 = true := by decide +kernel
theorem yc53_55 : block (columnOK true (flip 53) yv53 ws angular53) 55 1 = true := by decide +kernel
theorem yc53_56 : block (columnOK true (flip 53) yv53 ws angular53) 56 1 = true := by decide +kernel
theorem yc53_57 : block (columnOK true (flip 53) yv53 ws angular53) 57 1 = true := by decide +kernel
theorem yc53_58 : block (columnOK true (flip 53) yv53 ws angular53) 58 1 = true := by decide +kernel
theorem yc53_59 : block (columnOK true (flip 53) yv53 ws angular53) 59 1 = true := by decide +kernel
theorem yc53_60 : block (columnOK true (flip 53) yv53 ws angular53) 60 1 = true := by decide +kernel
theorem yc53 : every (columnOK true (flip 53) yv53 ws angular53) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc53_0 yc53_1 rfl rfl) yc53_2 rfl rfl) yc53_3 rfl rfl) yc53_4 rfl rfl) yc53_5 rfl rfl) yc53_6 rfl rfl) yc53_7 rfl rfl) yc53_8 rfl rfl) yc53_9 rfl rfl) yc53_10 rfl rfl) yc53_11 rfl rfl) yc53_12 rfl rfl) yc53_13 rfl rfl) yc53_14 rfl rfl) yc53_15 rfl rfl) yc53_16 rfl rfl) yc53_17 rfl rfl) yc53_18 rfl rfl) yc53_19 rfl rfl) yc53_20 rfl rfl) yc53_21 rfl rfl) yc53_22 rfl rfl) yc53_23 rfl rfl) yc53_24 rfl rfl) yc53_25 rfl rfl) yc53_26 rfl rfl) yc53_27 rfl rfl) yc53_28 rfl rfl) yc53_29 rfl rfl) yc53_30 rfl rfl) yc53_31 rfl rfl) yc53_32 rfl rfl) yc53_33 rfl rfl) yc53_34 rfl rfl) yc53_35 rfl rfl) yc53_36 rfl rfl) yc53_37 rfl rfl) yc53_38 rfl rfl) yc53_39 rfl rfl) yc53_40 rfl rfl) yc53_41 rfl rfl) yc53_42 rfl rfl) yc53_43 rfl rfl) yc53_44 rfl rfl) yc53_45 rfl rfl) yc53_46 rfl rfl) yc53_47 rfl rfl) yc53_48 rfl rfl) yc53_49 rfl rfl) yc53_50 rfl rfl) yc53_51 rfl rfl) yc53_52 rfl rfl) yc53_53 rfl rfl) yc53_54 rfl rfl) yc53_55 rfl rfl) yc53_56 rfl rfl) yc53_57 rfl rfl) yc53_58 rfl rfl) yc53_59 rfl rfl) yc53_60 rfl rfl)
theorem yl53 : link 1026 true (flip 53) (read b53) yv53 ws angular53 = true :=
  linkFull yt53 yc53 (by decide +kernel)
theorem mid53 : intermediateOK angular53 = true := by decide +kernel
theorem yc150_0 : block (columnOK true (flip 150) yv53 ws angular150) 0 1 = true := by decide +kernel
theorem yc150_1 : block (columnOK true (flip 150) yv53 ws angular150) 1 1 = true := by decide +kernel
theorem yc150_2 : block (columnOK true (flip 150) yv53 ws angular150) 2 1 = true := by decide +kernel
theorem yc150_3 : block (columnOK true (flip 150) yv53 ws angular150) 3 1 = true := by decide +kernel
theorem yc150_4 : block (columnOK true (flip 150) yv53 ws angular150) 4 1 = true := by decide +kernel
theorem yc150_5 : block (columnOK true (flip 150) yv53 ws angular150) 5 1 = true := by decide +kernel
theorem yc150_6 : block (columnOK true (flip 150) yv53 ws angular150) 6 1 = true := by decide +kernel
theorem yc150_7 : block (columnOK true (flip 150) yv53 ws angular150) 7 1 = true := by decide +kernel
theorem yc150_8 : block (columnOK true (flip 150) yv53 ws angular150) 8 1 = true := by decide +kernel
theorem yc150_9 : block (columnOK true (flip 150) yv53 ws angular150) 9 1 = true := by decide +kernel
theorem yc150_10 : block (columnOK true (flip 150) yv53 ws angular150) 10 1 = true := by decide +kernel
theorem yc150_11 : block (columnOK true (flip 150) yv53 ws angular150) 11 1 = true := by decide +kernel
theorem yc150_12 : block (columnOK true (flip 150) yv53 ws angular150) 12 1 = true := by decide +kernel
theorem yc150_13 : block (columnOK true (flip 150) yv53 ws angular150) 13 1 = true := by decide +kernel
theorem yc150_14 : block (columnOK true (flip 150) yv53 ws angular150) 14 1 = true := by decide +kernel
theorem yc150_15 : block (columnOK true (flip 150) yv53 ws angular150) 15 1 = true := by decide +kernel
theorem yc150_16 : block (columnOK true (flip 150) yv53 ws angular150) 16 1 = true := by decide +kernel
theorem yc150_17 : block (columnOK true (flip 150) yv53 ws angular150) 17 1 = true := by decide +kernel
theorem yc150_18 : block (columnOK true (flip 150) yv53 ws angular150) 18 1 = true := by decide +kernel
theorem yc150_19 : block (columnOK true (flip 150) yv53 ws angular150) 19 1 = true := by decide +kernel
theorem yc150_20 : block (columnOK true (flip 150) yv53 ws angular150) 20 1 = true := by decide +kernel
theorem yc150_21 : block (columnOK true (flip 150) yv53 ws angular150) 21 1 = true := by decide +kernel
theorem yc150_22 : block (columnOK true (flip 150) yv53 ws angular150) 22 1 = true := by decide +kernel
theorem yc150_23 : block (columnOK true (flip 150) yv53 ws angular150) 23 1 = true := by decide +kernel
theorem yc150_24 : block (columnOK true (flip 150) yv53 ws angular150) 24 1 = true := by decide +kernel
theorem yc150_25 : block (columnOK true (flip 150) yv53 ws angular150) 25 1 = true := by decide +kernel
theorem yc150_26 : block (columnOK true (flip 150) yv53 ws angular150) 26 1 = true := by decide +kernel
theorem yc150_27 : block (columnOK true (flip 150) yv53 ws angular150) 27 1 = true := by decide +kernel
theorem yc150_28 : block (columnOK true (flip 150) yv53 ws angular150) 28 1 = true := by decide +kernel
theorem yc150_29 : block (columnOK true (flip 150) yv53 ws angular150) 29 1 = true := by decide +kernel
theorem yc150_30 : block (columnOK true (flip 150) yv53 ws angular150) 30 1 = true := by decide +kernel
theorem yc150_31 : block (columnOK true (flip 150) yv53 ws angular150) 31 1 = true := by decide +kernel
theorem yc150_32 : block (columnOK true (flip 150) yv53 ws angular150) 32 1 = true := by decide +kernel
theorem yc150_33 : block (columnOK true (flip 150) yv53 ws angular150) 33 1 = true := by decide +kernel
theorem yc150_34 : block (columnOK true (flip 150) yv53 ws angular150) 34 1 = true := by decide +kernel
theorem yc150_35 : block (columnOK true (flip 150) yv53 ws angular150) 35 1 = true := by decide +kernel
theorem yc150_36 : block (columnOK true (flip 150) yv53 ws angular150) 36 1 = true := by decide +kernel
theorem yc150_37 : block (columnOK true (flip 150) yv53 ws angular150) 37 1 = true := by decide +kernel
theorem yc150_38 : block (columnOK true (flip 150) yv53 ws angular150) 38 1 = true := by decide +kernel
theorem yc150_39 : block (columnOK true (flip 150) yv53 ws angular150) 39 1 = true := by decide +kernel
theorem yc150_40 : block (columnOK true (flip 150) yv53 ws angular150) 40 1 = true := by decide +kernel
theorem yc150_41 : block (columnOK true (flip 150) yv53 ws angular150) 41 1 = true := by decide +kernel
theorem yc150_42 : block (columnOK true (flip 150) yv53 ws angular150) 42 1 = true := by decide +kernel
theorem yc150_43 : block (columnOK true (flip 150) yv53 ws angular150) 43 1 = true := by decide +kernel
theorem yc150_44 : block (columnOK true (flip 150) yv53 ws angular150) 44 1 = true := by decide +kernel
theorem yc150_45 : block (columnOK true (flip 150) yv53 ws angular150) 45 1 = true := by decide +kernel
theorem yc150_46 : block (columnOK true (flip 150) yv53 ws angular150) 46 1 = true := by decide +kernel
theorem yc150_47 : block (columnOK true (flip 150) yv53 ws angular150) 47 1 = true := by decide +kernel
theorem yc150_48 : block (columnOK true (flip 150) yv53 ws angular150) 48 1 = true := by decide +kernel
theorem yc150_49 : block (columnOK true (flip 150) yv53 ws angular150) 49 1 = true := by decide +kernel
theorem yc150_50 : block (columnOK true (flip 150) yv53 ws angular150) 50 1 = true := by decide +kernel
theorem yc150_51 : block (columnOK true (flip 150) yv53 ws angular150) 51 1 = true := by decide +kernel
theorem yc150_52 : block (columnOK true (flip 150) yv53 ws angular150) 52 1 = true := by decide +kernel
theorem yc150_53 : block (columnOK true (flip 150) yv53 ws angular150) 53 1 = true := by decide +kernel
theorem yc150_54 : block (columnOK true (flip 150) yv53 ws angular150) 54 1 = true := by decide +kernel
theorem yc150_55 : block (columnOK true (flip 150) yv53 ws angular150) 55 1 = true := by decide +kernel
theorem yc150_56 : block (columnOK true (flip 150) yv53 ws angular150) 56 1 = true := by decide +kernel
theorem yc150_57 : block (columnOK true (flip 150) yv53 ws angular150) 57 1 = true := by decide +kernel
theorem yc150_58 : block (columnOK true (flip 150) yv53 ws angular150) 58 1 = true := by decide +kernel
theorem yc150_59 : block (columnOK true (flip 150) yv53 ws angular150) 59 1 = true := by decide +kernel
theorem yc150_60 : block (columnOK true (flip 150) yv53 ws angular150) 60 1 = true := by decide +kernel
theorem yc150 : every (columnOK true (flip 150) yv53 ws angular150) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc150_0 yc150_1 rfl rfl) yc150_2 rfl rfl) yc150_3 rfl rfl) yc150_4 rfl rfl) yc150_5 rfl rfl) yc150_6 rfl rfl) yc150_7 rfl rfl) yc150_8 rfl rfl) yc150_9 rfl rfl) yc150_10 rfl rfl) yc150_11 rfl rfl) yc150_12 rfl rfl) yc150_13 rfl rfl) yc150_14 rfl rfl) yc150_15 rfl rfl) yc150_16 rfl rfl) yc150_17 rfl rfl) yc150_18 rfl rfl) yc150_19 rfl rfl) yc150_20 rfl rfl) yc150_21 rfl rfl) yc150_22 rfl rfl) yc150_23 rfl rfl) yc150_24 rfl rfl) yc150_25 rfl rfl) yc150_26 rfl rfl) yc150_27 rfl rfl) yc150_28 rfl rfl) yc150_29 rfl rfl) yc150_30 rfl rfl) yc150_31 rfl rfl) yc150_32 rfl rfl) yc150_33 rfl rfl) yc150_34 rfl rfl) yc150_35 rfl rfl) yc150_36 rfl rfl) yc150_37 rfl rfl) yc150_38 rfl rfl) yc150_39 rfl rfl) yc150_40 rfl rfl) yc150_41 rfl rfl) yc150_42 rfl rfl) yc150_43 rfl rfl) yc150_44 rfl rfl) yc150_45 rfl rfl) yc150_46 rfl rfl) yc150_47 rfl rfl) yc150_48 rfl rfl) yc150_49 rfl rfl) yc150_50 rfl rfl) yc150_51 rfl rfl) yc150_52 rfl rfl) yc150_53 rfl rfl) yc150_54 rfl rfl) yc150_55 rfl rfl) yc150_56 rfl rfl) yc150_57 rfl rfl) yc150_58 rfl rfl) yc150_59 rfl rfl) yc150_60 rfl rfl)
theorem yl150 : link 1026 true (flip 150) (read b53) yv53 ws angular150 = true :=
  linkFull yt53 yc150 (by decide +kernel)
theorem mid150 : intermediateOK angular150 = true := by decide +kernel
