import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a52 : Data := yReal 52
def b52 : Data := yImag 52
theorem yr52_0 : block (angChecks 52 a52 b52) 0 34 = true := angBlock_to_block 52 a52 b52 0 34 (by decide +kernel)
theorem yr52_1 : block (angChecks 52 a52 b52) 34 34 = true := angBlock_to_block 52 a52 b52 34 34 (by decide +kernel)
theorem yr52_2 : block (angChecks 52 a52 b52) 68 34 = true := angBlock_to_block 52 a52 b52 68 34 (by decide +kernel)
theorem yr52_3 : block (angChecks 52 a52 b52) 102 34 = true := angBlock_to_block 52 a52 b52 102 34 (by decide +kernel)
theorem yr52_4 : block (angChecks 52 a52 b52) 136 34 = true := angBlock_to_block 52 a52 b52 136 34 (by decide +kernel)
theorem yr52_5 : block (angChecks 52 a52 b52) 170 34 = true := angBlock_to_block 52 a52 b52 170 34 (by decide +kernel)
theorem yr52_6 : block (angChecks 52 a52 b52) 204 34 = true := angBlock_to_block 52 a52 b52 204 34 (by decide +kernel)
theorem yr52_7 : block (angChecks 52 a52 b52) 238 34 = true := angBlock_to_block 52 a52 b52 238 34 (by decide +kernel)
theorem yr52_8 : block (angChecks 52 a52 b52) 272 34 = true := angBlock_to_block 52 a52 b52 272 34 (by decide +kernel)
theorem yr52_9 : block (angChecks 52 a52 b52) 306 34 = true := angBlock_to_block 52 a52 b52 306 34 (by decide +kernel)
theorem yr52_10 : block (angChecks 52 a52 b52) 340 34 = true := angBlock_to_block 52 a52 b52 340 34 (by decide +kernel)
theorem yr52_11 : block (angChecks 52 a52 b52) 374 34 = true := angBlock_to_block 52 a52 b52 374 34 (by decide +kernel)
theorem yr52_12 : block (angChecks 52 a52 b52) 408 34 = true := angBlock_to_block 52 a52 b52 408 34 (by decide +kernel)
theorem yr52_13 : block (angChecks 52 a52 b52) 442 34 = true := angBlock_to_block 52 a52 b52 442 34 (by decide +kernel)
theorem yr52_14 : block (angChecks 52 a52 b52) 476 34 = true := angBlock_to_block 52 a52 b52 476 34 (by decide +kernel)
theorem yr52_15 : block (angChecks 52 a52 b52) 510 34 = true := angBlock_to_block 52 a52 b52 510 34 (by decide +kernel)
theorem yr52_16 : block (angChecks 52 a52 b52) 544 34 = true := angBlock_to_block 52 a52 b52 544 34 (by decide +kernel)
theorem yr52_17 : block (angChecks 52 a52 b52) 578 34 = true := angBlock_to_block 52 a52 b52 578 34 (by decide +kernel)
theorem yr52_18 : block (angChecks 52 a52 b52) 612 34 = true := angBlock_to_block 52 a52 b52 612 34 (by decide +kernel)
theorem yr52_19 : block (angChecks 52 a52 b52) 646 34 = true := angBlock_to_block 52 a52 b52 646 34 (by decide +kernel)
theorem yr52_20 : block (angChecks 52 a52 b52) 680 34 = true := angBlock_to_block 52 a52 b52 680 34 (by decide +kernel)
theorem yr52_21 : block (angChecks 52 a52 b52) 714 34 = true := angBlock_to_block 52 a52 b52 714 34 (by decide +kernel)
theorem yr52_22 : block (angChecks 52 a52 b52) 748 34 = true := angBlock_to_block 52 a52 b52 748 34 (by decide +kernel)
theorem yr52_23 : block (angChecks 52 a52 b52) 782 34 = true := angBlock_to_block 52 a52 b52 782 34 (by decide +kernel)
theorem yr52_24 : block (angChecks 52 a52 b52) 816 34 = true := angBlock_to_block 52 a52 b52 816 34 (by decide +kernel)
theorem yr52_25 : block (angChecks 52 a52 b52) 850 34 = true := angBlock_to_block 52 a52 b52 850 34 (by decide +kernel)
theorem yr52_26 : block (angChecks 52 a52 b52) 884 34 = true := angBlock_to_block 52 a52 b52 884 34 (by decide +kernel)
theorem yr52_27 : block (angChecks 52 a52 b52) 918 34 = true := angBlock_to_block 52 a52 b52 918 34 (by decide +kernel)
theorem yr52_28 : block (angChecks 52 a52 b52) 952 34 = true := angBlock_to_block 52 a52 b52 952 34 (by decide +kernel)
theorem yr52_29 : block (angChecks 52 a52 b52) 986 34 = true := angBlock_to_block 52 a52 b52 986 34 (by decide +kernel)
theorem yr52_30 : block (angChecks 52 a52 b52) 1020 6 = true := angBlock_to_block 52 a52 b52 1020 6 (by decide +kernel)
theorem yr52 : angularOK (ycell 52) (read a52) (read b52) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr52_0 yr52_1 rfl rfl) yr52_2 rfl rfl) yr52_3 rfl rfl) yr52_4 rfl rfl) yr52_5 rfl rfl) yr52_6 rfl rfl) yr52_7 rfl rfl) yr52_8 rfl rfl) yr52_9 rfl rfl) yr52_10 rfl rfl) yr52_11 rfl rfl) yr52_12 rfl rfl) yr52_13 rfl rfl) yr52_14 rfl rfl) yr52_15 rfl rfl) yr52_16 rfl rfl) yr52_17 rfl rfl) yr52_18 rfl rfl) yr52_19 rfl rfl) yr52_20 rfl rfl) yr52_21 rfl rfl) yr52_22 rfl rfl) yr52_23 rfl rfl) yr52_24 rfl rfl) yr52_25 rfl rfl) yr52_26 rfl rfl) yr52_27 rfl rfl) yr52_28 rfl rfl) yr52_29 rfl rfl) yr52_30 rfl rfl) (by decide +kernel)

def yv52 : PackedRows := yPacked 52
theorem yt52_0 : block (taylorOK (read b52) yv52) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 0 65 (by decide +kernel)
theorem yt52_1 : block (taylorOK (read b52) yv52) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 65 65 (by decide +kernel)
theorem yt52_2 : block (taylorOK (read b52) yv52) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 130 65 (by decide +kernel)
theorem yt52_3 : block (taylorOK (read b52) yv52) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 195 65 (by decide +kernel)
theorem yt52_4 : block (taylorOK (read b52) yv52) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 260 65 (by decide +kernel)
theorem yt52_5 : block (taylorOK (read b52) yv52) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 325 65 (by decide +kernel)
theorem yt52_6 : block (taylorOK (read b52) yv52) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 390 65 (by decide +kernel)
theorem yt52_7 : block (taylorOK (read b52) yv52) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 455 65 (by decide +kernel)
theorem yt52_8 : block (taylorOK (read b52) yv52) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 520 65 (by decide +kernel)
theorem yt52_9 : block (taylorOK (read b52) yv52) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 585 65 (by decide +kernel)
theorem yt52_10 : block (taylorOK (read b52) yv52) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 650 65 (by decide +kernel)
theorem yt52_11 : block (taylorOK (read b52) yv52) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 715 65 (by decide +kernel)
theorem yt52_12 : block (taylorOK (read b52) yv52) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 780 65 (by decide +kernel)
theorem yt52_13 : block (taylorOK (read b52) yv52) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 845 65 (by decide +kernel)
theorem yt52_14 : block (taylorOK (read b52) yv52) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 910 65 (by decide +kernel)
theorem yt52_15 : block (taylorOK (read b52) yv52) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b52 yv52 975 51 (by decide +kernel)
theorem yt52 : every (taylorOK (read b52) yv52) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt52_0 yt52_1 rfl rfl) yt52_2 rfl rfl) yt52_3 rfl rfl) yt52_4 rfl rfl) yt52_5 rfl rfl) yt52_6 rfl rfl) yt52_7 rfl rfl) yt52_8 rfl rfl) yt52_9 rfl rfl) yt52_10 rfl rfl) yt52_11 rfl rfl) yt52_12 rfl rfl) yt52_13 rfl rfl) yt52_14 rfl rfl) yt52_15 rfl rfl)
theorem yc52_0 : block (columnOK true (flip 52) yv52 ws angular52) 0 1 = true := by decide +kernel
theorem yc52_1 : block (columnOK true (flip 52) yv52 ws angular52) 1 1 = true := by decide +kernel
theorem yc52_2 : block (columnOK true (flip 52) yv52 ws angular52) 2 1 = true := by decide +kernel
theorem yc52_3 : block (columnOK true (flip 52) yv52 ws angular52) 3 1 = true := by decide +kernel
theorem yc52_4 : block (columnOK true (flip 52) yv52 ws angular52) 4 1 = true := by decide +kernel
theorem yc52_5 : block (columnOK true (flip 52) yv52 ws angular52) 5 1 = true := by decide +kernel
theorem yc52_6 : block (columnOK true (flip 52) yv52 ws angular52) 6 1 = true := by decide +kernel
theorem yc52_7 : block (columnOK true (flip 52) yv52 ws angular52) 7 1 = true := by decide +kernel
theorem yc52_8 : block (columnOK true (flip 52) yv52 ws angular52) 8 1 = true := by decide +kernel
theorem yc52_9 : block (columnOK true (flip 52) yv52 ws angular52) 9 1 = true := by decide +kernel
theorem yc52_10 : block (columnOK true (flip 52) yv52 ws angular52) 10 1 = true := by decide +kernel
theorem yc52_11 : block (columnOK true (flip 52) yv52 ws angular52) 11 1 = true := by decide +kernel
theorem yc52_12 : block (columnOK true (flip 52) yv52 ws angular52) 12 1 = true := by decide +kernel
theorem yc52_13 : block (columnOK true (flip 52) yv52 ws angular52) 13 1 = true := by decide +kernel
theorem yc52_14 : block (columnOK true (flip 52) yv52 ws angular52) 14 1 = true := by decide +kernel
theorem yc52_15 : block (columnOK true (flip 52) yv52 ws angular52) 15 1 = true := by decide +kernel
theorem yc52_16 : block (columnOK true (flip 52) yv52 ws angular52) 16 1 = true := by decide +kernel
theorem yc52_17 : block (columnOK true (flip 52) yv52 ws angular52) 17 1 = true := by decide +kernel
theorem yc52_18 : block (columnOK true (flip 52) yv52 ws angular52) 18 1 = true := by decide +kernel
theorem yc52_19 : block (columnOK true (flip 52) yv52 ws angular52) 19 1 = true := by decide +kernel
theorem yc52_20 : block (columnOK true (flip 52) yv52 ws angular52) 20 1 = true := by decide +kernel
theorem yc52_21 : block (columnOK true (flip 52) yv52 ws angular52) 21 1 = true := by decide +kernel
theorem yc52_22 : block (columnOK true (flip 52) yv52 ws angular52) 22 1 = true := by decide +kernel
theorem yc52_23 : block (columnOK true (flip 52) yv52 ws angular52) 23 1 = true := by decide +kernel
theorem yc52_24 : block (columnOK true (flip 52) yv52 ws angular52) 24 1 = true := by decide +kernel
theorem yc52_25 : block (columnOK true (flip 52) yv52 ws angular52) 25 1 = true := by decide +kernel
theorem yc52_26 : block (columnOK true (flip 52) yv52 ws angular52) 26 1 = true := by decide +kernel
theorem yc52_27 : block (columnOK true (flip 52) yv52 ws angular52) 27 1 = true := by decide +kernel
theorem yc52_28 : block (columnOK true (flip 52) yv52 ws angular52) 28 1 = true := by decide +kernel
theorem yc52_29 : block (columnOK true (flip 52) yv52 ws angular52) 29 1 = true := by decide +kernel
theorem yc52_30 : block (columnOK true (flip 52) yv52 ws angular52) 30 1 = true := by decide +kernel
theorem yc52_31 : block (columnOK true (flip 52) yv52 ws angular52) 31 1 = true := by decide +kernel
theorem yc52_32 : block (columnOK true (flip 52) yv52 ws angular52) 32 1 = true := by decide +kernel
theorem yc52_33 : block (columnOK true (flip 52) yv52 ws angular52) 33 1 = true := by decide +kernel
theorem yc52_34 : block (columnOK true (flip 52) yv52 ws angular52) 34 1 = true := by decide +kernel
theorem yc52_35 : block (columnOK true (flip 52) yv52 ws angular52) 35 1 = true := by decide +kernel
theorem yc52_36 : block (columnOK true (flip 52) yv52 ws angular52) 36 1 = true := by decide +kernel
theorem yc52_37 : block (columnOK true (flip 52) yv52 ws angular52) 37 1 = true := by decide +kernel
theorem yc52_38 : block (columnOK true (flip 52) yv52 ws angular52) 38 1 = true := by decide +kernel
theorem yc52_39 : block (columnOK true (flip 52) yv52 ws angular52) 39 1 = true := by decide +kernel
theorem yc52_40 : block (columnOK true (flip 52) yv52 ws angular52) 40 1 = true := by decide +kernel
theorem yc52_41 : block (columnOK true (flip 52) yv52 ws angular52) 41 1 = true := by decide +kernel
theorem yc52_42 : block (columnOK true (flip 52) yv52 ws angular52) 42 1 = true := by decide +kernel
theorem yc52_43 : block (columnOK true (flip 52) yv52 ws angular52) 43 1 = true := by decide +kernel
theorem yc52_44 : block (columnOK true (flip 52) yv52 ws angular52) 44 1 = true := by decide +kernel
theorem yc52_45 : block (columnOK true (flip 52) yv52 ws angular52) 45 1 = true := by decide +kernel
theorem yc52_46 : block (columnOK true (flip 52) yv52 ws angular52) 46 1 = true := by decide +kernel
theorem yc52_47 : block (columnOK true (flip 52) yv52 ws angular52) 47 1 = true := by decide +kernel
theorem yc52_48 : block (columnOK true (flip 52) yv52 ws angular52) 48 1 = true := by decide +kernel
theorem yc52_49 : block (columnOK true (flip 52) yv52 ws angular52) 49 1 = true := by decide +kernel
theorem yc52_50 : block (columnOK true (flip 52) yv52 ws angular52) 50 1 = true := by decide +kernel
theorem yc52_51 : block (columnOK true (flip 52) yv52 ws angular52) 51 1 = true := by decide +kernel
theorem yc52_52 : block (columnOK true (flip 52) yv52 ws angular52) 52 1 = true := by decide +kernel
theorem yc52_53 : block (columnOK true (flip 52) yv52 ws angular52) 53 1 = true := by decide +kernel
theorem yc52_54 : block (columnOK true (flip 52) yv52 ws angular52) 54 1 = true := by decide +kernel
theorem yc52_55 : block (columnOK true (flip 52) yv52 ws angular52) 55 1 = true := by decide +kernel
theorem yc52_56 : block (columnOK true (flip 52) yv52 ws angular52) 56 1 = true := by decide +kernel
theorem yc52_57 : block (columnOK true (flip 52) yv52 ws angular52) 57 1 = true := by decide +kernel
theorem yc52_58 : block (columnOK true (flip 52) yv52 ws angular52) 58 1 = true := by decide +kernel
theorem yc52_59 : block (columnOK true (flip 52) yv52 ws angular52) 59 1 = true := by decide +kernel
theorem yc52_60 : block (columnOK true (flip 52) yv52 ws angular52) 60 1 = true := by decide +kernel
theorem yc52 : every (columnOK true (flip 52) yv52 ws angular52) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc52_0 yc52_1 rfl rfl) yc52_2 rfl rfl) yc52_3 rfl rfl) yc52_4 rfl rfl) yc52_5 rfl rfl) yc52_6 rfl rfl) yc52_7 rfl rfl) yc52_8 rfl rfl) yc52_9 rfl rfl) yc52_10 rfl rfl) yc52_11 rfl rfl) yc52_12 rfl rfl) yc52_13 rfl rfl) yc52_14 rfl rfl) yc52_15 rfl rfl) yc52_16 rfl rfl) yc52_17 rfl rfl) yc52_18 rfl rfl) yc52_19 rfl rfl) yc52_20 rfl rfl) yc52_21 rfl rfl) yc52_22 rfl rfl) yc52_23 rfl rfl) yc52_24 rfl rfl) yc52_25 rfl rfl) yc52_26 rfl rfl) yc52_27 rfl rfl) yc52_28 rfl rfl) yc52_29 rfl rfl) yc52_30 rfl rfl) yc52_31 rfl rfl) yc52_32 rfl rfl) yc52_33 rfl rfl) yc52_34 rfl rfl) yc52_35 rfl rfl) yc52_36 rfl rfl) yc52_37 rfl rfl) yc52_38 rfl rfl) yc52_39 rfl rfl) yc52_40 rfl rfl) yc52_41 rfl rfl) yc52_42 rfl rfl) yc52_43 rfl rfl) yc52_44 rfl rfl) yc52_45 rfl rfl) yc52_46 rfl rfl) yc52_47 rfl rfl) yc52_48 rfl rfl) yc52_49 rfl rfl) yc52_50 rfl rfl) yc52_51 rfl rfl) yc52_52 rfl rfl) yc52_53 rfl rfl) yc52_54 rfl rfl) yc52_55 rfl rfl) yc52_56 rfl rfl) yc52_57 rfl rfl) yc52_58 rfl rfl) yc52_59 rfl rfl) yc52_60 rfl rfl)
theorem yl52 : link 1026 true (flip 52) (read b52) yv52 ws angular52 = true :=
  linkFull yt52 yc52 (by decide +kernel)
theorem mid52 : intermediateOK angular52 = true := by decide +kernel
theorem yc149_0 : block (columnOK true (flip 149) yv52 ws angular149) 0 1 = true := by decide +kernel
theorem yc149_1 : block (columnOK true (flip 149) yv52 ws angular149) 1 1 = true := by decide +kernel
theorem yc149_2 : block (columnOK true (flip 149) yv52 ws angular149) 2 1 = true := by decide +kernel
theorem yc149_3 : block (columnOK true (flip 149) yv52 ws angular149) 3 1 = true := by decide +kernel
theorem yc149_4 : block (columnOK true (flip 149) yv52 ws angular149) 4 1 = true := by decide +kernel
theorem yc149_5 : block (columnOK true (flip 149) yv52 ws angular149) 5 1 = true := by decide +kernel
theorem yc149_6 : block (columnOK true (flip 149) yv52 ws angular149) 6 1 = true := by decide +kernel
theorem yc149_7 : block (columnOK true (flip 149) yv52 ws angular149) 7 1 = true := by decide +kernel
theorem yc149_8 : block (columnOK true (flip 149) yv52 ws angular149) 8 1 = true := by decide +kernel
theorem yc149_9 : block (columnOK true (flip 149) yv52 ws angular149) 9 1 = true := by decide +kernel
theorem yc149_10 : block (columnOK true (flip 149) yv52 ws angular149) 10 1 = true := by decide +kernel
theorem yc149_11 : block (columnOK true (flip 149) yv52 ws angular149) 11 1 = true := by decide +kernel
theorem yc149_12 : block (columnOK true (flip 149) yv52 ws angular149) 12 1 = true := by decide +kernel
theorem yc149_13 : block (columnOK true (flip 149) yv52 ws angular149) 13 1 = true := by decide +kernel
theorem yc149_14 : block (columnOK true (flip 149) yv52 ws angular149) 14 1 = true := by decide +kernel
theorem yc149_15 : block (columnOK true (flip 149) yv52 ws angular149) 15 1 = true := by decide +kernel
theorem yc149_16 : block (columnOK true (flip 149) yv52 ws angular149) 16 1 = true := by decide +kernel
theorem yc149_17 : block (columnOK true (flip 149) yv52 ws angular149) 17 1 = true := by decide +kernel
theorem yc149_18 : block (columnOK true (flip 149) yv52 ws angular149) 18 1 = true := by decide +kernel
theorem yc149_19 : block (columnOK true (flip 149) yv52 ws angular149) 19 1 = true := by decide +kernel
theorem yc149_20 : block (columnOK true (flip 149) yv52 ws angular149) 20 1 = true := by decide +kernel
theorem yc149_21 : block (columnOK true (flip 149) yv52 ws angular149) 21 1 = true := by decide +kernel
theorem yc149_22 : block (columnOK true (flip 149) yv52 ws angular149) 22 1 = true := by decide +kernel
theorem yc149_23 : block (columnOK true (flip 149) yv52 ws angular149) 23 1 = true := by decide +kernel
theorem yc149_24 : block (columnOK true (flip 149) yv52 ws angular149) 24 1 = true := by decide +kernel
theorem yc149_25 : block (columnOK true (flip 149) yv52 ws angular149) 25 1 = true := by decide +kernel
theorem yc149_26 : block (columnOK true (flip 149) yv52 ws angular149) 26 1 = true := by decide +kernel
theorem yc149_27 : block (columnOK true (flip 149) yv52 ws angular149) 27 1 = true := by decide +kernel
theorem yc149_28 : block (columnOK true (flip 149) yv52 ws angular149) 28 1 = true := by decide +kernel
theorem yc149_29 : block (columnOK true (flip 149) yv52 ws angular149) 29 1 = true := by decide +kernel
theorem yc149_30 : block (columnOK true (flip 149) yv52 ws angular149) 30 1 = true := by decide +kernel
theorem yc149_31 : block (columnOK true (flip 149) yv52 ws angular149) 31 1 = true := by decide +kernel
theorem yc149_32 : block (columnOK true (flip 149) yv52 ws angular149) 32 1 = true := by decide +kernel
theorem yc149_33 : block (columnOK true (flip 149) yv52 ws angular149) 33 1 = true := by decide +kernel
theorem yc149_34 : block (columnOK true (flip 149) yv52 ws angular149) 34 1 = true := by decide +kernel
theorem yc149_35 : block (columnOK true (flip 149) yv52 ws angular149) 35 1 = true := by decide +kernel
theorem yc149_36 : block (columnOK true (flip 149) yv52 ws angular149) 36 1 = true := by decide +kernel
theorem yc149_37 : block (columnOK true (flip 149) yv52 ws angular149) 37 1 = true := by decide +kernel
theorem yc149_38 : block (columnOK true (flip 149) yv52 ws angular149) 38 1 = true := by decide +kernel
theorem yc149_39 : block (columnOK true (flip 149) yv52 ws angular149) 39 1 = true := by decide +kernel
theorem yc149_40 : block (columnOK true (flip 149) yv52 ws angular149) 40 1 = true := by decide +kernel
theorem yc149_41 : block (columnOK true (flip 149) yv52 ws angular149) 41 1 = true := by decide +kernel
theorem yc149_42 : block (columnOK true (flip 149) yv52 ws angular149) 42 1 = true := by decide +kernel
theorem yc149_43 : block (columnOK true (flip 149) yv52 ws angular149) 43 1 = true := by decide +kernel
theorem yc149_44 : block (columnOK true (flip 149) yv52 ws angular149) 44 1 = true := by decide +kernel
theorem yc149_45 : block (columnOK true (flip 149) yv52 ws angular149) 45 1 = true := by decide +kernel
theorem yc149_46 : block (columnOK true (flip 149) yv52 ws angular149) 46 1 = true := by decide +kernel
theorem yc149_47 : block (columnOK true (flip 149) yv52 ws angular149) 47 1 = true := by decide +kernel
theorem yc149_48 : block (columnOK true (flip 149) yv52 ws angular149) 48 1 = true := by decide +kernel
theorem yc149_49 : block (columnOK true (flip 149) yv52 ws angular149) 49 1 = true := by decide +kernel
theorem yc149_50 : block (columnOK true (flip 149) yv52 ws angular149) 50 1 = true := by decide +kernel
theorem yc149_51 : block (columnOK true (flip 149) yv52 ws angular149) 51 1 = true := by decide +kernel
theorem yc149_52 : block (columnOK true (flip 149) yv52 ws angular149) 52 1 = true := by decide +kernel
theorem yc149_53 : block (columnOK true (flip 149) yv52 ws angular149) 53 1 = true := by decide +kernel
theorem yc149_54 : block (columnOK true (flip 149) yv52 ws angular149) 54 1 = true := by decide +kernel
theorem yc149_55 : block (columnOK true (flip 149) yv52 ws angular149) 55 1 = true := by decide +kernel
theorem yc149_56 : block (columnOK true (flip 149) yv52 ws angular149) 56 1 = true := by decide +kernel
theorem yc149_57 : block (columnOK true (flip 149) yv52 ws angular149) 57 1 = true := by decide +kernel
theorem yc149_58 : block (columnOK true (flip 149) yv52 ws angular149) 58 1 = true := by decide +kernel
theorem yc149_59 : block (columnOK true (flip 149) yv52 ws angular149) 59 1 = true := by decide +kernel
theorem yc149_60 : block (columnOK true (flip 149) yv52 ws angular149) 60 1 = true := by decide +kernel
theorem yc149 : every (columnOK true (flip 149) yv52 ws angular149) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc149_0 yc149_1 rfl rfl) yc149_2 rfl rfl) yc149_3 rfl rfl) yc149_4 rfl rfl) yc149_5 rfl rfl) yc149_6 rfl rfl) yc149_7 rfl rfl) yc149_8 rfl rfl) yc149_9 rfl rfl) yc149_10 rfl rfl) yc149_11 rfl rfl) yc149_12 rfl rfl) yc149_13 rfl rfl) yc149_14 rfl rfl) yc149_15 rfl rfl) yc149_16 rfl rfl) yc149_17 rfl rfl) yc149_18 rfl rfl) yc149_19 rfl rfl) yc149_20 rfl rfl) yc149_21 rfl rfl) yc149_22 rfl rfl) yc149_23 rfl rfl) yc149_24 rfl rfl) yc149_25 rfl rfl) yc149_26 rfl rfl) yc149_27 rfl rfl) yc149_28 rfl rfl) yc149_29 rfl rfl) yc149_30 rfl rfl) yc149_31 rfl rfl) yc149_32 rfl rfl) yc149_33 rfl rfl) yc149_34 rfl rfl) yc149_35 rfl rfl) yc149_36 rfl rfl) yc149_37 rfl rfl) yc149_38 rfl rfl) yc149_39 rfl rfl) yc149_40 rfl rfl) yc149_41 rfl rfl) yc149_42 rfl rfl) yc149_43 rfl rfl) yc149_44 rfl rfl) yc149_45 rfl rfl) yc149_46 rfl rfl) yc149_47 rfl rfl) yc149_48 rfl rfl) yc149_49 rfl rfl) yc149_50 rfl rfl) yc149_51 rfl rfl) yc149_52 rfl rfl) yc149_53 rfl rfl) yc149_54 rfl rfl) yc149_55 rfl rfl) yc149_56 rfl rfl) yc149_57 rfl rfl) yc149_58 rfl rfl) yc149_59 rfl rfl) yc149_60 rfl rfl)
theorem yl149 : link 1026 true (flip 149) (read b52) yv52 ws angular149 = true :=
  linkFull yt52 yc149 (by decide +kernel)
theorem mid149 : intermediateOK angular149 = true := by decide +kernel
