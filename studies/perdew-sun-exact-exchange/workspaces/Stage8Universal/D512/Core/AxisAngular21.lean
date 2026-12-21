import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a21 : Data := yReal 21
def b21 : Data := yImag 21
theorem yr21_0 : block (angChecks 21 a21 b21) 0 34 = true := angBlock_to_block 21 a21 b21 0 34 (by decide +kernel)
theorem yr21_1 : block (angChecks 21 a21 b21) 34 34 = true := angBlock_to_block 21 a21 b21 34 34 (by decide +kernel)
theorem yr21_2 : block (angChecks 21 a21 b21) 68 34 = true := angBlock_to_block 21 a21 b21 68 34 (by decide +kernel)
theorem yr21_3 : block (angChecks 21 a21 b21) 102 34 = true := angBlock_to_block 21 a21 b21 102 34 (by decide +kernel)
theorem yr21_4 : block (angChecks 21 a21 b21) 136 34 = true := angBlock_to_block 21 a21 b21 136 34 (by decide +kernel)
theorem yr21_5 : block (angChecks 21 a21 b21) 170 34 = true := angBlock_to_block 21 a21 b21 170 34 (by decide +kernel)
theorem yr21_6 : block (angChecks 21 a21 b21) 204 34 = true := angBlock_to_block 21 a21 b21 204 34 (by decide +kernel)
theorem yr21_7 : block (angChecks 21 a21 b21) 238 34 = true := angBlock_to_block 21 a21 b21 238 34 (by decide +kernel)
theorem yr21_8 : block (angChecks 21 a21 b21) 272 34 = true := angBlock_to_block 21 a21 b21 272 34 (by decide +kernel)
theorem yr21_9 : block (angChecks 21 a21 b21) 306 34 = true := angBlock_to_block 21 a21 b21 306 34 (by decide +kernel)
theorem yr21_10 : block (angChecks 21 a21 b21) 340 34 = true := angBlock_to_block 21 a21 b21 340 34 (by decide +kernel)
theorem yr21_11 : block (angChecks 21 a21 b21) 374 34 = true := angBlock_to_block 21 a21 b21 374 34 (by decide +kernel)
theorem yr21_12 : block (angChecks 21 a21 b21) 408 34 = true := angBlock_to_block 21 a21 b21 408 34 (by decide +kernel)
theorem yr21_13 : block (angChecks 21 a21 b21) 442 34 = true := angBlock_to_block 21 a21 b21 442 34 (by decide +kernel)
theorem yr21_14 : block (angChecks 21 a21 b21) 476 34 = true := angBlock_to_block 21 a21 b21 476 34 (by decide +kernel)
theorem yr21_15 : block (angChecks 21 a21 b21) 510 34 = true := angBlock_to_block 21 a21 b21 510 34 (by decide +kernel)
theorem yr21_16 : block (angChecks 21 a21 b21) 544 34 = true := angBlock_to_block 21 a21 b21 544 34 (by decide +kernel)
theorem yr21_17 : block (angChecks 21 a21 b21) 578 34 = true := angBlock_to_block 21 a21 b21 578 34 (by decide +kernel)
theorem yr21_18 : block (angChecks 21 a21 b21) 612 34 = true := angBlock_to_block 21 a21 b21 612 34 (by decide +kernel)
theorem yr21_19 : block (angChecks 21 a21 b21) 646 34 = true := angBlock_to_block 21 a21 b21 646 34 (by decide +kernel)
theorem yr21_20 : block (angChecks 21 a21 b21) 680 34 = true := angBlock_to_block 21 a21 b21 680 34 (by decide +kernel)
theorem yr21_21 : block (angChecks 21 a21 b21) 714 34 = true := angBlock_to_block 21 a21 b21 714 34 (by decide +kernel)
theorem yr21_22 : block (angChecks 21 a21 b21) 748 34 = true := angBlock_to_block 21 a21 b21 748 34 (by decide +kernel)
theorem yr21_23 : block (angChecks 21 a21 b21) 782 34 = true := angBlock_to_block 21 a21 b21 782 34 (by decide +kernel)
theorem yr21_24 : block (angChecks 21 a21 b21) 816 34 = true := angBlock_to_block 21 a21 b21 816 34 (by decide +kernel)
theorem yr21_25 : block (angChecks 21 a21 b21) 850 34 = true := angBlock_to_block 21 a21 b21 850 34 (by decide +kernel)
theorem yr21_26 : block (angChecks 21 a21 b21) 884 34 = true := angBlock_to_block 21 a21 b21 884 34 (by decide +kernel)
theorem yr21_27 : block (angChecks 21 a21 b21) 918 34 = true := angBlock_to_block 21 a21 b21 918 34 (by decide +kernel)
theorem yr21_28 : block (angChecks 21 a21 b21) 952 34 = true := angBlock_to_block 21 a21 b21 952 34 (by decide +kernel)
theorem yr21_29 : block (angChecks 21 a21 b21) 986 34 = true := angBlock_to_block 21 a21 b21 986 34 (by decide +kernel)
theorem yr21_30 : block (angChecks 21 a21 b21) 1020 6 = true := angBlock_to_block 21 a21 b21 1020 6 (by decide +kernel)
theorem yr21 : angularOK (ycell 21) (read a21) (read b21) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr21_0 yr21_1 rfl rfl) yr21_2 rfl rfl) yr21_3 rfl rfl) yr21_4 rfl rfl) yr21_5 rfl rfl) yr21_6 rfl rfl) yr21_7 rfl rfl) yr21_8 rfl rfl) yr21_9 rfl rfl) yr21_10 rfl rfl) yr21_11 rfl rfl) yr21_12 rfl rfl) yr21_13 rfl rfl) yr21_14 rfl rfl) yr21_15 rfl rfl) yr21_16 rfl rfl) yr21_17 rfl rfl) yr21_18 rfl rfl) yr21_19 rfl rfl) yr21_20 rfl rfl) yr21_21 rfl rfl) yr21_22 rfl rfl) yr21_23 rfl rfl) yr21_24 rfl rfl) yr21_25 rfl rfl) yr21_26 rfl rfl) yr21_27 rfl rfl) yr21_28 rfl rfl) yr21_29 rfl rfl) yr21_30 rfl rfl) (by decide +kernel)

def yv21 : PackedRows := yPacked 21
theorem yt21_0 : block (taylorOK (read b21) yv21) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 0 65 (by decide +kernel)
theorem yt21_1 : block (taylorOK (read b21) yv21) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 65 65 (by decide +kernel)
theorem yt21_2 : block (taylorOK (read b21) yv21) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 130 65 (by decide +kernel)
theorem yt21_3 : block (taylorOK (read b21) yv21) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 195 65 (by decide +kernel)
theorem yt21_4 : block (taylorOK (read b21) yv21) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 260 65 (by decide +kernel)
theorem yt21_5 : block (taylorOK (read b21) yv21) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 325 65 (by decide +kernel)
theorem yt21_6 : block (taylorOK (read b21) yv21) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 390 65 (by decide +kernel)
theorem yt21_7 : block (taylorOK (read b21) yv21) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 455 65 (by decide +kernel)
theorem yt21_8 : block (taylorOK (read b21) yv21) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 520 65 (by decide +kernel)
theorem yt21_9 : block (taylorOK (read b21) yv21) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 585 65 (by decide +kernel)
theorem yt21_10 : block (taylorOK (read b21) yv21) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 650 65 (by decide +kernel)
theorem yt21_11 : block (taylorOK (read b21) yv21) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 715 65 (by decide +kernel)
theorem yt21_12 : block (taylorOK (read b21) yv21) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 780 65 (by decide +kernel)
theorem yt21_13 : block (taylorOK (read b21) yv21) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 845 65 (by decide +kernel)
theorem yt21_14 : block (taylorOK (read b21) yv21) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 910 65 (by decide +kernel)
theorem yt21_15 : block (taylorOK (read b21) yv21) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b21 yv21 975 51 (by decide +kernel)
theorem yt21 : every (taylorOK (read b21) yv21) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt21_0 yt21_1 rfl rfl) yt21_2 rfl rfl) yt21_3 rfl rfl) yt21_4 rfl rfl) yt21_5 rfl rfl) yt21_6 rfl rfl) yt21_7 rfl rfl) yt21_8 rfl rfl) yt21_9 rfl rfl) yt21_10 rfl rfl) yt21_11 rfl rfl) yt21_12 rfl rfl) yt21_13 rfl rfl) yt21_14 rfl rfl) yt21_15 rfl rfl)
theorem yc21_0 : block (columnOK true (flip 21) yv21 ws angular21) 0 1 = true := by decide +kernel
theorem yc21_1 : block (columnOK true (flip 21) yv21 ws angular21) 1 1 = true := by decide +kernel
theorem yc21_2 : block (columnOK true (flip 21) yv21 ws angular21) 2 1 = true := by decide +kernel
theorem yc21_3 : block (columnOK true (flip 21) yv21 ws angular21) 3 1 = true := by decide +kernel
theorem yc21_4 : block (columnOK true (flip 21) yv21 ws angular21) 4 1 = true := by decide +kernel
theorem yc21_5 : block (columnOK true (flip 21) yv21 ws angular21) 5 1 = true := by decide +kernel
theorem yc21_6 : block (columnOK true (flip 21) yv21 ws angular21) 6 1 = true := by decide +kernel
theorem yc21_7 : block (columnOK true (flip 21) yv21 ws angular21) 7 1 = true := by decide +kernel
theorem yc21_8 : block (columnOK true (flip 21) yv21 ws angular21) 8 1 = true := by decide +kernel
theorem yc21_9 : block (columnOK true (flip 21) yv21 ws angular21) 9 1 = true := by decide +kernel
theorem yc21_10 : block (columnOK true (flip 21) yv21 ws angular21) 10 1 = true := by decide +kernel
theorem yc21_11 : block (columnOK true (flip 21) yv21 ws angular21) 11 1 = true := by decide +kernel
theorem yc21_12 : block (columnOK true (flip 21) yv21 ws angular21) 12 1 = true := by decide +kernel
theorem yc21_13 : block (columnOK true (flip 21) yv21 ws angular21) 13 1 = true := by decide +kernel
theorem yc21_14 : block (columnOK true (flip 21) yv21 ws angular21) 14 1 = true := by decide +kernel
theorem yc21_15 : block (columnOK true (flip 21) yv21 ws angular21) 15 1 = true := by decide +kernel
theorem yc21_16 : block (columnOK true (flip 21) yv21 ws angular21) 16 1 = true := by decide +kernel
theorem yc21_17 : block (columnOK true (flip 21) yv21 ws angular21) 17 1 = true := by decide +kernel
theorem yc21_18 : block (columnOK true (flip 21) yv21 ws angular21) 18 1 = true := by decide +kernel
theorem yc21_19 : block (columnOK true (flip 21) yv21 ws angular21) 19 1 = true := by decide +kernel
theorem yc21_20 : block (columnOK true (flip 21) yv21 ws angular21) 20 1 = true := by decide +kernel
theorem yc21_21 : block (columnOK true (flip 21) yv21 ws angular21) 21 1 = true := by decide +kernel
theorem yc21_22 : block (columnOK true (flip 21) yv21 ws angular21) 22 1 = true := by decide +kernel
theorem yc21_23 : block (columnOK true (flip 21) yv21 ws angular21) 23 1 = true := by decide +kernel
theorem yc21_24 : block (columnOK true (flip 21) yv21 ws angular21) 24 1 = true := by decide +kernel
theorem yc21_25 : block (columnOK true (flip 21) yv21 ws angular21) 25 1 = true := by decide +kernel
theorem yc21_26 : block (columnOK true (flip 21) yv21 ws angular21) 26 1 = true := by decide +kernel
theorem yc21_27 : block (columnOK true (flip 21) yv21 ws angular21) 27 1 = true := by decide +kernel
theorem yc21_28 : block (columnOK true (flip 21) yv21 ws angular21) 28 1 = true := by decide +kernel
theorem yc21_29 : block (columnOK true (flip 21) yv21 ws angular21) 29 1 = true := by decide +kernel
theorem yc21_30 : block (columnOK true (flip 21) yv21 ws angular21) 30 1 = true := by decide +kernel
theorem yc21_31 : block (columnOK true (flip 21) yv21 ws angular21) 31 1 = true := by decide +kernel
theorem yc21_32 : block (columnOK true (flip 21) yv21 ws angular21) 32 1 = true := by decide +kernel
theorem yc21_33 : block (columnOK true (flip 21) yv21 ws angular21) 33 1 = true := by decide +kernel
theorem yc21_34 : block (columnOK true (flip 21) yv21 ws angular21) 34 1 = true := by decide +kernel
theorem yc21_35 : block (columnOK true (flip 21) yv21 ws angular21) 35 1 = true := by decide +kernel
theorem yc21_36 : block (columnOK true (flip 21) yv21 ws angular21) 36 1 = true := by decide +kernel
theorem yc21_37 : block (columnOK true (flip 21) yv21 ws angular21) 37 1 = true := by decide +kernel
theorem yc21_38 : block (columnOK true (flip 21) yv21 ws angular21) 38 1 = true := by decide +kernel
theorem yc21_39 : block (columnOK true (flip 21) yv21 ws angular21) 39 1 = true := by decide +kernel
theorem yc21_40 : block (columnOK true (flip 21) yv21 ws angular21) 40 1 = true := by decide +kernel
theorem yc21_41 : block (columnOK true (flip 21) yv21 ws angular21) 41 1 = true := by decide +kernel
theorem yc21_42 : block (columnOK true (flip 21) yv21 ws angular21) 42 1 = true := by decide +kernel
theorem yc21_43 : block (columnOK true (flip 21) yv21 ws angular21) 43 1 = true := by decide +kernel
theorem yc21_44 : block (columnOK true (flip 21) yv21 ws angular21) 44 1 = true := by decide +kernel
theorem yc21_45 : block (columnOK true (flip 21) yv21 ws angular21) 45 1 = true := by decide +kernel
theorem yc21_46 : block (columnOK true (flip 21) yv21 ws angular21) 46 1 = true := by decide +kernel
theorem yc21_47 : block (columnOK true (flip 21) yv21 ws angular21) 47 1 = true := by decide +kernel
theorem yc21_48 : block (columnOK true (flip 21) yv21 ws angular21) 48 1 = true := by decide +kernel
theorem yc21_49 : block (columnOK true (flip 21) yv21 ws angular21) 49 1 = true := by decide +kernel
theorem yc21_50 : block (columnOK true (flip 21) yv21 ws angular21) 50 1 = true := by decide +kernel
theorem yc21_51 : block (columnOK true (flip 21) yv21 ws angular21) 51 1 = true := by decide +kernel
theorem yc21_52 : block (columnOK true (flip 21) yv21 ws angular21) 52 1 = true := by decide +kernel
theorem yc21_53 : block (columnOK true (flip 21) yv21 ws angular21) 53 1 = true := by decide +kernel
theorem yc21_54 : block (columnOK true (flip 21) yv21 ws angular21) 54 1 = true := by decide +kernel
theorem yc21_55 : block (columnOK true (flip 21) yv21 ws angular21) 55 1 = true := by decide +kernel
theorem yc21_56 : block (columnOK true (flip 21) yv21 ws angular21) 56 1 = true := by decide +kernel
theorem yc21_57 : block (columnOK true (flip 21) yv21 ws angular21) 57 1 = true := by decide +kernel
theorem yc21_58 : block (columnOK true (flip 21) yv21 ws angular21) 58 1 = true := by decide +kernel
theorem yc21_59 : block (columnOK true (flip 21) yv21 ws angular21) 59 1 = true := by decide +kernel
theorem yc21_60 : block (columnOK true (flip 21) yv21 ws angular21) 60 1 = true := by decide +kernel
theorem yc21 : every (columnOK true (flip 21) yv21 ws angular21) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc21_0 yc21_1 rfl rfl) yc21_2 rfl rfl) yc21_3 rfl rfl) yc21_4 rfl rfl) yc21_5 rfl rfl) yc21_6 rfl rfl) yc21_7 rfl rfl) yc21_8 rfl rfl) yc21_9 rfl rfl) yc21_10 rfl rfl) yc21_11 rfl rfl) yc21_12 rfl rfl) yc21_13 rfl rfl) yc21_14 rfl rfl) yc21_15 rfl rfl) yc21_16 rfl rfl) yc21_17 rfl rfl) yc21_18 rfl rfl) yc21_19 rfl rfl) yc21_20 rfl rfl) yc21_21 rfl rfl) yc21_22 rfl rfl) yc21_23 rfl rfl) yc21_24 rfl rfl) yc21_25 rfl rfl) yc21_26 rfl rfl) yc21_27 rfl rfl) yc21_28 rfl rfl) yc21_29 rfl rfl) yc21_30 rfl rfl) yc21_31 rfl rfl) yc21_32 rfl rfl) yc21_33 rfl rfl) yc21_34 rfl rfl) yc21_35 rfl rfl) yc21_36 rfl rfl) yc21_37 rfl rfl) yc21_38 rfl rfl) yc21_39 rfl rfl) yc21_40 rfl rfl) yc21_41 rfl rfl) yc21_42 rfl rfl) yc21_43 rfl rfl) yc21_44 rfl rfl) yc21_45 rfl rfl) yc21_46 rfl rfl) yc21_47 rfl rfl) yc21_48 rfl rfl) yc21_49 rfl rfl) yc21_50 rfl rfl) yc21_51 rfl rfl) yc21_52 rfl rfl) yc21_53 rfl rfl) yc21_54 rfl rfl) yc21_55 rfl rfl) yc21_56 rfl rfl) yc21_57 rfl rfl) yc21_58 rfl rfl) yc21_59 rfl rfl) yc21_60 rfl rfl)
theorem yl21 : link 1026 true (flip 21) (read b21) yv21 ws angular21 = true :=
  linkFull yt21 yc21 (by decide +kernel)
theorem mid21 : intermediateOK angular21 = true := by decide +kernel
theorem yc118_0 : block (columnOK true (flip 118) yv21 ws angular118) 0 1 = true := by decide +kernel
theorem yc118_1 : block (columnOK true (flip 118) yv21 ws angular118) 1 1 = true := by decide +kernel
theorem yc118_2 : block (columnOK true (flip 118) yv21 ws angular118) 2 1 = true := by decide +kernel
theorem yc118_3 : block (columnOK true (flip 118) yv21 ws angular118) 3 1 = true := by decide +kernel
theorem yc118_4 : block (columnOK true (flip 118) yv21 ws angular118) 4 1 = true := by decide +kernel
theorem yc118_5 : block (columnOK true (flip 118) yv21 ws angular118) 5 1 = true := by decide +kernel
theorem yc118_6 : block (columnOK true (flip 118) yv21 ws angular118) 6 1 = true := by decide +kernel
theorem yc118_7 : block (columnOK true (flip 118) yv21 ws angular118) 7 1 = true := by decide +kernel
theorem yc118_8 : block (columnOK true (flip 118) yv21 ws angular118) 8 1 = true := by decide +kernel
theorem yc118_9 : block (columnOK true (flip 118) yv21 ws angular118) 9 1 = true := by decide +kernel
theorem yc118_10 : block (columnOK true (flip 118) yv21 ws angular118) 10 1 = true := by decide +kernel
theorem yc118_11 : block (columnOK true (flip 118) yv21 ws angular118) 11 1 = true := by decide +kernel
theorem yc118_12 : block (columnOK true (flip 118) yv21 ws angular118) 12 1 = true := by decide +kernel
theorem yc118_13 : block (columnOK true (flip 118) yv21 ws angular118) 13 1 = true := by decide +kernel
theorem yc118_14 : block (columnOK true (flip 118) yv21 ws angular118) 14 1 = true := by decide +kernel
theorem yc118_15 : block (columnOK true (flip 118) yv21 ws angular118) 15 1 = true := by decide +kernel
theorem yc118_16 : block (columnOK true (flip 118) yv21 ws angular118) 16 1 = true := by decide +kernel
theorem yc118_17 : block (columnOK true (flip 118) yv21 ws angular118) 17 1 = true := by decide +kernel
theorem yc118_18 : block (columnOK true (flip 118) yv21 ws angular118) 18 1 = true := by decide +kernel
theorem yc118_19 : block (columnOK true (flip 118) yv21 ws angular118) 19 1 = true := by decide +kernel
theorem yc118_20 : block (columnOK true (flip 118) yv21 ws angular118) 20 1 = true := by decide +kernel
theorem yc118_21 : block (columnOK true (flip 118) yv21 ws angular118) 21 1 = true := by decide +kernel
theorem yc118_22 : block (columnOK true (flip 118) yv21 ws angular118) 22 1 = true := by decide +kernel
theorem yc118_23 : block (columnOK true (flip 118) yv21 ws angular118) 23 1 = true := by decide +kernel
theorem yc118_24 : block (columnOK true (flip 118) yv21 ws angular118) 24 1 = true := by decide +kernel
theorem yc118_25 : block (columnOK true (flip 118) yv21 ws angular118) 25 1 = true := by decide +kernel
theorem yc118_26 : block (columnOK true (flip 118) yv21 ws angular118) 26 1 = true := by decide +kernel
theorem yc118_27 : block (columnOK true (flip 118) yv21 ws angular118) 27 1 = true := by decide +kernel
theorem yc118_28 : block (columnOK true (flip 118) yv21 ws angular118) 28 1 = true := by decide +kernel
theorem yc118_29 : block (columnOK true (flip 118) yv21 ws angular118) 29 1 = true := by decide +kernel
theorem yc118_30 : block (columnOK true (flip 118) yv21 ws angular118) 30 1 = true := by decide +kernel
theorem yc118_31 : block (columnOK true (flip 118) yv21 ws angular118) 31 1 = true := by decide +kernel
theorem yc118_32 : block (columnOK true (flip 118) yv21 ws angular118) 32 1 = true := by decide +kernel
theorem yc118_33 : block (columnOK true (flip 118) yv21 ws angular118) 33 1 = true := by decide +kernel
theorem yc118_34 : block (columnOK true (flip 118) yv21 ws angular118) 34 1 = true := by decide +kernel
theorem yc118_35 : block (columnOK true (flip 118) yv21 ws angular118) 35 1 = true := by decide +kernel
theorem yc118_36 : block (columnOK true (flip 118) yv21 ws angular118) 36 1 = true := by decide +kernel
theorem yc118_37 : block (columnOK true (flip 118) yv21 ws angular118) 37 1 = true := by decide +kernel
theorem yc118_38 : block (columnOK true (flip 118) yv21 ws angular118) 38 1 = true := by decide +kernel
theorem yc118_39 : block (columnOK true (flip 118) yv21 ws angular118) 39 1 = true := by decide +kernel
theorem yc118_40 : block (columnOK true (flip 118) yv21 ws angular118) 40 1 = true := by decide +kernel
theorem yc118_41 : block (columnOK true (flip 118) yv21 ws angular118) 41 1 = true := by decide +kernel
theorem yc118_42 : block (columnOK true (flip 118) yv21 ws angular118) 42 1 = true := by decide +kernel
theorem yc118_43 : block (columnOK true (flip 118) yv21 ws angular118) 43 1 = true := by decide +kernel
theorem yc118_44 : block (columnOK true (flip 118) yv21 ws angular118) 44 1 = true := by decide +kernel
theorem yc118_45 : block (columnOK true (flip 118) yv21 ws angular118) 45 1 = true := by decide +kernel
theorem yc118_46 : block (columnOK true (flip 118) yv21 ws angular118) 46 1 = true := by decide +kernel
theorem yc118_47 : block (columnOK true (flip 118) yv21 ws angular118) 47 1 = true := by decide +kernel
theorem yc118_48 : block (columnOK true (flip 118) yv21 ws angular118) 48 1 = true := by decide +kernel
theorem yc118_49 : block (columnOK true (flip 118) yv21 ws angular118) 49 1 = true := by decide +kernel
theorem yc118_50 : block (columnOK true (flip 118) yv21 ws angular118) 50 1 = true := by decide +kernel
theorem yc118_51 : block (columnOK true (flip 118) yv21 ws angular118) 51 1 = true := by decide +kernel
theorem yc118_52 : block (columnOK true (flip 118) yv21 ws angular118) 52 1 = true := by decide +kernel
theorem yc118_53 : block (columnOK true (flip 118) yv21 ws angular118) 53 1 = true := by decide +kernel
theorem yc118_54 : block (columnOK true (flip 118) yv21 ws angular118) 54 1 = true := by decide +kernel
theorem yc118_55 : block (columnOK true (flip 118) yv21 ws angular118) 55 1 = true := by decide +kernel
theorem yc118_56 : block (columnOK true (flip 118) yv21 ws angular118) 56 1 = true := by decide +kernel
theorem yc118_57 : block (columnOK true (flip 118) yv21 ws angular118) 57 1 = true := by decide +kernel
theorem yc118_58 : block (columnOK true (flip 118) yv21 ws angular118) 58 1 = true := by decide +kernel
theorem yc118_59 : block (columnOK true (flip 118) yv21 ws angular118) 59 1 = true := by decide +kernel
theorem yc118_60 : block (columnOK true (flip 118) yv21 ws angular118) 60 1 = true := by decide +kernel
theorem yc118 : every (columnOK true (flip 118) yv21 ws angular118) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc118_0 yc118_1 rfl rfl) yc118_2 rfl rfl) yc118_3 rfl rfl) yc118_4 rfl rfl) yc118_5 rfl rfl) yc118_6 rfl rfl) yc118_7 rfl rfl) yc118_8 rfl rfl) yc118_9 rfl rfl) yc118_10 rfl rfl) yc118_11 rfl rfl) yc118_12 rfl rfl) yc118_13 rfl rfl) yc118_14 rfl rfl) yc118_15 rfl rfl) yc118_16 rfl rfl) yc118_17 rfl rfl) yc118_18 rfl rfl) yc118_19 rfl rfl) yc118_20 rfl rfl) yc118_21 rfl rfl) yc118_22 rfl rfl) yc118_23 rfl rfl) yc118_24 rfl rfl) yc118_25 rfl rfl) yc118_26 rfl rfl) yc118_27 rfl rfl) yc118_28 rfl rfl) yc118_29 rfl rfl) yc118_30 rfl rfl) yc118_31 rfl rfl) yc118_32 rfl rfl) yc118_33 rfl rfl) yc118_34 rfl rfl) yc118_35 rfl rfl) yc118_36 rfl rfl) yc118_37 rfl rfl) yc118_38 rfl rfl) yc118_39 rfl rfl) yc118_40 rfl rfl) yc118_41 rfl rfl) yc118_42 rfl rfl) yc118_43 rfl rfl) yc118_44 rfl rfl) yc118_45 rfl rfl) yc118_46 rfl rfl) yc118_47 rfl rfl) yc118_48 rfl rfl) yc118_49 rfl rfl) yc118_50 rfl rfl) yc118_51 rfl rfl) yc118_52 rfl rfl) yc118_53 rfl rfl) yc118_54 rfl rfl) yc118_55 rfl rfl) yc118_56 rfl rfl) yc118_57 rfl rfl) yc118_58 rfl rfl) yc118_59 rfl rfl) yc118_60 rfl rfl)
theorem yl118 : link 1026 true (flip 118) (read b21) yv21 ws angular118 = true :=
  linkFull yt21 yc118 (by decide +kernel)
theorem mid118 : intermediateOK angular118 = true := by decide +kernel
