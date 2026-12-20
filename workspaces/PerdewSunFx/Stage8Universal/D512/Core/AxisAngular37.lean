import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a37 : Data := yReal 37
def b37 : Data := yImag 37
theorem yr37_0 : block (angChecks 37 a37 b37) 0 34 = true := angBlock_to_block 37 a37 b37 0 34 (by decide +kernel)
theorem yr37_1 : block (angChecks 37 a37 b37) 34 34 = true := angBlock_to_block 37 a37 b37 34 34 (by decide +kernel)
theorem yr37_2 : block (angChecks 37 a37 b37) 68 34 = true := angBlock_to_block 37 a37 b37 68 34 (by decide +kernel)
theorem yr37_3 : block (angChecks 37 a37 b37) 102 34 = true := angBlock_to_block 37 a37 b37 102 34 (by decide +kernel)
theorem yr37_4 : block (angChecks 37 a37 b37) 136 34 = true := angBlock_to_block 37 a37 b37 136 34 (by decide +kernel)
theorem yr37_5 : block (angChecks 37 a37 b37) 170 34 = true := angBlock_to_block 37 a37 b37 170 34 (by decide +kernel)
theorem yr37_6 : block (angChecks 37 a37 b37) 204 34 = true := angBlock_to_block 37 a37 b37 204 34 (by decide +kernel)
theorem yr37_7 : block (angChecks 37 a37 b37) 238 34 = true := angBlock_to_block 37 a37 b37 238 34 (by decide +kernel)
theorem yr37_8 : block (angChecks 37 a37 b37) 272 34 = true := angBlock_to_block 37 a37 b37 272 34 (by decide +kernel)
theorem yr37_9 : block (angChecks 37 a37 b37) 306 34 = true := angBlock_to_block 37 a37 b37 306 34 (by decide +kernel)
theorem yr37_10 : block (angChecks 37 a37 b37) 340 34 = true := angBlock_to_block 37 a37 b37 340 34 (by decide +kernel)
theorem yr37_11 : block (angChecks 37 a37 b37) 374 34 = true := angBlock_to_block 37 a37 b37 374 34 (by decide +kernel)
theorem yr37_12 : block (angChecks 37 a37 b37) 408 34 = true := angBlock_to_block 37 a37 b37 408 34 (by decide +kernel)
theorem yr37_13 : block (angChecks 37 a37 b37) 442 34 = true := angBlock_to_block 37 a37 b37 442 34 (by decide +kernel)
theorem yr37_14 : block (angChecks 37 a37 b37) 476 34 = true := angBlock_to_block 37 a37 b37 476 34 (by decide +kernel)
theorem yr37_15 : block (angChecks 37 a37 b37) 510 34 = true := angBlock_to_block 37 a37 b37 510 34 (by decide +kernel)
theorem yr37_16 : block (angChecks 37 a37 b37) 544 34 = true := angBlock_to_block 37 a37 b37 544 34 (by decide +kernel)
theorem yr37_17 : block (angChecks 37 a37 b37) 578 34 = true := angBlock_to_block 37 a37 b37 578 34 (by decide +kernel)
theorem yr37_18 : block (angChecks 37 a37 b37) 612 34 = true := angBlock_to_block 37 a37 b37 612 34 (by decide +kernel)
theorem yr37_19 : block (angChecks 37 a37 b37) 646 34 = true := angBlock_to_block 37 a37 b37 646 34 (by decide +kernel)
theorem yr37_20 : block (angChecks 37 a37 b37) 680 34 = true := angBlock_to_block 37 a37 b37 680 34 (by decide +kernel)
theorem yr37_21 : block (angChecks 37 a37 b37) 714 34 = true := angBlock_to_block 37 a37 b37 714 34 (by decide +kernel)
theorem yr37_22 : block (angChecks 37 a37 b37) 748 34 = true := angBlock_to_block 37 a37 b37 748 34 (by decide +kernel)
theorem yr37_23 : block (angChecks 37 a37 b37) 782 34 = true := angBlock_to_block 37 a37 b37 782 34 (by decide +kernel)
theorem yr37_24 : block (angChecks 37 a37 b37) 816 34 = true := angBlock_to_block 37 a37 b37 816 34 (by decide +kernel)
theorem yr37_25 : block (angChecks 37 a37 b37) 850 34 = true := angBlock_to_block 37 a37 b37 850 34 (by decide +kernel)
theorem yr37_26 : block (angChecks 37 a37 b37) 884 34 = true := angBlock_to_block 37 a37 b37 884 34 (by decide +kernel)
theorem yr37_27 : block (angChecks 37 a37 b37) 918 34 = true := angBlock_to_block 37 a37 b37 918 34 (by decide +kernel)
theorem yr37_28 : block (angChecks 37 a37 b37) 952 34 = true := angBlock_to_block 37 a37 b37 952 34 (by decide +kernel)
theorem yr37_29 : block (angChecks 37 a37 b37) 986 34 = true := angBlock_to_block 37 a37 b37 986 34 (by decide +kernel)
theorem yr37_30 : block (angChecks 37 a37 b37) 1020 6 = true := angBlock_to_block 37 a37 b37 1020 6 (by decide +kernel)
theorem yr37 : angularOK (ycell 37) (read a37) (read b37) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr37_0 yr37_1 rfl rfl) yr37_2 rfl rfl) yr37_3 rfl rfl) yr37_4 rfl rfl) yr37_5 rfl rfl) yr37_6 rfl rfl) yr37_7 rfl rfl) yr37_8 rfl rfl) yr37_9 rfl rfl) yr37_10 rfl rfl) yr37_11 rfl rfl) yr37_12 rfl rfl) yr37_13 rfl rfl) yr37_14 rfl rfl) yr37_15 rfl rfl) yr37_16 rfl rfl) yr37_17 rfl rfl) yr37_18 rfl rfl) yr37_19 rfl rfl) yr37_20 rfl rfl) yr37_21 rfl rfl) yr37_22 rfl rfl) yr37_23 rfl rfl) yr37_24 rfl rfl) yr37_25 rfl rfl) yr37_26 rfl rfl) yr37_27 rfl rfl) yr37_28 rfl rfl) yr37_29 rfl rfl) yr37_30 rfl rfl) (by decide +kernel)

def yv37 : PackedRows := yPacked 37
theorem yt37_0 : block (taylorOK (read b37) yv37) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 0 65 (by decide +kernel)
theorem yt37_1 : block (taylorOK (read b37) yv37) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 65 65 (by decide +kernel)
theorem yt37_2 : block (taylorOK (read b37) yv37) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 130 65 (by decide +kernel)
theorem yt37_3 : block (taylorOK (read b37) yv37) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 195 65 (by decide +kernel)
theorem yt37_4 : block (taylorOK (read b37) yv37) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 260 65 (by decide +kernel)
theorem yt37_5 : block (taylorOK (read b37) yv37) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 325 65 (by decide +kernel)
theorem yt37_6 : block (taylorOK (read b37) yv37) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 390 65 (by decide +kernel)
theorem yt37_7 : block (taylorOK (read b37) yv37) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 455 65 (by decide +kernel)
theorem yt37_8 : block (taylorOK (read b37) yv37) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 520 65 (by decide +kernel)
theorem yt37_9 : block (taylorOK (read b37) yv37) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 585 65 (by decide +kernel)
theorem yt37_10 : block (taylorOK (read b37) yv37) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 650 65 (by decide +kernel)
theorem yt37_11 : block (taylorOK (read b37) yv37) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 715 65 (by decide +kernel)
theorem yt37_12 : block (taylorOK (read b37) yv37) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 780 65 (by decide +kernel)
theorem yt37_13 : block (taylorOK (read b37) yv37) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 845 65 (by decide +kernel)
theorem yt37_14 : block (taylorOK (read b37) yv37) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 910 65 (by decide +kernel)
theorem yt37_15 : block (taylorOK (read b37) yv37) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b37 yv37 975 51 (by decide +kernel)
theorem yt37 : every (taylorOK (read b37) yv37) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt37_0 yt37_1 rfl rfl) yt37_2 rfl rfl) yt37_3 rfl rfl) yt37_4 rfl rfl) yt37_5 rfl rfl) yt37_6 rfl rfl) yt37_7 rfl rfl) yt37_8 rfl rfl) yt37_9 rfl rfl) yt37_10 rfl rfl) yt37_11 rfl rfl) yt37_12 rfl rfl) yt37_13 rfl rfl) yt37_14 rfl rfl) yt37_15 rfl rfl)
theorem yc37_0 : block (columnOK true (flip 37) yv37 ws angular37) 0 1 = true := by decide +kernel
theorem yc37_1 : block (columnOK true (flip 37) yv37 ws angular37) 1 1 = true := by decide +kernel
theorem yc37_2 : block (columnOK true (flip 37) yv37 ws angular37) 2 1 = true := by decide +kernel
theorem yc37_3 : block (columnOK true (flip 37) yv37 ws angular37) 3 1 = true := by decide +kernel
theorem yc37_4 : block (columnOK true (flip 37) yv37 ws angular37) 4 1 = true := by decide +kernel
theorem yc37_5 : block (columnOK true (flip 37) yv37 ws angular37) 5 1 = true := by decide +kernel
theorem yc37_6 : block (columnOK true (flip 37) yv37 ws angular37) 6 1 = true := by decide +kernel
theorem yc37_7 : block (columnOK true (flip 37) yv37 ws angular37) 7 1 = true := by decide +kernel
theorem yc37_8 : block (columnOK true (flip 37) yv37 ws angular37) 8 1 = true := by decide +kernel
theorem yc37_9 : block (columnOK true (flip 37) yv37 ws angular37) 9 1 = true := by decide +kernel
theorem yc37_10 : block (columnOK true (flip 37) yv37 ws angular37) 10 1 = true := by decide +kernel
theorem yc37_11 : block (columnOK true (flip 37) yv37 ws angular37) 11 1 = true := by decide +kernel
theorem yc37_12 : block (columnOK true (flip 37) yv37 ws angular37) 12 1 = true := by decide +kernel
theorem yc37_13 : block (columnOK true (flip 37) yv37 ws angular37) 13 1 = true := by decide +kernel
theorem yc37_14 : block (columnOK true (flip 37) yv37 ws angular37) 14 1 = true := by decide +kernel
theorem yc37_15 : block (columnOK true (flip 37) yv37 ws angular37) 15 1 = true := by decide +kernel
theorem yc37_16 : block (columnOK true (flip 37) yv37 ws angular37) 16 1 = true := by decide +kernel
theorem yc37_17 : block (columnOK true (flip 37) yv37 ws angular37) 17 1 = true := by decide +kernel
theorem yc37_18 : block (columnOK true (flip 37) yv37 ws angular37) 18 1 = true := by decide +kernel
theorem yc37_19 : block (columnOK true (flip 37) yv37 ws angular37) 19 1 = true := by decide +kernel
theorem yc37_20 : block (columnOK true (flip 37) yv37 ws angular37) 20 1 = true := by decide +kernel
theorem yc37_21 : block (columnOK true (flip 37) yv37 ws angular37) 21 1 = true := by decide +kernel
theorem yc37_22 : block (columnOK true (flip 37) yv37 ws angular37) 22 1 = true := by decide +kernel
theorem yc37_23 : block (columnOK true (flip 37) yv37 ws angular37) 23 1 = true := by decide +kernel
theorem yc37_24 : block (columnOK true (flip 37) yv37 ws angular37) 24 1 = true := by decide +kernel
theorem yc37_25 : block (columnOK true (flip 37) yv37 ws angular37) 25 1 = true := by decide +kernel
theorem yc37_26 : block (columnOK true (flip 37) yv37 ws angular37) 26 1 = true := by decide +kernel
theorem yc37_27 : block (columnOK true (flip 37) yv37 ws angular37) 27 1 = true := by decide +kernel
theorem yc37_28 : block (columnOK true (flip 37) yv37 ws angular37) 28 1 = true := by decide +kernel
theorem yc37_29 : block (columnOK true (flip 37) yv37 ws angular37) 29 1 = true := by decide +kernel
theorem yc37_30 : block (columnOK true (flip 37) yv37 ws angular37) 30 1 = true := by decide +kernel
theorem yc37_31 : block (columnOK true (flip 37) yv37 ws angular37) 31 1 = true := by decide +kernel
theorem yc37_32 : block (columnOK true (flip 37) yv37 ws angular37) 32 1 = true := by decide +kernel
theorem yc37_33 : block (columnOK true (flip 37) yv37 ws angular37) 33 1 = true := by decide +kernel
theorem yc37_34 : block (columnOK true (flip 37) yv37 ws angular37) 34 1 = true := by decide +kernel
theorem yc37_35 : block (columnOK true (flip 37) yv37 ws angular37) 35 1 = true := by decide +kernel
theorem yc37_36 : block (columnOK true (flip 37) yv37 ws angular37) 36 1 = true := by decide +kernel
theorem yc37_37 : block (columnOK true (flip 37) yv37 ws angular37) 37 1 = true := by decide +kernel
theorem yc37_38 : block (columnOK true (flip 37) yv37 ws angular37) 38 1 = true := by decide +kernel
theorem yc37_39 : block (columnOK true (flip 37) yv37 ws angular37) 39 1 = true := by decide +kernel
theorem yc37_40 : block (columnOK true (flip 37) yv37 ws angular37) 40 1 = true := by decide +kernel
theorem yc37_41 : block (columnOK true (flip 37) yv37 ws angular37) 41 1 = true := by decide +kernel
theorem yc37_42 : block (columnOK true (flip 37) yv37 ws angular37) 42 1 = true := by decide +kernel
theorem yc37_43 : block (columnOK true (flip 37) yv37 ws angular37) 43 1 = true := by decide +kernel
theorem yc37_44 : block (columnOK true (flip 37) yv37 ws angular37) 44 1 = true := by decide +kernel
theorem yc37_45 : block (columnOK true (flip 37) yv37 ws angular37) 45 1 = true := by decide +kernel
theorem yc37_46 : block (columnOK true (flip 37) yv37 ws angular37) 46 1 = true := by decide +kernel
theorem yc37_47 : block (columnOK true (flip 37) yv37 ws angular37) 47 1 = true := by decide +kernel
theorem yc37_48 : block (columnOK true (flip 37) yv37 ws angular37) 48 1 = true := by decide +kernel
theorem yc37_49 : block (columnOK true (flip 37) yv37 ws angular37) 49 1 = true := by decide +kernel
theorem yc37_50 : block (columnOK true (flip 37) yv37 ws angular37) 50 1 = true := by decide +kernel
theorem yc37_51 : block (columnOK true (flip 37) yv37 ws angular37) 51 1 = true := by decide +kernel
theorem yc37_52 : block (columnOK true (flip 37) yv37 ws angular37) 52 1 = true := by decide +kernel
theorem yc37_53 : block (columnOK true (flip 37) yv37 ws angular37) 53 1 = true := by decide +kernel
theorem yc37_54 : block (columnOK true (flip 37) yv37 ws angular37) 54 1 = true := by decide +kernel
theorem yc37_55 : block (columnOK true (flip 37) yv37 ws angular37) 55 1 = true := by decide +kernel
theorem yc37_56 : block (columnOK true (flip 37) yv37 ws angular37) 56 1 = true := by decide +kernel
theorem yc37_57 : block (columnOK true (flip 37) yv37 ws angular37) 57 1 = true := by decide +kernel
theorem yc37_58 : block (columnOK true (flip 37) yv37 ws angular37) 58 1 = true := by decide +kernel
theorem yc37_59 : block (columnOK true (flip 37) yv37 ws angular37) 59 1 = true := by decide +kernel
theorem yc37_60 : block (columnOK true (flip 37) yv37 ws angular37) 60 1 = true := by decide +kernel
theorem yc37 : every (columnOK true (flip 37) yv37 ws angular37) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc37_0 yc37_1 rfl rfl) yc37_2 rfl rfl) yc37_3 rfl rfl) yc37_4 rfl rfl) yc37_5 rfl rfl) yc37_6 rfl rfl) yc37_7 rfl rfl) yc37_8 rfl rfl) yc37_9 rfl rfl) yc37_10 rfl rfl) yc37_11 rfl rfl) yc37_12 rfl rfl) yc37_13 rfl rfl) yc37_14 rfl rfl) yc37_15 rfl rfl) yc37_16 rfl rfl) yc37_17 rfl rfl) yc37_18 rfl rfl) yc37_19 rfl rfl) yc37_20 rfl rfl) yc37_21 rfl rfl) yc37_22 rfl rfl) yc37_23 rfl rfl) yc37_24 rfl rfl) yc37_25 rfl rfl) yc37_26 rfl rfl) yc37_27 rfl rfl) yc37_28 rfl rfl) yc37_29 rfl rfl) yc37_30 rfl rfl) yc37_31 rfl rfl) yc37_32 rfl rfl) yc37_33 rfl rfl) yc37_34 rfl rfl) yc37_35 rfl rfl) yc37_36 rfl rfl) yc37_37 rfl rfl) yc37_38 rfl rfl) yc37_39 rfl rfl) yc37_40 rfl rfl) yc37_41 rfl rfl) yc37_42 rfl rfl) yc37_43 rfl rfl) yc37_44 rfl rfl) yc37_45 rfl rfl) yc37_46 rfl rfl) yc37_47 rfl rfl) yc37_48 rfl rfl) yc37_49 rfl rfl) yc37_50 rfl rfl) yc37_51 rfl rfl) yc37_52 rfl rfl) yc37_53 rfl rfl) yc37_54 rfl rfl) yc37_55 rfl rfl) yc37_56 rfl rfl) yc37_57 rfl rfl) yc37_58 rfl rfl) yc37_59 rfl rfl) yc37_60 rfl rfl)
theorem yl37 : link 1026 true (flip 37) (read b37) yv37 ws angular37 = true :=
  linkFull yt37 yc37 (by decide +kernel)
theorem mid37 : intermediateOK angular37 = true := by decide +kernel
theorem yc134_0 : block (columnOK true (flip 134) yv37 ws angular134) 0 1 = true := by decide +kernel
theorem yc134_1 : block (columnOK true (flip 134) yv37 ws angular134) 1 1 = true := by decide +kernel
theorem yc134_2 : block (columnOK true (flip 134) yv37 ws angular134) 2 1 = true := by decide +kernel
theorem yc134_3 : block (columnOK true (flip 134) yv37 ws angular134) 3 1 = true := by decide +kernel
theorem yc134_4 : block (columnOK true (flip 134) yv37 ws angular134) 4 1 = true := by decide +kernel
theorem yc134_5 : block (columnOK true (flip 134) yv37 ws angular134) 5 1 = true := by decide +kernel
theorem yc134_6 : block (columnOK true (flip 134) yv37 ws angular134) 6 1 = true := by decide +kernel
theorem yc134_7 : block (columnOK true (flip 134) yv37 ws angular134) 7 1 = true := by decide +kernel
theorem yc134_8 : block (columnOK true (flip 134) yv37 ws angular134) 8 1 = true := by decide +kernel
theorem yc134_9 : block (columnOK true (flip 134) yv37 ws angular134) 9 1 = true := by decide +kernel
theorem yc134_10 : block (columnOK true (flip 134) yv37 ws angular134) 10 1 = true := by decide +kernel
theorem yc134_11 : block (columnOK true (flip 134) yv37 ws angular134) 11 1 = true := by decide +kernel
theorem yc134_12 : block (columnOK true (flip 134) yv37 ws angular134) 12 1 = true := by decide +kernel
theorem yc134_13 : block (columnOK true (flip 134) yv37 ws angular134) 13 1 = true := by decide +kernel
theorem yc134_14 : block (columnOK true (flip 134) yv37 ws angular134) 14 1 = true := by decide +kernel
theorem yc134_15 : block (columnOK true (flip 134) yv37 ws angular134) 15 1 = true := by decide +kernel
theorem yc134_16 : block (columnOK true (flip 134) yv37 ws angular134) 16 1 = true := by decide +kernel
theorem yc134_17 : block (columnOK true (flip 134) yv37 ws angular134) 17 1 = true := by decide +kernel
theorem yc134_18 : block (columnOK true (flip 134) yv37 ws angular134) 18 1 = true := by decide +kernel
theorem yc134_19 : block (columnOK true (flip 134) yv37 ws angular134) 19 1 = true := by decide +kernel
theorem yc134_20 : block (columnOK true (flip 134) yv37 ws angular134) 20 1 = true := by decide +kernel
theorem yc134_21 : block (columnOK true (flip 134) yv37 ws angular134) 21 1 = true := by decide +kernel
theorem yc134_22 : block (columnOK true (flip 134) yv37 ws angular134) 22 1 = true := by decide +kernel
theorem yc134_23 : block (columnOK true (flip 134) yv37 ws angular134) 23 1 = true := by decide +kernel
theorem yc134_24 : block (columnOK true (flip 134) yv37 ws angular134) 24 1 = true := by decide +kernel
theorem yc134_25 : block (columnOK true (flip 134) yv37 ws angular134) 25 1 = true := by decide +kernel
theorem yc134_26 : block (columnOK true (flip 134) yv37 ws angular134) 26 1 = true := by decide +kernel
theorem yc134_27 : block (columnOK true (flip 134) yv37 ws angular134) 27 1 = true := by decide +kernel
theorem yc134_28 : block (columnOK true (flip 134) yv37 ws angular134) 28 1 = true := by decide +kernel
theorem yc134_29 : block (columnOK true (flip 134) yv37 ws angular134) 29 1 = true := by decide +kernel
theorem yc134_30 : block (columnOK true (flip 134) yv37 ws angular134) 30 1 = true := by decide +kernel
theorem yc134_31 : block (columnOK true (flip 134) yv37 ws angular134) 31 1 = true := by decide +kernel
theorem yc134_32 : block (columnOK true (flip 134) yv37 ws angular134) 32 1 = true := by decide +kernel
theorem yc134_33 : block (columnOK true (flip 134) yv37 ws angular134) 33 1 = true := by decide +kernel
theorem yc134_34 : block (columnOK true (flip 134) yv37 ws angular134) 34 1 = true := by decide +kernel
theorem yc134_35 : block (columnOK true (flip 134) yv37 ws angular134) 35 1 = true := by decide +kernel
theorem yc134_36 : block (columnOK true (flip 134) yv37 ws angular134) 36 1 = true := by decide +kernel
theorem yc134_37 : block (columnOK true (flip 134) yv37 ws angular134) 37 1 = true := by decide +kernel
theorem yc134_38 : block (columnOK true (flip 134) yv37 ws angular134) 38 1 = true := by decide +kernel
theorem yc134_39 : block (columnOK true (flip 134) yv37 ws angular134) 39 1 = true := by decide +kernel
theorem yc134_40 : block (columnOK true (flip 134) yv37 ws angular134) 40 1 = true := by decide +kernel
theorem yc134_41 : block (columnOK true (flip 134) yv37 ws angular134) 41 1 = true := by decide +kernel
theorem yc134_42 : block (columnOK true (flip 134) yv37 ws angular134) 42 1 = true := by decide +kernel
theorem yc134_43 : block (columnOK true (flip 134) yv37 ws angular134) 43 1 = true := by decide +kernel
theorem yc134_44 : block (columnOK true (flip 134) yv37 ws angular134) 44 1 = true := by decide +kernel
theorem yc134_45 : block (columnOK true (flip 134) yv37 ws angular134) 45 1 = true := by decide +kernel
theorem yc134_46 : block (columnOK true (flip 134) yv37 ws angular134) 46 1 = true := by decide +kernel
theorem yc134_47 : block (columnOK true (flip 134) yv37 ws angular134) 47 1 = true := by decide +kernel
theorem yc134_48 : block (columnOK true (flip 134) yv37 ws angular134) 48 1 = true := by decide +kernel
theorem yc134_49 : block (columnOK true (flip 134) yv37 ws angular134) 49 1 = true := by decide +kernel
theorem yc134_50 : block (columnOK true (flip 134) yv37 ws angular134) 50 1 = true := by decide +kernel
theorem yc134_51 : block (columnOK true (flip 134) yv37 ws angular134) 51 1 = true := by decide +kernel
theorem yc134_52 : block (columnOK true (flip 134) yv37 ws angular134) 52 1 = true := by decide +kernel
theorem yc134_53 : block (columnOK true (flip 134) yv37 ws angular134) 53 1 = true := by decide +kernel
theorem yc134_54 : block (columnOK true (flip 134) yv37 ws angular134) 54 1 = true := by decide +kernel
theorem yc134_55 : block (columnOK true (flip 134) yv37 ws angular134) 55 1 = true := by decide +kernel
theorem yc134_56 : block (columnOK true (flip 134) yv37 ws angular134) 56 1 = true := by decide +kernel
theorem yc134_57 : block (columnOK true (flip 134) yv37 ws angular134) 57 1 = true := by decide +kernel
theorem yc134_58 : block (columnOK true (flip 134) yv37 ws angular134) 58 1 = true := by decide +kernel
theorem yc134_59 : block (columnOK true (flip 134) yv37 ws angular134) 59 1 = true := by decide +kernel
theorem yc134_60 : block (columnOK true (flip 134) yv37 ws angular134) 60 1 = true := by decide +kernel
theorem yc134 : every (columnOK true (flip 134) yv37 ws angular134) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc134_0 yc134_1 rfl rfl) yc134_2 rfl rfl) yc134_3 rfl rfl) yc134_4 rfl rfl) yc134_5 rfl rfl) yc134_6 rfl rfl) yc134_7 rfl rfl) yc134_8 rfl rfl) yc134_9 rfl rfl) yc134_10 rfl rfl) yc134_11 rfl rfl) yc134_12 rfl rfl) yc134_13 rfl rfl) yc134_14 rfl rfl) yc134_15 rfl rfl) yc134_16 rfl rfl) yc134_17 rfl rfl) yc134_18 rfl rfl) yc134_19 rfl rfl) yc134_20 rfl rfl) yc134_21 rfl rfl) yc134_22 rfl rfl) yc134_23 rfl rfl) yc134_24 rfl rfl) yc134_25 rfl rfl) yc134_26 rfl rfl) yc134_27 rfl rfl) yc134_28 rfl rfl) yc134_29 rfl rfl) yc134_30 rfl rfl) yc134_31 rfl rfl) yc134_32 rfl rfl) yc134_33 rfl rfl) yc134_34 rfl rfl) yc134_35 rfl rfl) yc134_36 rfl rfl) yc134_37 rfl rfl) yc134_38 rfl rfl) yc134_39 rfl rfl) yc134_40 rfl rfl) yc134_41 rfl rfl) yc134_42 rfl rfl) yc134_43 rfl rfl) yc134_44 rfl rfl) yc134_45 rfl rfl) yc134_46 rfl rfl) yc134_47 rfl rfl) yc134_48 rfl rfl) yc134_49 rfl rfl) yc134_50 rfl rfl) yc134_51 rfl rfl) yc134_52 rfl rfl) yc134_53 rfl rfl) yc134_54 rfl rfl) yc134_55 rfl rfl) yc134_56 rfl rfl) yc134_57 rfl rfl) yc134_58 rfl rfl) yc134_59 rfl rfl) yc134_60 rfl rfl)
theorem yl134 : link 1026 true (flip 134) (read b37) yv37 ws angular134 = true :=
  linkFull yt37 yc134 (by decide +kernel)
theorem mid134 : intermediateOK angular134 = true := by decide +kernel
