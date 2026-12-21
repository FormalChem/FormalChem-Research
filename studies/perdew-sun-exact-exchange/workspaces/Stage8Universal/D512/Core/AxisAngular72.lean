import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a72 : Data := yReal 72
def b72 : Data := yImag 72
theorem yr72_0 : block (angChecks 72 a72 b72) 0 34 = true := angBlock_to_block 72 a72 b72 0 34 (by decide +kernel)
theorem yr72_1 : block (angChecks 72 a72 b72) 34 34 = true := angBlock_to_block 72 a72 b72 34 34 (by decide +kernel)
theorem yr72_2 : block (angChecks 72 a72 b72) 68 34 = true := angBlock_to_block 72 a72 b72 68 34 (by decide +kernel)
theorem yr72_3 : block (angChecks 72 a72 b72) 102 34 = true := angBlock_to_block 72 a72 b72 102 34 (by decide +kernel)
theorem yr72_4 : block (angChecks 72 a72 b72) 136 34 = true := angBlock_to_block 72 a72 b72 136 34 (by decide +kernel)
theorem yr72_5 : block (angChecks 72 a72 b72) 170 34 = true := angBlock_to_block 72 a72 b72 170 34 (by decide +kernel)
theorem yr72_6 : block (angChecks 72 a72 b72) 204 34 = true := angBlock_to_block 72 a72 b72 204 34 (by decide +kernel)
theorem yr72_7 : block (angChecks 72 a72 b72) 238 34 = true := angBlock_to_block 72 a72 b72 238 34 (by decide +kernel)
theorem yr72_8 : block (angChecks 72 a72 b72) 272 34 = true := angBlock_to_block 72 a72 b72 272 34 (by decide +kernel)
theorem yr72_9 : block (angChecks 72 a72 b72) 306 34 = true := angBlock_to_block 72 a72 b72 306 34 (by decide +kernel)
theorem yr72_10 : block (angChecks 72 a72 b72) 340 34 = true := angBlock_to_block 72 a72 b72 340 34 (by decide +kernel)
theorem yr72_11 : block (angChecks 72 a72 b72) 374 34 = true := angBlock_to_block 72 a72 b72 374 34 (by decide +kernel)
theorem yr72_12 : block (angChecks 72 a72 b72) 408 34 = true := angBlock_to_block 72 a72 b72 408 34 (by decide +kernel)
theorem yr72_13 : block (angChecks 72 a72 b72) 442 34 = true := angBlock_to_block 72 a72 b72 442 34 (by decide +kernel)
theorem yr72_14 : block (angChecks 72 a72 b72) 476 34 = true := angBlock_to_block 72 a72 b72 476 34 (by decide +kernel)
theorem yr72_15 : block (angChecks 72 a72 b72) 510 34 = true := angBlock_to_block 72 a72 b72 510 34 (by decide +kernel)
theorem yr72_16 : block (angChecks 72 a72 b72) 544 34 = true := angBlock_to_block 72 a72 b72 544 34 (by decide +kernel)
theorem yr72_17 : block (angChecks 72 a72 b72) 578 34 = true := angBlock_to_block 72 a72 b72 578 34 (by decide +kernel)
theorem yr72_18 : block (angChecks 72 a72 b72) 612 34 = true := angBlock_to_block 72 a72 b72 612 34 (by decide +kernel)
theorem yr72_19 : block (angChecks 72 a72 b72) 646 34 = true := angBlock_to_block 72 a72 b72 646 34 (by decide +kernel)
theorem yr72_20 : block (angChecks 72 a72 b72) 680 34 = true := angBlock_to_block 72 a72 b72 680 34 (by decide +kernel)
theorem yr72_21 : block (angChecks 72 a72 b72) 714 34 = true := angBlock_to_block 72 a72 b72 714 34 (by decide +kernel)
theorem yr72_22 : block (angChecks 72 a72 b72) 748 34 = true := angBlock_to_block 72 a72 b72 748 34 (by decide +kernel)
theorem yr72_23 : block (angChecks 72 a72 b72) 782 34 = true := angBlock_to_block 72 a72 b72 782 34 (by decide +kernel)
theorem yr72_24 : block (angChecks 72 a72 b72) 816 34 = true := angBlock_to_block 72 a72 b72 816 34 (by decide +kernel)
theorem yr72_25 : block (angChecks 72 a72 b72) 850 34 = true := angBlock_to_block 72 a72 b72 850 34 (by decide +kernel)
theorem yr72_26 : block (angChecks 72 a72 b72) 884 34 = true := angBlock_to_block 72 a72 b72 884 34 (by decide +kernel)
theorem yr72_27 : block (angChecks 72 a72 b72) 918 34 = true := angBlock_to_block 72 a72 b72 918 34 (by decide +kernel)
theorem yr72_28 : block (angChecks 72 a72 b72) 952 34 = true := angBlock_to_block 72 a72 b72 952 34 (by decide +kernel)
theorem yr72_29 : block (angChecks 72 a72 b72) 986 34 = true := angBlock_to_block 72 a72 b72 986 34 (by decide +kernel)
theorem yr72_30 : block (angChecks 72 a72 b72) 1020 6 = true := angBlock_to_block 72 a72 b72 1020 6 (by decide +kernel)
theorem yr72 : angularOK (ycell 72) (read a72) (read b72) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr72_0 yr72_1 rfl rfl) yr72_2 rfl rfl) yr72_3 rfl rfl) yr72_4 rfl rfl) yr72_5 rfl rfl) yr72_6 rfl rfl) yr72_7 rfl rfl) yr72_8 rfl rfl) yr72_9 rfl rfl) yr72_10 rfl rfl) yr72_11 rfl rfl) yr72_12 rfl rfl) yr72_13 rfl rfl) yr72_14 rfl rfl) yr72_15 rfl rfl) yr72_16 rfl rfl) yr72_17 rfl rfl) yr72_18 rfl rfl) yr72_19 rfl rfl) yr72_20 rfl rfl) yr72_21 rfl rfl) yr72_22 rfl rfl) yr72_23 rfl rfl) yr72_24 rfl rfl) yr72_25 rfl rfl) yr72_26 rfl rfl) yr72_27 rfl rfl) yr72_28 rfl rfl) yr72_29 rfl rfl) yr72_30 rfl rfl) (by decide +kernel)

def yv72 : PackedRows := yPacked 72
theorem yt72_0 : block (taylorOK (read b72) yv72) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 0 65 (by decide +kernel)
theorem yt72_1 : block (taylorOK (read b72) yv72) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 65 65 (by decide +kernel)
theorem yt72_2 : block (taylorOK (read b72) yv72) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 130 65 (by decide +kernel)
theorem yt72_3 : block (taylorOK (read b72) yv72) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 195 65 (by decide +kernel)
theorem yt72_4 : block (taylorOK (read b72) yv72) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 260 65 (by decide +kernel)
theorem yt72_5 : block (taylorOK (read b72) yv72) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 325 65 (by decide +kernel)
theorem yt72_6 : block (taylorOK (read b72) yv72) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 390 65 (by decide +kernel)
theorem yt72_7 : block (taylorOK (read b72) yv72) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 455 65 (by decide +kernel)
theorem yt72_8 : block (taylorOK (read b72) yv72) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 520 65 (by decide +kernel)
theorem yt72_9 : block (taylorOK (read b72) yv72) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 585 65 (by decide +kernel)
theorem yt72_10 : block (taylorOK (read b72) yv72) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 650 65 (by decide +kernel)
theorem yt72_11 : block (taylorOK (read b72) yv72) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 715 65 (by decide +kernel)
theorem yt72_12 : block (taylorOK (read b72) yv72) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 780 65 (by decide +kernel)
theorem yt72_13 : block (taylorOK (read b72) yv72) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 845 65 (by decide +kernel)
theorem yt72_14 : block (taylorOK (read b72) yv72) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 910 65 (by decide +kernel)
theorem yt72_15 : block (taylorOK (read b72) yv72) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b72 yv72 975 51 (by decide +kernel)
theorem yt72 : every (taylorOK (read b72) yv72) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt72_0 yt72_1 rfl rfl) yt72_2 rfl rfl) yt72_3 rfl rfl) yt72_4 rfl rfl) yt72_5 rfl rfl) yt72_6 rfl rfl) yt72_7 rfl rfl) yt72_8 rfl rfl) yt72_9 rfl rfl) yt72_10 rfl rfl) yt72_11 rfl rfl) yt72_12 rfl rfl) yt72_13 rfl rfl) yt72_14 rfl rfl) yt72_15 rfl rfl)
theorem yc72_0 : block (columnOK true (flip 72) yv72 ws angular72) 0 1 = true := by decide +kernel
theorem yc72_1 : block (columnOK true (flip 72) yv72 ws angular72) 1 1 = true := by decide +kernel
theorem yc72_2 : block (columnOK true (flip 72) yv72 ws angular72) 2 1 = true := by decide +kernel
theorem yc72_3 : block (columnOK true (flip 72) yv72 ws angular72) 3 1 = true := by decide +kernel
theorem yc72_4 : block (columnOK true (flip 72) yv72 ws angular72) 4 1 = true := by decide +kernel
theorem yc72_5 : block (columnOK true (flip 72) yv72 ws angular72) 5 1 = true := by decide +kernel
theorem yc72_6 : block (columnOK true (flip 72) yv72 ws angular72) 6 1 = true := by decide +kernel
theorem yc72_7 : block (columnOK true (flip 72) yv72 ws angular72) 7 1 = true := by decide +kernel
theorem yc72_8 : block (columnOK true (flip 72) yv72 ws angular72) 8 1 = true := by decide +kernel
theorem yc72_9 : block (columnOK true (flip 72) yv72 ws angular72) 9 1 = true := by decide +kernel
theorem yc72_10 : block (columnOK true (flip 72) yv72 ws angular72) 10 1 = true := by decide +kernel
theorem yc72_11 : block (columnOK true (flip 72) yv72 ws angular72) 11 1 = true := by decide +kernel
theorem yc72_12 : block (columnOK true (flip 72) yv72 ws angular72) 12 1 = true := by decide +kernel
theorem yc72_13 : block (columnOK true (flip 72) yv72 ws angular72) 13 1 = true := by decide +kernel
theorem yc72_14 : block (columnOK true (flip 72) yv72 ws angular72) 14 1 = true := by decide +kernel
theorem yc72_15 : block (columnOK true (flip 72) yv72 ws angular72) 15 1 = true := by decide +kernel
theorem yc72_16 : block (columnOK true (flip 72) yv72 ws angular72) 16 1 = true := by decide +kernel
theorem yc72_17 : block (columnOK true (flip 72) yv72 ws angular72) 17 1 = true := by decide +kernel
theorem yc72_18 : block (columnOK true (flip 72) yv72 ws angular72) 18 1 = true := by decide +kernel
theorem yc72_19 : block (columnOK true (flip 72) yv72 ws angular72) 19 1 = true := by decide +kernel
theorem yc72_20 : block (columnOK true (flip 72) yv72 ws angular72) 20 1 = true := by decide +kernel
theorem yc72_21 : block (columnOK true (flip 72) yv72 ws angular72) 21 1 = true := by decide +kernel
theorem yc72_22 : block (columnOK true (flip 72) yv72 ws angular72) 22 1 = true := by decide +kernel
theorem yc72_23 : block (columnOK true (flip 72) yv72 ws angular72) 23 1 = true := by decide +kernel
theorem yc72_24 : block (columnOK true (flip 72) yv72 ws angular72) 24 1 = true := by decide +kernel
theorem yc72_25 : block (columnOK true (flip 72) yv72 ws angular72) 25 1 = true := by decide +kernel
theorem yc72_26 : block (columnOK true (flip 72) yv72 ws angular72) 26 1 = true := by decide +kernel
theorem yc72_27 : block (columnOK true (flip 72) yv72 ws angular72) 27 1 = true := by decide +kernel
theorem yc72_28 : block (columnOK true (flip 72) yv72 ws angular72) 28 1 = true := by decide +kernel
theorem yc72_29 : block (columnOK true (flip 72) yv72 ws angular72) 29 1 = true := by decide +kernel
theorem yc72_30 : block (columnOK true (flip 72) yv72 ws angular72) 30 1 = true := by decide +kernel
theorem yc72_31 : block (columnOK true (flip 72) yv72 ws angular72) 31 1 = true := by decide +kernel
theorem yc72_32 : block (columnOK true (flip 72) yv72 ws angular72) 32 1 = true := by decide +kernel
theorem yc72_33 : block (columnOK true (flip 72) yv72 ws angular72) 33 1 = true := by decide +kernel
theorem yc72_34 : block (columnOK true (flip 72) yv72 ws angular72) 34 1 = true := by decide +kernel
theorem yc72_35 : block (columnOK true (flip 72) yv72 ws angular72) 35 1 = true := by decide +kernel
theorem yc72_36 : block (columnOK true (flip 72) yv72 ws angular72) 36 1 = true := by decide +kernel
theorem yc72_37 : block (columnOK true (flip 72) yv72 ws angular72) 37 1 = true := by decide +kernel
theorem yc72_38 : block (columnOK true (flip 72) yv72 ws angular72) 38 1 = true := by decide +kernel
theorem yc72_39 : block (columnOK true (flip 72) yv72 ws angular72) 39 1 = true := by decide +kernel
theorem yc72_40 : block (columnOK true (flip 72) yv72 ws angular72) 40 1 = true := by decide +kernel
theorem yc72_41 : block (columnOK true (flip 72) yv72 ws angular72) 41 1 = true := by decide +kernel
theorem yc72_42 : block (columnOK true (flip 72) yv72 ws angular72) 42 1 = true := by decide +kernel
theorem yc72_43 : block (columnOK true (flip 72) yv72 ws angular72) 43 1 = true := by decide +kernel
theorem yc72_44 : block (columnOK true (flip 72) yv72 ws angular72) 44 1 = true := by decide +kernel
theorem yc72_45 : block (columnOK true (flip 72) yv72 ws angular72) 45 1 = true := by decide +kernel
theorem yc72_46 : block (columnOK true (flip 72) yv72 ws angular72) 46 1 = true := by decide +kernel
theorem yc72_47 : block (columnOK true (flip 72) yv72 ws angular72) 47 1 = true := by decide +kernel
theorem yc72_48 : block (columnOK true (flip 72) yv72 ws angular72) 48 1 = true := by decide +kernel
theorem yc72_49 : block (columnOK true (flip 72) yv72 ws angular72) 49 1 = true := by decide +kernel
theorem yc72_50 : block (columnOK true (flip 72) yv72 ws angular72) 50 1 = true := by decide +kernel
theorem yc72_51 : block (columnOK true (flip 72) yv72 ws angular72) 51 1 = true := by decide +kernel
theorem yc72_52 : block (columnOK true (flip 72) yv72 ws angular72) 52 1 = true := by decide +kernel
theorem yc72_53 : block (columnOK true (flip 72) yv72 ws angular72) 53 1 = true := by decide +kernel
theorem yc72_54 : block (columnOK true (flip 72) yv72 ws angular72) 54 1 = true := by decide +kernel
theorem yc72_55 : block (columnOK true (flip 72) yv72 ws angular72) 55 1 = true := by decide +kernel
theorem yc72_56 : block (columnOK true (flip 72) yv72 ws angular72) 56 1 = true := by decide +kernel
theorem yc72_57 : block (columnOK true (flip 72) yv72 ws angular72) 57 1 = true := by decide +kernel
theorem yc72_58 : block (columnOK true (flip 72) yv72 ws angular72) 58 1 = true := by decide +kernel
theorem yc72_59 : block (columnOK true (flip 72) yv72 ws angular72) 59 1 = true := by decide +kernel
theorem yc72_60 : block (columnOK true (flip 72) yv72 ws angular72) 60 1 = true := by decide +kernel
theorem yc72 : every (columnOK true (flip 72) yv72 ws angular72) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc72_0 yc72_1 rfl rfl) yc72_2 rfl rfl) yc72_3 rfl rfl) yc72_4 rfl rfl) yc72_5 rfl rfl) yc72_6 rfl rfl) yc72_7 rfl rfl) yc72_8 rfl rfl) yc72_9 rfl rfl) yc72_10 rfl rfl) yc72_11 rfl rfl) yc72_12 rfl rfl) yc72_13 rfl rfl) yc72_14 rfl rfl) yc72_15 rfl rfl) yc72_16 rfl rfl) yc72_17 rfl rfl) yc72_18 rfl rfl) yc72_19 rfl rfl) yc72_20 rfl rfl) yc72_21 rfl rfl) yc72_22 rfl rfl) yc72_23 rfl rfl) yc72_24 rfl rfl) yc72_25 rfl rfl) yc72_26 rfl rfl) yc72_27 rfl rfl) yc72_28 rfl rfl) yc72_29 rfl rfl) yc72_30 rfl rfl) yc72_31 rfl rfl) yc72_32 rfl rfl) yc72_33 rfl rfl) yc72_34 rfl rfl) yc72_35 rfl rfl) yc72_36 rfl rfl) yc72_37 rfl rfl) yc72_38 rfl rfl) yc72_39 rfl rfl) yc72_40 rfl rfl) yc72_41 rfl rfl) yc72_42 rfl rfl) yc72_43 rfl rfl) yc72_44 rfl rfl) yc72_45 rfl rfl) yc72_46 rfl rfl) yc72_47 rfl rfl) yc72_48 rfl rfl) yc72_49 rfl rfl) yc72_50 rfl rfl) yc72_51 rfl rfl) yc72_52 rfl rfl) yc72_53 rfl rfl) yc72_54 rfl rfl) yc72_55 rfl rfl) yc72_56 rfl rfl) yc72_57 rfl rfl) yc72_58 rfl rfl) yc72_59 rfl rfl) yc72_60 rfl rfl)
theorem yl72 : link 1026 true (flip 72) (read b72) yv72 ws angular72 = true :=
  linkFull yt72 yc72 (by decide +kernel)
theorem mid72 : intermediateOK angular72 = true := by decide +kernel
theorem yc169_0 : block (columnOK true (flip 169) yv72 ws angular169) 0 1 = true := by decide +kernel
theorem yc169_1 : block (columnOK true (flip 169) yv72 ws angular169) 1 1 = true := by decide +kernel
theorem yc169_2 : block (columnOK true (flip 169) yv72 ws angular169) 2 1 = true := by decide +kernel
theorem yc169_3 : block (columnOK true (flip 169) yv72 ws angular169) 3 1 = true := by decide +kernel
theorem yc169_4 : block (columnOK true (flip 169) yv72 ws angular169) 4 1 = true := by decide +kernel
theorem yc169_5 : block (columnOK true (flip 169) yv72 ws angular169) 5 1 = true := by decide +kernel
theorem yc169_6 : block (columnOK true (flip 169) yv72 ws angular169) 6 1 = true := by decide +kernel
theorem yc169_7 : block (columnOK true (flip 169) yv72 ws angular169) 7 1 = true := by decide +kernel
theorem yc169_8 : block (columnOK true (flip 169) yv72 ws angular169) 8 1 = true := by decide +kernel
theorem yc169_9 : block (columnOK true (flip 169) yv72 ws angular169) 9 1 = true := by decide +kernel
theorem yc169_10 : block (columnOK true (flip 169) yv72 ws angular169) 10 1 = true := by decide +kernel
theorem yc169_11 : block (columnOK true (flip 169) yv72 ws angular169) 11 1 = true := by decide +kernel
theorem yc169_12 : block (columnOK true (flip 169) yv72 ws angular169) 12 1 = true := by decide +kernel
theorem yc169_13 : block (columnOK true (flip 169) yv72 ws angular169) 13 1 = true := by decide +kernel
theorem yc169_14 : block (columnOK true (flip 169) yv72 ws angular169) 14 1 = true := by decide +kernel
theorem yc169_15 : block (columnOK true (flip 169) yv72 ws angular169) 15 1 = true := by decide +kernel
theorem yc169_16 : block (columnOK true (flip 169) yv72 ws angular169) 16 1 = true := by decide +kernel
theorem yc169_17 : block (columnOK true (flip 169) yv72 ws angular169) 17 1 = true := by decide +kernel
theorem yc169_18 : block (columnOK true (flip 169) yv72 ws angular169) 18 1 = true := by decide +kernel
theorem yc169_19 : block (columnOK true (flip 169) yv72 ws angular169) 19 1 = true := by decide +kernel
theorem yc169_20 : block (columnOK true (flip 169) yv72 ws angular169) 20 1 = true := by decide +kernel
theorem yc169_21 : block (columnOK true (flip 169) yv72 ws angular169) 21 1 = true := by decide +kernel
theorem yc169_22 : block (columnOK true (flip 169) yv72 ws angular169) 22 1 = true := by decide +kernel
theorem yc169_23 : block (columnOK true (flip 169) yv72 ws angular169) 23 1 = true := by decide +kernel
theorem yc169_24 : block (columnOK true (flip 169) yv72 ws angular169) 24 1 = true := by decide +kernel
theorem yc169_25 : block (columnOK true (flip 169) yv72 ws angular169) 25 1 = true := by decide +kernel
theorem yc169_26 : block (columnOK true (flip 169) yv72 ws angular169) 26 1 = true := by decide +kernel
theorem yc169_27 : block (columnOK true (flip 169) yv72 ws angular169) 27 1 = true := by decide +kernel
theorem yc169_28 : block (columnOK true (flip 169) yv72 ws angular169) 28 1 = true := by decide +kernel
theorem yc169_29 : block (columnOK true (flip 169) yv72 ws angular169) 29 1 = true := by decide +kernel
theorem yc169_30 : block (columnOK true (flip 169) yv72 ws angular169) 30 1 = true := by decide +kernel
theorem yc169_31 : block (columnOK true (flip 169) yv72 ws angular169) 31 1 = true := by decide +kernel
theorem yc169_32 : block (columnOK true (flip 169) yv72 ws angular169) 32 1 = true := by decide +kernel
theorem yc169_33 : block (columnOK true (flip 169) yv72 ws angular169) 33 1 = true := by decide +kernel
theorem yc169_34 : block (columnOK true (flip 169) yv72 ws angular169) 34 1 = true := by decide +kernel
theorem yc169_35 : block (columnOK true (flip 169) yv72 ws angular169) 35 1 = true := by decide +kernel
theorem yc169_36 : block (columnOK true (flip 169) yv72 ws angular169) 36 1 = true := by decide +kernel
theorem yc169_37 : block (columnOK true (flip 169) yv72 ws angular169) 37 1 = true := by decide +kernel
theorem yc169_38 : block (columnOK true (flip 169) yv72 ws angular169) 38 1 = true := by decide +kernel
theorem yc169_39 : block (columnOK true (flip 169) yv72 ws angular169) 39 1 = true := by decide +kernel
theorem yc169_40 : block (columnOK true (flip 169) yv72 ws angular169) 40 1 = true := by decide +kernel
theorem yc169_41 : block (columnOK true (flip 169) yv72 ws angular169) 41 1 = true := by decide +kernel
theorem yc169_42 : block (columnOK true (flip 169) yv72 ws angular169) 42 1 = true := by decide +kernel
theorem yc169_43 : block (columnOK true (flip 169) yv72 ws angular169) 43 1 = true := by decide +kernel
theorem yc169_44 : block (columnOK true (flip 169) yv72 ws angular169) 44 1 = true := by decide +kernel
theorem yc169_45 : block (columnOK true (flip 169) yv72 ws angular169) 45 1 = true := by decide +kernel
theorem yc169_46 : block (columnOK true (flip 169) yv72 ws angular169) 46 1 = true := by decide +kernel
theorem yc169_47 : block (columnOK true (flip 169) yv72 ws angular169) 47 1 = true := by decide +kernel
theorem yc169_48 : block (columnOK true (flip 169) yv72 ws angular169) 48 1 = true := by decide +kernel
theorem yc169_49 : block (columnOK true (flip 169) yv72 ws angular169) 49 1 = true := by decide +kernel
theorem yc169_50 : block (columnOK true (flip 169) yv72 ws angular169) 50 1 = true := by decide +kernel
theorem yc169_51 : block (columnOK true (flip 169) yv72 ws angular169) 51 1 = true := by decide +kernel
theorem yc169_52 : block (columnOK true (flip 169) yv72 ws angular169) 52 1 = true := by decide +kernel
theorem yc169_53 : block (columnOK true (flip 169) yv72 ws angular169) 53 1 = true := by decide +kernel
theorem yc169_54 : block (columnOK true (flip 169) yv72 ws angular169) 54 1 = true := by decide +kernel
theorem yc169_55 : block (columnOK true (flip 169) yv72 ws angular169) 55 1 = true := by decide +kernel
theorem yc169_56 : block (columnOK true (flip 169) yv72 ws angular169) 56 1 = true := by decide +kernel
theorem yc169_57 : block (columnOK true (flip 169) yv72 ws angular169) 57 1 = true := by decide +kernel
theorem yc169_58 : block (columnOK true (flip 169) yv72 ws angular169) 58 1 = true := by decide +kernel
theorem yc169_59 : block (columnOK true (flip 169) yv72 ws angular169) 59 1 = true := by decide +kernel
theorem yc169_60 : block (columnOK true (flip 169) yv72 ws angular169) 60 1 = true := by decide +kernel
theorem yc169 : every (columnOK true (flip 169) yv72 ws angular169) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc169_0 yc169_1 rfl rfl) yc169_2 rfl rfl) yc169_3 rfl rfl) yc169_4 rfl rfl) yc169_5 rfl rfl) yc169_6 rfl rfl) yc169_7 rfl rfl) yc169_8 rfl rfl) yc169_9 rfl rfl) yc169_10 rfl rfl) yc169_11 rfl rfl) yc169_12 rfl rfl) yc169_13 rfl rfl) yc169_14 rfl rfl) yc169_15 rfl rfl) yc169_16 rfl rfl) yc169_17 rfl rfl) yc169_18 rfl rfl) yc169_19 rfl rfl) yc169_20 rfl rfl) yc169_21 rfl rfl) yc169_22 rfl rfl) yc169_23 rfl rfl) yc169_24 rfl rfl) yc169_25 rfl rfl) yc169_26 rfl rfl) yc169_27 rfl rfl) yc169_28 rfl rfl) yc169_29 rfl rfl) yc169_30 rfl rfl) yc169_31 rfl rfl) yc169_32 rfl rfl) yc169_33 rfl rfl) yc169_34 rfl rfl) yc169_35 rfl rfl) yc169_36 rfl rfl) yc169_37 rfl rfl) yc169_38 rfl rfl) yc169_39 rfl rfl) yc169_40 rfl rfl) yc169_41 rfl rfl) yc169_42 rfl rfl) yc169_43 rfl rfl) yc169_44 rfl rfl) yc169_45 rfl rfl) yc169_46 rfl rfl) yc169_47 rfl rfl) yc169_48 rfl rfl) yc169_49 rfl rfl) yc169_50 rfl rfl) yc169_51 rfl rfl) yc169_52 rfl rfl) yc169_53 rfl rfl) yc169_54 rfl rfl) yc169_55 rfl rfl) yc169_56 rfl rfl) yc169_57 rfl rfl) yc169_58 rfl rfl) yc169_59 rfl rfl) yc169_60 rfl rfl)
theorem yl169 : link 1026 true (flip 169) (read b72) yv72 ws angular169 = true :=
  linkFull yt72 yc169 (by decide +kernel)
theorem mid169 : intermediateOK angular169 = true := by decide +kernel
