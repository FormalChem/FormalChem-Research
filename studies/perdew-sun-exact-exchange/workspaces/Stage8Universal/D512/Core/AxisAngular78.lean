import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a78 : Data := yReal 78
def b78 : Data := yImag 78
theorem yr78_0 : block (angChecks 78 a78 b78) 0 34 = true := angBlock_to_block 78 a78 b78 0 34 (by decide +kernel)
theorem yr78_1 : block (angChecks 78 a78 b78) 34 34 = true := angBlock_to_block 78 a78 b78 34 34 (by decide +kernel)
theorem yr78_2 : block (angChecks 78 a78 b78) 68 34 = true := angBlock_to_block 78 a78 b78 68 34 (by decide +kernel)
theorem yr78_3 : block (angChecks 78 a78 b78) 102 34 = true := angBlock_to_block 78 a78 b78 102 34 (by decide +kernel)
theorem yr78_4 : block (angChecks 78 a78 b78) 136 34 = true := angBlock_to_block 78 a78 b78 136 34 (by decide +kernel)
theorem yr78_5 : block (angChecks 78 a78 b78) 170 34 = true := angBlock_to_block 78 a78 b78 170 34 (by decide +kernel)
theorem yr78_6 : block (angChecks 78 a78 b78) 204 34 = true := angBlock_to_block 78 a78 b78 204 34 (by decide +kernel)
theorem yr78_7 : block (angChecks 78 a78 b78) 238 34 = true := angBlock_to_block 78 a78 b78 238 34 (by decide +kernel)
theorem yr78_8 : block (angChecks 78 a78 b78) 272 34 = true := angBlock_to_block 78 a78 b78 272 34 (by decide +kernel)
theorem yr78_9 : block (angChecks 78 a78 b78) 306 34 = true := angBlock_to_block 78 a78 b78 306 34 (by decide +kernel)
theorem yr78_10 : block (angChecks 78 a78 b78) 340 34 = true := angBlock_to_block 78 a78 b78 340 34 (by decide +kernel)
theorem yr78_11 : block (angChecks 78 a78 b78) 374 34 = true := angBlock_to_block 78 a78 b78 374 34 (by decide +kernel)
theorem yr78_12 : block (angChecks 78 a78 b78) 408 34 = true := angBlock_to_block 78 a78 b78 408 34 (by decide +kernel)
theorem yr78_13 : block (angChecks 78 a78 b78) 442 34 = true := angBlock_to_block 78 a78 b78 442 34 (by decide +kernel)
theorem yr78_14 : block (angChecks 78 a78 b78) 476 34 = true := angBlock_to_block 78 a78 b78 476 34 (by decide +kernel)
theorem yr78_15 : block (angChecks 78 a78 b78) 510 34 = true := angBlock_to_block 78 a78 b78 510 34 (by decide +kernel)
theorem yr78_16 : block (angChecks 78 a78 b78) 544 34 = true := angBlock_to_block 78 a78 b78 544 34 (by decide +kernel)
theorem yr78_17 : block (angChecks 78 a78 b78) 578 34 = true := angBlock_to_block 78 a78 b78 578 34 (by decide +kernel)
theorem yr78_18 : block (angChecks 78 a78 b78) 612 34 = true := angBlock_to_block 78 a78 b78 612 34 (by decide +kernel)
theorem yr78_19 : block (angChecks 78 a78 b78) 646 34 = true := angBlock_to_block 78 a78 b78 646 34 (by decide +kernel)
theorem yr78_20 : block (angChecks 78 a78 b78) 680 34 = true := angBlock_to_block 78 a78 b78 680 34 (by decide +kernel)
theorem yr78_21 : block (angChecks 78 a78 b78) 714 34 = true := angBlock_to_block 78 a78 b78 714 34 (by decide +kernel)
theorem yr78_22 : block (angChecks 78 a78 b78) 748 34 = true := angBlock_to_block 78 a78 b78 748 34 (by decide +kernel)
theorem yr78_23 : block (angChecks 78 a78 b78) 782 34 = true := angBlock_to_block 78 a78 b78 782 34 (by decide +kernel)
theorem yr78_24 : block (angChecks 78 a78 b78) 816 34 = true := angBlock_to_block 78 a78 b78 816 34 (by decide +kernel)
theorem yr78_25 : block (angChecks 78 a78 b78) 850 34 = true := angBlock_to_block 78 a78 b78 850 34 (by decide +kernel)
theorem yr78_26 : block (angChecks 78 a78 b78) 884 34 = true := angBlock_to_block 78 a78 b78 884 34 (by decide +kernel)
theorem yr78_27 : block (angChecks 78 a78 b78) 918 34 = true := angBlock_to_block 78 a78 b78 918 34 (by decide +kernel)
theorem yr78_28 : block (angChecks 78 a78 b78) 952 34 = true := angBlock_to_block 78 a78 b78 952 34 (by decide +kernel)
theorem yr78_29 : block (angChecks 78 a78 b78) 986 34 = true := angBlock_to_block 78 a78 b78 986 34 (by decide +kernel)
theorem yr78_30 : block (angChecks 78 a78 b78) 1020 6 = true := angBlock_to_block 78 a78 b78 1020 6 (by decide +kernel)
theorem yr78 : angularOK (ycell 78) (read a78) (read b78) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr78_0 yr78_1 rfl rfl) yr78_2 rfl rfl) yr78_3 rfl rfl) yr78_4 rfl rfl) yr78_5 rfl rfl) yr78_6 rfl rfl) yr78_7 rfl rfl) yr78_8 rfl rfl) yr78_9 rfl rfl) yr78_10 rfl rfl) yr78_11 rfl rfl) yr78_12 rfl rfl) yr78_13 rfl rfl) yr78_14 rfl rfl) yr78_15 rfl rfl) yr78_16 rfl rfl) yr78_17 rfl rfl) yr78_18 rfl rfl) yr78_19 rfl rfl) yr78_20 rfl rfl) yr78_21 rfl rfl) yr78_22 rfl rfl) yr78_23 rfl rfl) yr78_24 rfl rfl) yr78_25 rfl rfl) yr78_26 rfl rfl) yr78_27 rfl rfl) yr78_28 rfl rfl) yr78_29 rfl rfl) yr78_30 rfl rfl) (by decide +kernel)

def yv78 : PackedRows := yPacked 78
theorem yt78_0 : block (taylorOK (read b78) yv78) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 0 65 (by decide +kernel)
theorem yt78_1 : block (taylorOK (read b78) yv78) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 65 65 (by decide +kernel)
theorem yt78_2 : block (taylorOK (read b78) yv78) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 130 65 (by decide +kernel)
theorem yt78_3 : block (taylorOK (read b78) yv78) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 195 65 (by decide +kernel)
theorem yt78_4 : block (taylorOK (read b78) yv78) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 260 65 (by decide +kernel)
theorem yt78_5 : block (taylorOK (read b78) yv78) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 325 65 (by decide +kernel)
theorem yt78_6 : block (taylorOK (read b78) yv78) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 390 65 (by decide +kernel)
theorem yt78_7 : block (taylorOK (read b78) yv78) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 455 65 (by decide +kernel)
theorem yt78_8 : block (taylorOK (read b78) yv78) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 520 65 (by decide +kernel)
theorem yt78_9 : block (taylorOK (read b78) yv78) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 585 65 (by decide +kernel)
theorem yt78_10 : block (taylorOK (read b78) yv78) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 650 65 (by decide +kernel)
theorem yt78_11 : block (taylorOK (read b78) yv78) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 715 65 (by decide +kernel)
theorem yt78_12 : block (taylorOK (read b78) yv78) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 780 65 (by decide +kernel)
theorem yt78_13 : block (taylorOK (read b78) yv78) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 845 65 (by decide +kernel)
theorem yt78_14 : block (taylorOK (read b78) yv78) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 910 65 (by decide +kernel)
theorem yt78_15 : block (taylorOK (read b78) yv78) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b78 yv78 975 51 (by decide +kernel)
theorem yt78 : every (taylorOK (read b78) yv78) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt78_0 yt78_1 rfl rfl) yt78_2 rfl rfl) yt78_3 rfl rfl) yt78_4 rfl rfl) yt78_5 rfl rfl) yt78_6 rfl rfl) yt78_7 rfl rfl) yt78_8 rfl rfl) yt78_9 rfl rfl) yt78_10 rfl rfl) yt78_11 rfl rfl) yt78_12 rfl rfl) yt78_13 rfl rfl) yt78_14 rfl rfl) yt78_15 rfl rfl)
theorem yc78_0 : block (columnOK true (flip 78) yv78 ws angular78) 0 1 = true := by decide +kernel
theorem yc78_1 : block (columnOK true (flip 78) yv78 ws angular78) 1 1 = true := by decide +kernel
theorem yc78_2 : block (columnOK true (flip 78) yv78 ws angular78) 2 1 = true := by decide +kernel
theorem yc78_3 : block (columnOK true (flip 78) yv78 ws angular78) 3 1 = true := by decide +kernel
theorem yc78_4 : block (columnOK true (flip 78) yv78 ws angular78) 4 1 = true := by decide +kernel
theorem yc78_5 : block (columnOK true (flip 78) yv78 ws angular78) 5 1 = true := by decide +kernel
theorem yc78_6 : block (columnOK true (flip 78) yv78 ws angular78) 6 1 = true := by decide +kernel
theorem yc78_7 : block (columnOK true (flip 78) yv78 ws angular78) 7 1 = true := by decide +kernel
theorem yc78_8 : block (columnOK true (flip 78) yv78 ws angular78) 8 1 = true := by decide +kernel
theorem yc78_9 : block (columnOK true (flip 78) yv78 ws angular78) 9 1 = true := by decide +kernel
theorem yc78_10 : block (columnOK true (flip 78) yv78 ws angular78) 10 1 = true := by decide +kernel
theorem yc78_11 : block (columnOK true (flip 78) yv78 ws angular78) 11 1 = true := by decide +kernel
theorem yc78_12 : block (columnOK true (flip 78) yv78 ws angular78) 12 1 = true := by decide +kernel
theorem yc78_13 : block (columnOK true (flip 78) yv78 ws angular78) 13 1 = true := by decide +kernel
theorem yc78_14 : block (columnOK true (flip 78) yv78 ws angular78) 14 1 = true := by decide +kernel
theorem yc78_15 : block (columnOK true (flip 78) yv78 ws angular78) 15 1 = true := by decide +kernel
theorem yc78_16 : block (columnOK true (flip 78) yv78 ws angular78) 16 1 = true := by decide +kernel
theorem yc78_17 : block (columnOK true (flip 78) yv78 ws angular78) 17 1 = true := by decide +kernel
theorem yc78_18 : block (columnOK true (flip 78) yv78 ws angular78) 18 1 = true := by decide +kernel
theorem yc78_19 : block (columnOK true (flip 78) yv78 ws angular78) 19 1 = true := by decide +kernel
theorem yc78_20 : block (columnOK true (flip 78) yv78 ws angular78) 20 1 = true := by decide +kernel
theorem yc78_21 : block (columnOK true (flip 78) yv78 ws angular78) 21 1 = true := by decide +kernel
theorem yc78_22 : block (columnOK true (flip 78) yv78 ws angular78) 22 1 = true := by decide +kernel
theorem yc78_23 : block (columnOK true (flip 78) yv78 ws angular78) 23 1 = true := by decide +kernel
theorem yc78_24 : block (columnOK true (flip 78) yv78 ws angular78) 24 1 = true := by decide +kernel
theorem yc78_25 : block (columnOK true (flip 78) yv78 ws angular78) 25 1 = true := by decide +kernel
theorem yc78_26 : block (columnOK true (flip 78) yv78 ws angular78) 26 1 = true := by decide +kernel
theorem yc78_27 : block (columnOK true (flip 78) yv78 ws angular78) 27 1 = true := by decide +kernel
theorem yc78_28 : block (columnOK true (flip 78) yv78 ws angular78) 28 1 = true := by decide +kernel
theorem yc78_29 : block (columnOK true (flip 78) yv78 ws angular78) 29 1 = true := by decide +kernel
theorem yc78_30 : block (columnOK true (flip 78) yv78 ws angular78) 30 1 = true := by decide +kernel
theorem yc78_31 : block (columnOK true (flip 78) yv78 ws angular78) 31 1 = true := by decide +kernel
theorem yc78_32 : block (columnOK true (flip 78) yv78 ws angular78) 32 1 = true := by decide +kernel
theorem yc78_33 : block (columnOK true (flip 78) yv78 ws angular78) 33 1 = true := by decide +kernel
theorem yc78_34 : block (columnOK true (flip 78) yv78 ws angular78) 34 1 = true := by decide +kernel
theorem yc78_35 : block (columnOK true (flip 78) yv78 ws angular78) 35 1 = true := by decide +kernel
theorem yc78_36 : block (columnOK true (flip 78) yv78 ws angular78) 36 1 = true := by decide +kernel
theorem yc78_37 : block (columnOK true (flip 78) yv78 ws angular78) 37 1 = true := by decide +kernel
theorem yc78_38 : block (columnOK true (flip 78) yv78 ws angular78) 38 1 = true := by decide +kernel
theorem yc78_39 : block (columnOK true (flip 78) yv78 ws angular78) 39 1 = true := by decide +kernel
theorem yc78_40 : block (columnOK true (flip 78) yv78 ws angular78) 40 1 = true := by decide +kernel
theorem yc78_41 : block (columnOK true (flip 78) yv78 ws angular78) 41 1 = true := by decide +kernel
theorem yc78_42 : block (columnOK true (flip 78) yv78 ws angular78) 42 1 = true := by decide +kernel
theorem yc78_43 : block (columnOK true (flip 78) yv78 ws angular78) 43 1 = true := by decide +kernel
theorem yc78_44 : block (columnOK true (flip 78) yv78 ws angular78) 44 1 = true := by decide +kernel
theorem yc78_45 : block (columnOK true (flip 78) yv78 ws angular78) 45 1 = true := by decide +kernel
theorem yc78_46 : block (columnOK true (flip 78) yv78 ws angular78) 46 1 = true := by decide +kernel
theorem yc78_47 : block (columnOK true (flip 78) yv78 ws angular78) 47 1 = true := by decide +kernel
theorem yc78_48 : block (columnOK true (flip 78) yv78 ws angular78) 48 1 = true := by decide +kernel
theorem yc78_49 : block (columnOK true (flip 78) yv78 ws angular78) 49 1 = true := by decide +kernel
theorem yc78_50 : block (columnOK true (flip 78) yv78 ws angular78) 50 1 = true := by decide +kernel
theorem yc78_51 : block (columnOK true (flip 78) yv78 ws angular78) 51 1 = true := by decide +kernel
theorem yc78_52 : block (columnOK true (flip 78) yv78 ws angular78) 52 1 = true := by decide +kernel
theorem yc78_53 : block (columnOK true (flip 78) yv78 ws angular78) 53 1 = true := by decide +kernel
theorem yc78_54 : block (columnOK true (flip 78) yv78 ws angular78) 54 1 = true := by decide +kernel
theorem yc78_55 : block (columnOK true (flip 78) yv78 ws angular78) 55 1 = true := by decide +kernel
theorem yc78_56 : block (columnOK true (flip 78) yv78 ws angular78) 56 1 = true := by decide +kernel
theorem yc78_57 : block (columnOK true (flip 78) yv78 ws angular78) 57 1 = true := by decide +kernel
theorem yc78_58 : block (columnOK true (flip 78) yv78 ws angular78) 58 1 = true := by decide +kernel
theorem yc78_59 : block (columnOK true (flip 78) yv78 ws angular78) 59 1 = true := by decide +kernel
theorem yc78_60 : block (columnOK true (flip 78) yv78 ws angular78) 60 1 = true := by decide +kernel
theorem yc78 : every (columnOK true (flip 78) yv78 ws angular78) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc78_0 yc78_1 rfl rfl) yc78_2 rfl rfl) yc78_3 rfl rfl) yc78_4 rfl rfl) yc78_5 rfl rfl) yc78_6 rfl rfl) yc78_7 rfl rfl) yc78_8 rfl rfl) yc78_9 rfl rfl) yc78_10 rfl rfl) yc78_11 rfl rfl) yc78_12 rfl rfl) yc78_13 rfl rfl) yc78_14 rfl rfl) yc78_15 rfl rfl) yc78_16 rfl rfl) yc78_17 rfl rfl) yc78_18 rfl rfl) yc78_19 rfl rfl) yc78_20 rfl rfl) yc78_21 rfl rfl) yc78_22 rfl rfl) yc78_23 rfl rfl) yc78_24 rfl rfl) yc78_25 rfl rfl) yc78_26 rfl rfl) yc78_27 rfl rfl) yc78_28 rfl rfl) yc78_29 rfl rfl) yc78_30 rfl rfl) yc78_31 rfl rfl) yc78_32 rfl rfl) yc78_33 rfl rfl) yc78_34 rfl rfl) yc78_35 rfl rfl) yc78_36 rfl rfl) yc78_37 rfl rfl) yc78_38 rfl rfl) yc78_39 rfl rfl) yc78_40 rfl rfl) yc78_41 rfl rfl) yc78_42 rfl rfl) yc78_43 rfl rfl) yc78_44 rfl rfl) yc78_45 rfl rfl) yc78_46 rfl rfl) yc78_47 rfl rfl) yc78_48 rfl rfl) yc78_49 rfl rfl) yc78_50 rfl rfl) yc78_51 rfl rfl) yc78_52 rfl rfl) yc78_53 rfl rfl) yc78_54 rfl rfl) yc78_55 rfl rfl) yc78_56 rfl rfl) yc78_57 rfl rfl) yc78_58 rfl rfl) yc78_59 rfl rfl) yc78_60 rfl rfl)
theorem yl78 : link 1026 true (flip 78) (read b78) yv78 ws angular78 = true :=
  linkFull yt78 yc78 (by decide +kernel)
theorem mid78 : intermediateOK angular78 = true := by decide +kernel
theorem yc175_0 : block (columnOK true (flip 175) yv78 ws angular175) 0 1 = true := by decide +kernel
theorem yc175_1 : block (columnOK true (flip 175) yv78 ws angular175) 1 1 = true := by decide +kernel
theorem yc175_2 : block (columnOK true (flip 175) yv78 ws angular175) 2 1 = true := by decide +kernel
theorem yc175_3 : block (columnOK true (flip 175) yv78 ws angular175) 3 1 = true := by decide +kernel
theorem yc175_4 : block (columnOK true (flip 175) yv78 ws angular175) 4 1 = true := by decide +kernel
theorem yc175_5 : block (columnOK true (flip 175) yv78 ws angular175) 5 1 = true := by decide +kernel
theorem yc175_6 : block (columnOK true (flip 175) yv78 ws angular175) 6 1 = true := by decide +kernel
theorem yc175_7 : block (columnOK true (flip 175) yv78 ws angular175) 7 1 = true := by decide +kernel
theorem yc175_8 : block (columnOK true (flip 175) yv78 ws angular175) 8 1 = true := by decide +kernel
theorem yc175_9 : block (columnOK true (flip 175) yv78 ws angular175) 9 1 = true := by decide +kernel
theorem yc175_10 : block (columnOK true (flip 175) yv78 ws angular175) 10 1 = true := by decide +kernel
theorem yc175_11 : block (columnOK true (flip 175) yv78 ws angular175) 11 1 = true := by decide +kernel
theorem yc175_12 : block (columnOK true (flip 175) yv78 ws angular175) 12 1 = true := by decide +kernel
theorem yc175_13 : block (columnOK true (flip 175) yv78 ws angular175) 13 1 = true := by decide +kernel
theorem yc175_14 : block (columnOK true (flip 175) yv78 ws angular175) 14 1 = true := by decide +kernel
theorem yc175_15 : block (columnOK true (flip 175) yv78 ws angular175) 15 1 = true := by decide +kernel
theorem yc175_16 : block (columnOK true (flip 175) yv78 ws angular175) 16 1 = true := by decide +kernel
theorem yc175_17 : block (columnOK true (flip 175) yv78 ws angular175) 17 1 = true := by decide +kernel
theorem yc175_18 : block (columnOK true (flip 175) yv78 ws angular175) 18 1 = true := by decide +kernel
theorem yc175_19 : block (columnOK true (flip 175) yv78 ws angular175) 19 1 = true := by decide +kernel
theorem yc175_20 : block (columnOK true (flip 175) yv78 ws angular175) 20 1 = true := by decide +kernel
theorem yc175_21 : block (columnOK true (flip 175) yv78 ws angular175) 21 1 = true := by decide +kernel
theorem yc175_22 : block (columnOK true (flip 175) yv78 ws angular175) 22 1 = true := by decide +kernel
theorem yc175_23 : block (columnOK true (flip 175) yv78 ws angular175) 23 1 = true := by decide +kernel
theorem yc175_24 : block (columnOK true (flip 175) yv78 ws angular175) 24 1 = true := by decide +kernel
theorem yc175_25 : block (columnOK true (flip 175) yv78 ws angular175) 25 1 = true := by decide +kernel
theorem yc175_26 : block (columnOK true (flip 175) yv78 ws angular175) 26 1 = true := by decide +kernel
theorem yc175_27 : block (columnOK true (flip 175) yv78 ws angular175) 27 1 = true := by decide +kernel
theorem yc175_28 : block (columnOK true (flip 175) yv78 ws angular175) 28 1 = true := by decide +kernel
theorem yc175_29 : block (columnOK true (flip 175) yv78 ws angular175) 29 1 = true := by decide +kernel
theorem yc175_30 : block (columnOK true (flip 175) yv78 ws angular175) 30 1 = true := by decide +kernel
theorem yc175_31 : block (columnOK true (flip 175) yv78 ws angular175) 31 1 = true := by decide +kernel
theorem yc175_32 : block (columnOK true (flip 175) yv78 ws angular175) 32 1 = true := by decide +kernel
theorem yc175_33 : block (columnOK true (flip 175) yv78 ws angular175) 33 1 = true := by decide +kernel
theorem yc175_34 : block (columnOK true (flip 175) yv78 ws angular175) 34 1 = true := by decide +kernel
theorem yc175_35 : block (columnOK true (flip 175) yv78 ws angular175) 35 1 = true := by decide +kernel
theorem yc175_36 : block (columnOK true (flip 175) yv78 ws angular175) 36 1 = true := by decide +kernel
theorem yc175_37 : block (columnOK true (flip 175) yv78 ws angular175) 37 1 = true := by decide +kernel
theorem yc175_38 : block (columnOK true (flip 175) yv78 ws angular175) 38 1 = true := by decide +kernel
theorem yc175_39 : block (columnOK true (flip 175) yv78 ws angular175) 39 1 = true := by decide +kernel
theorem yc175_40 : block (columnOK true (flip 175) yv78 ws angular175) 40 1 = true := by decide +kernel
theorem yc175_41 : block (columnOK true (flip 175) yv78 ws angular175) 41 1 = true := by decide +kernel
theorem yc175_42 : block (columnOK true (flip 175) yv78 ws angular175) 42 1 = true := by decide +kernel
theorem yc175_43 : block (columnOK true (flip 175) yv78 ws angular175) 43 1 = true := by decide +kernel
theorem yc175_44 : block (columnOK true (flip 175) yv78 ws angular175) 44 1 = true := by decide +kernel
theorem yc175_45 : block (columnOK true (flip 175) yv78 ws angular175) 45 1 = true := by decide +kernel
theorem yc175_46 : block (columnOK true (flip 175) yv78 ws angular175) 46 1 = true := by decide +kernel
theorem yc175_47 : block (columnOK true (flip 175) yv78 ws angular175) 47 1 = true := by decide +kernel
theorem yc175_48 : block (columnOK true (flip 175) yv78 ws angular175) 48 1 = true := by decide +kernel
theorem yc175_49 : block (columnOK true (flip 175) yv78 ws angular175) 49 1 = true := by decide +kernel
theorem yc175_50 : block (columnOK true (flip 175) yv78 ws angular175) 50 1 = true := by decide +kernel
theorem yc175_51 : block (columnOK true (flip 175) yv78 ws angular175) 51 1 = true := by decide +kernel
theorem yc175_52 : block (columnOK true (flip 175) yv78 ws angular175) 52 1 = true := by decide +kernel
theorem yc175_53 : block (columnOK true (flip 175) yv78 ws angular175) 53 1 = true := by decide +kernel
theorem yc175_54 : block (columnOK true (flip 175) yv78 ws angular175) 54 1 = true := by decide +kernel
theorem yc175_55 : block (columnOK true (flip 175) yv78 ws angular175) 55 1 = true := by decide +kernel
theorem yc175_56 : block (columnOK true (flip 175) yv78 ws angular175) 56 1 = true := by decide +kernel
theorem yc175_57 : block (columnOK true (flip 175) yv78 ws angular175) 57 1 = true := by decide +kernel
theorem yc175_58 : block (columnOK true (flip 175) yv78 ws angular175) 58 1 = true := by decide +kernel
theorem yc175_59 : block (columnOK true (flip 175) yv78 ws angular175) 59 1 = true := by decide +kernel
theorem yc175_60 : block (columnOK true (flip 175) yv78 ws angular175) 60 1 = true := by decide +kernel
theorem yc175 : every (columnOK true (flip 175) yv78 ws angular175) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc175_0 yc175_1 rfl rfl) yc175_2 rfl rfl) yc175_3 rfl rfl) yc175_4 rfl rfl) yc175_5 rfl rfl) yc175_6 rfl rfl) yc175_7 rfl rfl) yc175_8 rfl rfl) yc175_9 rfl rfl) yc175_10 rfl rfl) yc175_11 rfl rfl) yc175_12 rfl rfl) yc175_13 rfl rfl) yc175_14 rfl rfl) yc175_15 rfl rfl) yc175_16 rfl rfl) yc175_17 rfl rfl) yc175_18 rfl rfl) yc175_19 rfl rfl) yc175_20 rfl rfl) yc175_21 rfl rfl) yc175_22 rfl rfl) yc175_23 rfl rfl) yc175_24 rfl rfl) yc175_25 rfl rfl) yc175_26 rfl rfl) yc175_27 rfl rfl) yc175_28 rfl rfl) yc175_29 rfl rfl) yc175_30 rfl rfl) yc175_31 rfl rfl) yc175_32 rfl rfl) yc175_33 rfl rfl) yc175_34 rfl rfl) yc175_35 rfl rfl) yc175_36 rfl rfl) yc175_37 rfl rfl) yc175_38 rfl rfl) yc175_39 rfl rfl) yc175_40 rfl rfl) yc175_41 rfl rfl) yc175_42 rfl rfl) yc175_43 rfl rfl) yc175_44 rfl rfl) yc175_45 rfl rfl) yc175_46 rfl rfl) yc175_47 rfl rfl) yc175_48 rfl rfl) yc175_49 rfl rfl) yc175_50 rfl rfl) yc175_51 rfl rfl) yc175_52 rfl rfl) yc175_53 rfl rfl) yc175_54 rfl rfl) yc175_55 rfl rfl) yc175_56 rfl rfl) yc175_57 rfl rfl) yc175_58 rfl rfl) yc175_59 rfl rfl) yc175_60 rfl rfl)
theorem yl175 : link 1026 true (flip 175) (read b78) yv78 ws angular175 = true :=
  linkFull yt78 yc175 (by decide +kernel)
theorem mid175 : intermediateOK angular175 = true := by decide +kernel
