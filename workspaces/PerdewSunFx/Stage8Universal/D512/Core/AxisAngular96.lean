import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a96 : Data := yReal 96
def b96 : Data := yImag 96
theorem yr96_0 : block (angChecks 96 a96 b96) 0 34 = true := angBlock_to_block 96 a96 b96 0 34 (by decide +kernel)
theorem yr96_1 : block (angChecks 96 a96 b96) 34 34 = true := angBlock_to_block 96 a96 b96 34 34 (by decide +kernel)
theorem yr96_2 : block (angChecks 96 a96 b96) 68 34 = true := angBlock_to_block 96 a96 b96 68 34 (by decide +kernel)
theorem yr96_3 : block (angChecks 96 a96 b96) 102 34 = true := angBlock_to_block 96 a96 b96 102 34 (by decide +kernel)
theorem yr96_4 : block (angChecks 96 a96 b96) 136 34 = true := angBlock_to_block 96 a96 b96 136 34 (by decide +kernel)
theorem yr96_5 : block (angChecks 96 a96 b96) 170 34 = true := angBlock_to_block 96 a96 b96 170 34 (by decide +kernel)
theorem yr96_6 : block (angChecks 96 a96 b96) 204 34 = true := angBlock_to_block 96 a96 b96 204 34 (by decide +kernel)
theorem yr96_7 : block (angChecks 96 a96 b96) 238 34 = true := angBlock_to_block 96 a96 b96 238 34 (by decide +kernel)
theorem yr96_8 : block (angChecks 96 a96 b96) 272 34 = true := angBlock_to_block 96 a96 b96 272 34 (by decide +kernel)
theorem yr96_9 : block (angChecks 96 a96 b96) 306 34 = true := angBlock_to_block 96 a96 b96 306 34 (by decide +kernel)
theorem yr96_10 : block (angChecks 96 a96 b96) 340 34 = true := angBlock_to_block 96 a96 b96 340 34 (by decide +kernel)
theorem yr96_11 : block (angChecks 96 a96 b96) 374 34 = true := angBlock_to_block 96 a96 b96 374 34 (by decide +kernel)
theorem yr96_12 : block (angChecks 96 a96 b96) 408 34 = true := angBlock_to_block 96 a96 b96 408 34 (by decide +kernel)
theorem yr96_13 : block (angChecks 96 a96 b96) 442 34 = true := angBlock_to_block 96 a96 b96 442 34 (by decide +kernel)
theorem yr96_14 : block (angChecks 96 a96 b96) 476 34 = true := angBlock_to_block 96 a96 b96 476 34 (by decide +kernel)
theorem yr96_15 : block (angChecks 96 a96 b96) 510 34 = true := angBlock_to_block 96 a96 b96 510 34 (by decide +kernel)
theorem yr96_16 : block (angChecks 96 a96 b96) 544 34 = true := angBlock_to_block 96 a96 b96 544 34 (by decide +kernel)
theorem yr96_17 : block (angChecks 96 a96 b96) 578 34 = true := angBlock_to_block 96 a96 b96 578 34 (by decide +kernel)
theorem yr96_18 : block (angChecks 96 a96 b96) 612 34 = true := angBlock_to_block 96 a96 b96 612 34 (by decide +kernel)
theorem yr96_19 : block (angChecks 96 a96 b96) 646 34 = true := angBlock_to_block 96 a96 b96 646 34 (by decide +kernel)
theorem yr96_20 : block (angChecks 96 a96 b96) 680 34 = true := angBlock_to_block 96 a96 b96 680 34 (by decide +kernel)
theorem yr96_21 : block (angChecks 96 a96 b96) 714 34 = true := angBlock_to_block 96 a96 b96 714 34 (by decide +kernel)
theorem yr96_22 : block (angChecks 96 a96 b96) 748 34 = true := angBlock_to_block 96 a96 b96 748 34 (by decide +kernel)
theorem yr96_23 : block (angChecks 96 a96 b96) 782 34 = true := angBlock_to_block 96 a96 b96 782 34 (by decide +kernel)
theorem yr96_24 : block (angChecks 96 a96 b96) 816 34 = true := angBlock_to_block 96 a96 b96 816 34 (by decide +kernel)
theorem yr96_25 : block (angChecks 96 a96 b96) 850 34 = true := angBlock_to_block 96 a96 b96 850 34 (by decide +kernel)
theorem yr96_26 : block (angChecks 96 a96 b96) 884 34 = true := angBlock_to_block 96 a96 b96 884 34 (by decide +kernel)
theorem yr96_27 : block (angChecks 96 a96 b96) 918 34 = true := angBlock_to_block 96 a96 b96 918 34 (by decide +kernel)
theorem yr96_28 : block (angChecks 96 a96 b96) 952 34 = true := angBlock_to_block 96 a96 b96 952 34 (by decide +kernel)
theorem yr96_29 : block (angChecks 96 a96 b96) 986 34 = true := angBlock_to_block 96 a96 b96 986 34 (by decide +kernel)
theorem yr96_30 : block (angChecks 96 a96 b96) 1020 6 = true := angBlock_to_block 96 a96 b96 1020 6 (by decide +kernel)
theorem yr96 : angularOK (ycell 96) (read a96) (read b96) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr96_0 yr96_1 rfl rfl) yr96_2 rfl rfl) yr96_3 rfl rfl) yr96_4 rfl rfl) yr96_5 rfl rfl) yr96_6 rfl rfl) yr96_7 rfl rfl) yr96_8 rfl rfl) yr96_9 rfl rfl) yr96_10 rfl rfl) yr96_11 rfl rfl) yr96_12 rfl rfl) yr96_13 rfl rfl) yr96_14 rfl rfl) yr96_15 rfl rfl) yr96_16 rfl rfl) yr96_17 rfl rfl) yr96_18 rfl rfl) yr96_19 rfl rfl) yr96_20 rfl rfl) yr96_21 rfl rfl) yr96_22 rfl rfl) yr96_23 rfl rfl) yr96_24 rfl rfl) yr96_25 rfl rfl) yr96_26 rfl rfl) yr96_27 rfl rfl) yr96_28 rfl rfl) yr96_29 rfl rfl) yr96_30 rfl rfl) (by decide +kernel)

def yv96 : PackedRows := yPacked 96
theorem yt96_0 : block (taylorOK (read b96) yv96) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 0 65 (by decide +kernel)
theorem yt96_1 : block (taylorOK (read b96) yv96) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 65 65 (by decide +kernel)
theorem yt96_2 : block (taylorOK (read b96) yv96) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 130 65 (by decide +kernel)
theorem yt96_3 : block (taylorOK (read b96) yv96) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 195 65 (by decide +kernel)
theorem yt96_4 : block (taylorOK (read b96) yv96) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 260 65 (by decide +kernel)
theorem yt96_5 : block (taylorOK (read b96) yv96) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 325 65 (by decide +kernel)
theorem yt96_6 : block (taylorOK (read b96) yv96) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 390 65 (by decide +kernel)
theorem yt96_7 : block (taylorOK (read b96) yv96) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 455 65 (by decide +kernel)
theorem yt96_8 : block (taylorOK (read b96) yv96) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 520 65 (by decide +kernel)
theorem yt96_9 : block (taylorOK (read b96) yv96) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 585 65 (by decide +kernel)
theorem yt96_10 : block (taylorOK (read b96) yv96) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 650 65 (by decide +kernel)
theorem yt96_11 : block (taylorOK (read b96) yv96) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 715 65 (by decide +kernel)
theorem yt96_12 : block (taylorOK (read b96) yv96) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 780 65 (by decide +kernel)
theorem yt96_13 : block (taylorOK (read b96) yv96) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 845 65 (by decide +kernel)
theorem yt96_14 : block (taylorOK (read b96) yv96) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 910 65 (by decide +kernel)
theorem yt96_15 : block (taylorOK (read b96) yv96) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b96 yv96 975 51 (by decide +kernel)
theorem yt96 : every (taylorOK (read b96) yv96) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt96_0 yt96_1 rfl rfl) yt96_2 rfl rfl) yt96_3 rfl rfl) yt96_4 rfl rfl) yt96_5 rfl rfl) yt96_6 rfl rfl) yt96_7 rfl rfl) yt96_8 rfl rfl) yt96_9 rfl rfl) yt96_10 rfl rfl) yt96_11 rfl rfl) yt96_12 rfl rfl) yt96_13 rfl rfl) yt96_14 rfl rfl) yt96_15 rfl rfl)
theorem yc96_0 : block (columnOK true (flip 96) yv96 ws angular96) 0 1 = true := by decide +kernel
theorem yc96_1 : block (columnOK true (flip 96) yv96 ws angular96) 1 1 = true := by decide +kernel
theorem yc96_2 : block (columnOK true (flip 96) yv96 ws angular96) 2 1 = true := by decide +kernel
theorem yc96_3 : block (columnOK true (flip 96) yv96 ws angular96) 3 1 = true := by decide +kernel
theorem yc96_4 : block (columnOK true (flip 96) yv96 ws angular96) 4 1 = true := by decide +kernel
theorem yc96_5 : block (columnOK true (flip 96) yv96 ws angular96) 5 1 = true := by decide +kernel
theorem yc96_6 : block (columnOK true (flip 96) yv96 ws angular96) 6 1 = true := by decide +kernel
theorem yc96_7 : block (columnOK true (flip 96) yv96 ws angular96) 7 1 = true := by decide +kernel
theorem yc96_8 : block (columnOK true (flip 96) yv96 ws angular96) 8 1 = true := by decide +kernel
theorem yc96_9 : block (columnOK true (flip 96) yv96 ws angular96) 9 1 = true := by decide +kernel
theorem yc96_10 : block (columnOK true (flip 96) yv96 ws angular96) 10 1 = true := by decide +kernel
theorem yc96_11 : block (columnOK true (flip 96) yv96 ws angular96) 11 1 = true := by decide +kernel
theorem yc96_12 : block (columnOK true (flip 96) yv96 ws angular96) 12 1 = true := by decide +kernel
theorem yc96_13 : block (columnOK true (flip 96) yv96 ws angular96) 13 1 = true := by decide +kernel
theorem yc96_14 : block (columnOK true (flip 96) yv96 ws angular96) 14 1 = true := by decide +kernel
theorem yc96_15 : block (columnOK true (flip 96) yv96 ws angular96) 15 1 = true := by decide +kernel
theorem yc96_16 : block (columnOK true (flip 96) yv96 ws angular96) 16 1 = true := by decide +kernel
theorem yc96_17 : block (columnOK true (flip 96) yv96 ws angular96) 17 1 = true := by decide +kernel
theorem yc96_18 : block (columnOK true (flip 96) yv96 ws angular96) 18 1 = true := by decide +kernel
theorem yc96_19 : block (columnOK true (flip 96) yv96 ws angular96) 19 1 = true := by decide +kernel
theorem yc96_20 : block (columnOK true (flip 96) yv96 ws angular96) 20 1 = true := by decide +kernel
theorem yc96_21 : block (columnOK true (flip 96) yv96 ws angular96) 21 1 = true := by decide +kernel
theorem yc96_22 : block (columnOK true (flip 96) yv96 ws angular96) 22 1 = true := by decide +kernel
theorem yc96_23 : block (columnOK true (flip 96) yv96 ws angular96) 23 1 = true := by decide +kernel
theorem yc96_24 : block (columnOK true (flip 96) yv96 ws angular96) 24 1 = true := by decide +kernel
theorem yc96_25 : block (columnOK true (flip 96) yv96 ws angular96) 25 1 = true := by decide +kernel
theorem yc96_26 : block (columnOK true (flip 96) yv96 ws angular96) 26 1 = true := by decide +kernel
theorem yc96_27 : block (columnOK true (flip 96) yv96 ws angular96) 27 1 = true := by decide +kernel
theorem yc96_28 : block (columnOK true (flip 96) yv96 ws angular96) 28 1 = true := by decide +kernel
theorem yc96_29 : block (columnOK true (flip 96) yv96 ws angular96) 29 1 = true := by decide +kernel
theorem yc96_30 : block (columnOK true (flip 96) yv96 ws angular96) 30 1 = true := by decide +kernel
theorem yc96_31 : block (columnOK true (flip 96) yv96 ws angular96) 31 1 = true := by decide +kernel
theorem yc96_32 : block (columnOK true (flip 96) yv96 ws angular96) 32 1 = true := by decide +kernel
theorem yc96_33 : block (columnOK true (flip 96) yv96 ws angular96) 33 1 = true := by decide +kernel
theorem yc96_34 : block (columnOK true (flip 96) yv96 ws angular96) 34 1 = true := by decide +kernel
theorem yc96_35 : block (columnOK true (flip 96) yv96 ws angular96) 35 1 = true := by decide +kernel
theorem yc96_36 : block (columnOK true (flip 96) yv96 ws angular96) 36 1 = true := by decide +kernel
theorem yc96_37 : block (columnOK true (flip 96) yv96 ws angular96) 37 1 = true := by decide +kernel
theorem yc96_38 : block (columnOK true (flip 96) yv96 ws angular96) 38 1 = true := by decide +kernel
theorem yc96_39 : block (columnOK true (flip 96) yv96 ws angular96) 39 1 = true := by decide +kernel
theorem yc96_40 : block (columnOK true (flip 96) yv96 ws angular96) 40 1 = true := by decide +kernel
theorem yc96_41 : block (columnOK true (flip 96) yv96 ws angular96) 41 1 = true := by decide +kernel
theorem yc96_42 : block (columnOK true (flip 96) yv96 ws angular96) 42 1 = true := by decide +kernel
theorem yc96_43 : block (columnOK true (flip 96) yv96 ws angular96) 43 1 = true := by decide +kernel
theorem yc96_44 : block (columnOK true (flip 96) yv96 ws angular96) 44 1 = true := by decide +kernel
theorem yc96_45 : block (columnOK true (flip 96) yv96 ws angular96) 45 1 = true := by decide +kernel
theorem yc96_46 : block (columnOK true (flip 96) yv96 ws angular96) 46 1 = true := by decide +kernel
theorem yc96_47 : block (columnOK true (flip 96) yv96 ws angular96) 47 1 = true := by decide +kernel
theorem yc96_48 : block (columnOK true (flip 96) yv96 ws angular96) 48 1 = true := by decide +kernel
theorem yc96_49 : block (columnOK true (flip 96) yv96 ws angular96) 49 1 = true := by decide +kernel
theorem yc96_50 : block (columnOK true (flip 96) yv96 ws angular96) 50 1 = true := by decide +kernel
theorem yc96_51 : block (columnOK true (flip 96) yv96 ws angular96) 51 1 = true := by decide +kernel
theorem yc96_52 : block (columnOK true (flip 96) yv96 ws angular96) 52 1 = true := by decide +kernel
theorem yc96_53 : block (columnOK true (flip 96) yv96 ws angular96) 53 1 = true := by decide +kernel
theorem yc96_54 : block (columnOK true (flip 96) yv96 ws angular96) 54 1 = true := by decide +kernel
theorem yc96_55 : block (columnOK true (flip 96) yv96 ws angular96) 55 1 = true := by decide +kernel
theorem yc96_56 : block (columnOK true (flip 96) yv96 ws angular96) 56 1 = true := by decide +kernel
theorem yc96_57 : block (columnOK true (flip 96) yv96 ws angular96) 57 1 = true := by decide +kernel
theorem yc96_58 : block (columnOK true (flip 96) yv96 ws angular96) 58 1 = true := by decide +kernel
theorem yc96_59 : block (columnOK true (flip 96) yv96 ws angular96) 59 1 = true := by decide +kernel
theorem yc96_60 : block (columnOK true (flip 96) yv96 ws angular96) 60 1 = true := by decide +kernel
theorem yc96 : every (columnOK true (flip 96) yv96 ws angular96) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc96_0 yc96_1 rfl rfl) yc96_2 rfl rfl) yc96_3 rfl rfl) yc96_4 rfl rfl) yc96_5 rfl rfl) yc96_6 rfl rfl) yc96_7 rfl rfl) yc96_8 rfl rfl) yc96_9 rfl rfl) yc96_10 rfl rfl) yc96_11 rfl rfl) yc96_12 rfl rfl) yc96_13 rfl rfl) yc96_14 rfl rfl) yc96_15 rfl rfl) yc96_16 rfl rfl) yc96_17 rfl rfl) yc96_18 rfl rfl) yc96_19 rfl rfl) yc96_20 rfl rfl) yc96_21 rfl rfl) yc96_22 rfl rfl) yc96_23 rfl rfl) yc96_24 rfl rfl) yc96_25 rfl rfl) yc96_26 rfl rfl) yc96_27 rfl rfl) yc96_28 rfl rfl) yc96_29 rfl rfl) yc96_30 rfl rfl) yc96_31 rfl rfl) yc96_32 rfl rfl) yc96_33 rfl rfl) yc96_34 rfl rfl) yc96_35 rfl rfl) yc96_36 rfl rfl) yc96_37 rfl rfl) yc96_38 rfl rfl) yc96_39 rfl rfl) yc96_40 rfl rfl) yc96_41 rfl rfl) yc96_42 rfl rfl) yc96_43 rfl rfl) yc96_44 rfl rfl) yc96_45 rfl rfl) yc96_46 rfl rfl) yc96_47 rfl rfl) yc96_48 rfl rfl) yc96_49 rfl rfl) yc96_50 rfl rfl) yc96_51 rfl rfl) yc96_52 rfl rfl) yc96_53 rfl rfl) yc96_54 rfl rfl) yc96_55 rfl rfl) yc96_56 rfl rfl) yc96_57 rfl rfl) yc96_58 rfl rfl) yc96_59 rfl rfl) yc96_60 rfl rfl)
theorem yl96 : link 1026 true (flip 96) (read b96) yv96 ws angular96 = true :=
  linkFull yt96 yc96 (by decide +kernel)
theorem mid96 : intermediateOK angular96 = true := by decide +kernel
theorem yc193_0 : block (columnOK true (flip 193) yv96 ws angular193) 0 1 = true := by decide +kernel
theorem yc193_1 : block (columnOK true (flip 193) yv96 ws angular193) 1 1 = true := by decide +kernel
theorem yc193_2 : block (columnOK true (flip 193) yv96 ws angular193) 2 1 = true := by decide +kernel
theorem yc193_3 : block (columnOK true (flip 193) yv96 ws angular193) 3 1 = true := by decide +kernel
theorem yc193_4 : block (columnOK true (flip 193) yv96 ws angular193) 4 1 = true := by decide +kernel
theorem yc193_5 : block (columnOK true (flip 193) yv96 ws angular193) 5 1 = true := by decide +kernel
theorem yc193_6 : block (columnOK true (flip 193) yv96 ws angular193) 6 1 = true := by decide +kernel
theorem yc193_7 : block (columnOK true (flip 193) yv96 ws angular193) 7 1 = true := by decide +kernel
theorem yc193_8 : block (columnOK true (flip 193) yv96 ws angular193) 8 1 = true := by decide +kernel
theorem yc193_9 : block (columnOK true (flip 193) yv96 ws angular193) 9 1 = true := by decide +kernel
theorem yc193_10 : block (columnOK true (flip 193) yv96 ws angular193) 10 1 = true := by decide +kernel
theorem yc193_11 : block (columnOK true (flip 193) yv96 ws angular193) 11 1 = true := by decide +kernel
theorem yc193_12 : block (columnOK true (flip 193) yv96 ws angular193) 12 1 = true := by decide +kernel
theorem yc193_13 : block (columnOK true (flip 193) yv96 ws angular193) 13 1 = true := by decide +kernel
theorem yc193_14 : block (columnOK true (flip 193) yv96 ws angular193) 14 1 = true := by decide +kernel
theorem yc193_15 : block (columnOK true (flip 193) yv96 ws angular193) 15 1 = true := by decide +kernel
theorem yc193_16 : block (columnOK true (flip 193) yv96 ws angular193) 16 1 = true := by decide +kernel
theorem yc193_17 : block (columnOK true (flip 193) yv96 ws angular193) 17 1 = true := by decide +kernel
theorem yc193_18 : block (columnOK true (flip 193) yv96 ws angular193) 18 1 = true := by decide +kernel
theorem yc193_19 : block (columnOK true (flip 193) yv96 ws angular193) 19 1 = true := by decide +kernel
theorem yc193_20 : block (columnOK true (flip 193) yv96 ws angular193) 20 1 = true := by decide +kernel
theorem yc193_21 : block (columnOK true (flip 193) yv96 ws angular193) 21 1 = true := by decide +kernel
theorem yc193_22 : block (columnOK true (flip 193) yv96 ws angular193) 22 1 = true := by decide +kernel
theorem yc193_23 : block (columnOK true (flip 193) yv96 ws angular193) 23 1 = true := by decide +kernel
theorem yc193_24 : block (columnOK true (flip 193) yv96 ws angular193) 24 1 = true := by decide +kernel
theorem yc193_25 : block (columnOK true (flip 193) yv96 ws angular193) 25 1 = true := by decide +kernel
theorem yc193_26 : block (columnOK true (flip 193) yv96 ws angular193) 26 1 = true := by decide +kernel
theorem yc193_27 : block (columnOK true (flip 193) yv96 ws angular193) 27 1 = true := by decide +kernel
theorem yc193_28 : block (columnOK true (flip 193) yv96 ws angular193) 28 1 = true := by decide +kernel
theorem yc193_29 : block (columnOK true (flip 193) yv96 ws angular193) 29 1 = true := by decide +kernel
theorem yc193_30 : block (columnOK true (flip 193) yv96 ws angular193) 30 1 = true := by decide +kernel
theorem yc193_31 : block (columnOK true (flip 193) yv96 ws angular193) 31 1 = true := by decide +kernel
theorem yc193_32 : block (columnOK true (flip 193) yv96 ws angular193) 32 1 = true := by decide +kernel
theorem yc193_33 : block (columnOK true (flip 193) yv96 ws angular193) 33 1 = true := by decide +kernel
theorem yc193_34 : block (columnOK true (flip 193) yv96 ws angular193) 34 1 = true := by decide +kernel
theorem yc193_35 : block (columnOK true (flip 193) yv96 ws angular193) 35 1 = true := by decide +kernel
theorem yc193_36 : block (columnOK true (flip 193) yv96 ws angular193) 36 1 = true := by decide +kernel
theorem yc193_37 : block (columnOK true (flip 193) yv96 ws angular193) 37 1 = true := by decide +kernel
theorem yc193_38 : block (columnOK true (flip 193) yv96 ws angular193) 38 1 = true := by decide +kernel
theorem yc193_39 : block (columnOK true (flip 193) yv96 ws angular193) 39 1 = true := by decide +kernel
theorem yc193_40 : block (columnOK true (flip 193) yv96 ws angular193) 40 1 = true := by decide +kernel
theorem yc193_41 : block (columnOK true (flip 193) yv96 ws angular193) 41 1 = true := by decide +kernel
theorem yc193_42 : block (columnOK true (flip 193) yv96 ws angular193) 42 1 = true := by decide +kernel
theorem yc193_43 : block (columnOK true (flip 193) yv96 ws angular193) 43 1 = true := by decide +kernel
theorem yc193_44 : block (columnOK true (flip 193) yv96 ws angular193) 44 1 = true := by decide +kernel
theorem yc193_45 : block (columnOK true (flip 193) yv96 ws angular193) 45 1 = true := by decide +kernel
theorem yc193_46 : block (columnOK true (flip 193) yv96 ws angular193) 46 1 = true := by decide +kernel
theorem yc193_47 : block (columnOK true (flip 193) yv96 ws angular193) 47 1 = true := by decide +kernel
theorem yc193_48 : block (columnOK true (flip 193) yv96 ws angular193) 48 1 = true := by decide +kernel
theorem yc193_49 : block (columnOK true (flip 193) yv96 ws angular193) 49 1 = true := by decide +kernel
theorem yc193_50 : block (columnOK true (flip 193) yv96 ws angular193) 50 1 = true := by decide +kernel
theorem yc193_51 : block (columnOK true (flip 193) yv96 ws angular193) 51 1 = true := by decide +kernel
theorem yc193_52 : block (columnOK true (flip 193) yv96 ws angular193) 52 1 = true := by decide +kernel
theorem yc193_53 : block (columnOK true (flip 193) yv96 ws angular193) 53 1 = true := by decide +kernel
theorem yc193_54 : block (columnOK true (flip 193) yv96 ws angular193) 54 1 = true := by decide +kernel
theorem yc193_55 : block (columnOK true (flip 193) yv96 ws angular193) 55 1 = true := by decide +kernel
theorem yc193_56 : block (columnOK true (flip 193) yv96 ws angular193) 56 1 = true := by decide +kernel
theorem yc193_57 : block (columnOK true (flip 193) yv96 ws angular193) 57 1 = true := by decide +kernel
theorem yc193_58 : block (columnOK true (flip 193) yv96 ws angular193) 58 1 = true := by decide +kernel
theorem yc193_59 : block (columnOK true (flip 193) yv96 ws angular193) 59 1 = true := by decide +kernel
theorem yc193_60 : block (columnOK true (flip 193) yv96 ws angular193) 60 1 = true := by decide +kernel
theorem yc193 : every (columnOK true (flip 193) yv96 ws angular193) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc193_0 yc193_1 rfl rfl) yc193_2 rfl rfl) yc193_3 rfl rfl) yc193_4 rfl rfl) yc193_5 rfl rfl) yc193_6 rfl rfl) yc193_7 rfl rfl) yc193_8 rfl rfl) yc193_9 rfl rfl) yc193_10 rfl rfl) yc193_11 rfl rfl) yc193_12 rfl rfl) yc193_13 rfl rfl) yc193_14 rfl rfl) yc193_15 rfl rfl) yc193_16 rfl rfl) yc193_17 rfl rfl) yc193_18 rfl rfl) yc193_19 rfl rfl) yc193_20 rfl rfl) yc193_21 rfl rfl) yc193_22 rfl rfl) yc193_23 rfl rfl) yc193_24 rfl rfl) yc193_25 rfl rfl) yc193_26 rfl rfl) yc193_27 rfl rfl) yc193_28 rfl rfl) yc193_29 rfl rfl) yc193_30 rfl rfl) yc193_31 rfl rfl) yc193_32 rfl rfl) yc193_33 rfl rfl) yc193_34 rfl rfl) yc193_35 rfl rfl) yc193_36 rfl rfl) yc193_37 rfl rfl) yc193_38 rfl rfl) yc193_39 rfl rfl) yc193_40 rfl rfl) yc193_41 rfl rfl) yc193_42 rfl rfl) yc193_43 rfl rfl) yc193_44 rfl rfl) yc193_45 rfl rfl) yc193_46 rfl rfl) yc193_47 rfl rfl) yc193_48 rfl rfl) yc193_49 rfl rfl) yc193_50 rfl rfl) yc193_51 rfl rfl) yc193_52 rfl rfl) yc193_53 rfl rfl) yc193_54 rfl rfl) yc193_55 rfl rfl) yc193_56 rfl rfl) yc193_57 rfl rfl) yc193_58 rfl rfl) yc193_59 rfl rfl) yc193_60 rfl rfl)
theorem yl193 : link 1026 true (flip 193) (read b96) yv96 ws angular193 = true :=
  linkFull yt96 yc193 (by decide +kernel)
theorem mid193 : intermediateOK angular193 = true := by decide +kernel
