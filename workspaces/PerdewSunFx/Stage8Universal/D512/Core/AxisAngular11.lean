import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a11 : Data := yReal 11
def b11 : Data := yImag 11
theorem yr11_0 : block (angChecks 11 a11 b11) 0 34 = true := angBlock_to_block 11 a11 b11 0 34 (by decide +kernel)
theorem yr11_1 : block (angChecks 11 a11 b11) 34 34 = true := angBlock_to_block 11 a11 b11 34 34 (by decide +kernel)
theorem yr11_2 : block (angChecks 11 a11 b11) 68 34 = true := angBlock_to_block 11 a11 b11 68 34 (by decide +kernel)
theorem yr11_3 : block (angChecks 11 a11 b11) 102 34 = true := angBlock_to_block 11 a11 b11 102 34 (by decide +kernel)
theorem yr11_4 : block (angChecks 11 a11 b11) 136 34 = true := angBlock_to_block 11 a11 b11 136 34 (by decide +kernel)
theorem yr11_5 : block (angChecks 11 a11 b11) 170 34 = true := angBlock_to_block 11 a11 b11 170 34 (by decide +kernel)
theorem yr11_6 : block (angChecks 11 a11 b11) 204 34 = true := angBlock_to_block 11 a11 b11 204 34 (by decide +kernel)
theorem yr11_7 : block (angChecks 11 a11 b11) 238 34 = true := angBlock_to_block 11 a11 b11 238 34 (by decide +kernel)
theorem yr11_8 : block (angChecks 11 a11 b11) 272 34 = true := angBlock_to_block 11 a11 b11 272 34 (by decide +kernel)
theorem yr11_9 : block (angChecks 11 a11 b11) 306 34 = true := angBlock_to_block 11 a11 b11 306 34 (by decide +kernel)
theorem yr11_10 : block (angChecks 11 a11 b11) 340 34 = true := angBlock_to_block 11 a11 b11 340 34 (by decide +kernel)
theorem yr11_11 : block (angChecks 11 a11 b11) 374 34 = true := angBlock_to_block 11 a11 b11 374 34 (by decide +kernel)
theorem yr11_12 : block (angChecks 11 a11 b11) 408 34 = true := angBlock_to_block 11 a11 b11 408 34 (by decide +kernel)
theorem yr11_13 : block (angChecks 11 a11 b11) 442 34 = true := angBlock_to_block 11 a11 b11 442 34 (by decide +kernel)
theorem yr11_14 : block (angChecks 11 a11 b11) 476 34 = true := angBlock_to_block 11 a11 b11 476 34 (by decide +kernel)
theorem yr11_15 : block (angChecks 11 a11 b11) 510 34 = true := angBlock_to_block 11 a11 b11 510 34 (by decide +kernel)
theorem yr11_16 : block (angChecks 11 a11 b11) 544 34 = true := angBlock_to_block 11 a11 b11 544 34 (by decide +kernel)
theorem yr11_17 : block (angChecks 11 a11 b11) 578 34 = true := angBlock_to_block 11 a11 b11 578 34 (by decide +kernel)
theorem yr11_18 : block (angChecks 11 a11 b11) 612 34 = true := angBlock_to_block 11 a11 b11 612 34 (by decide +kernel)
theorem yr11_19 : block (angChecks 11 a11 b11) 646 34 = true := angBlock_to_block 11 a11 b11 646 34 (by decide +kernel)
theorem yr11_20 : block (angChecks 11 a11 b11) 680 34 = true := angBlock_to_block 11 a11 b11 680 34 (by decide +kernel)
theorem yr11_21 : block (angChecks 11 a11 b11) 714 34 = true := angBlock_to_block 11 a11 b11 714 34 (by decide +kernel)
theorem yr11_22 : block (angChecks 11 a11 b11) 748 34 = true := angBlock_to_block 11 a11 b11 748 34 (by decide +kernel)
theorem yr11_23 : block (angChecks 11 a11 b11) 782 34 = true := angBlock_to_block 11 a11 b11 782 34 (by decide +kernel)
theorem yr11_24 : block (angChecks 11 a11 b11) 816 34 = true := angBlock_to_block 11 a11 b11 816 34 (by decide +kernel)
theorem yr11_25 : block (angChecks 11 a11 b11) 850 34 = true := angBlock_to_block 11 a11 b11 850 34 (by decide +kernel)
theorem yr11_26 : block (angChecks 11 a11 b11) 884 34 = true := angBlock_to_block 11 a11 b11 884 34 (by decide +kernel)
theorem yr11_27 : block (angChecks 11 a11 b11) 918 34 = true := angBlock_to_block 11 a11 b11 918 34 (by decide +kernel)
theorem yr11_28 : block (angChecks 11 a11 b11) 952 34 = true := angBlock_to_block 11 a11 b11 952 34 (by decide +kernel)
theorem yr11_29 : block (angChecks 11 a11 b11) 986 34 = true := angBlock_to_block 11 a11 b11 986 34 (by decide +kernel)
theorem yr11_30 : block (angChecks 11 a11 b11) 1020 6 = true := angBlock_to_block 11 a11 b11 1020 6 (by decide +kernel)
theorem yr11 : angularOK (ycell 11) (read a11) (read b11) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr11_0 yr11_1 rfl rfl) yr11_2 rfl rfl) yr11_3 rfl rfl) yr11_4 rfl rfl) yr11_5 rfl rfl) yr11_6 rfl rfl) yr11_7 rfl rfl) yr11_8 rfl rfl) yr11_9 rfl rfl) yr11_10 rfl rfl) yr11_11 rfl rfl) yr11_12 rfl rfl) yr11_13 rfl rfl) yr11_14 rfl rfl) yr11_15 rfl rfl) yr11_16 rfl rfl) yr11_17 rfl rfl) yr11_18 rfl rfl) yr11_19 rfl rfl) yr11_20 rfl rfl) yr11_21 rfl rfl) yr11_22 rfl rfl) yr11_23 rfl rfl) yr11_24 rfl rfl) yr11_25 rfl rfl) yr11_26 rfl rfl) yr11_27 rfl rfl) yr11_28 rfl rfl) yr11_29 rfl rfl) yr11_30 rfl rfl) (by decide +kernel)

def yv11 : PackedRows := yPacked 11
theorem yt11_0 : block (taylorOK (read b11) yv11) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 0 65 (by decide +kernel)
theorem yt11_1 : block (taylorOK (read b11) yv11) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 65 65 (by decide +kernel)
theorem yt11_2 : block (taylorOK (read b11) yv11) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 130 65 (by decide +kernel)
theorem yt11_3 : block (taylorOK (read b11) yv11) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 195 65 (by decide +kernel)
theorem yt11_4 : block (taylorOK (read b11) yv11) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 260 65 (by decide +kernel)
theorem yt11_5 : block (taylorOK (read b11) yv11) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 325 65 (by decide +kernel)
theorem yt11_6 : block (taylorOK (read b11) yv11) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 390 65 (by decide +kernel)
theorem yt11_7 : block (taylorOK (read b11) yv11) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 455 65 (by decide +kernel)
theorem yt11_8 : block (taylorOK (read b11) yv11) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 520 65 (by decide +kernel)
theorem yt11_9 : block (taylorOK (read b11) yv11) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 585 65 (by decide +kernel)
theorem yt11_10 : block (taylorOK (read b11) yv11) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 650 65 (by decide +kernel)
theorem yt11_11 : block (taylorOK (read b11) yv11) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 715 65 (by decide +kernel)
theorem yt11_12 : block (taylorOK (read b11) yv11) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 780 65 (by decide +kernel)
theorem yt11_13 : block (taylorOK (read b11) yv11) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 845 65 (by decide +kernel)
theorem yt11_14 : block (taylorOK (read b11) yv11) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 910 65 (by decide +kernel)
theorem yt11_15 : block (taylorOK (read b11) yv11) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b11 yv11 975 51 (by decide +kernel)
theorem yt11 : every (taylorOK (read b11) yv11) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt11_0 yt11_1 rfl rfl) yt11_2 rfl rfl) yt11_3 rfl rfl) yt11_4 rfl rfl) yt11_5 rfl rfl) yt11_6 rfl rfl) yt11_7 rfl rfl) yt11_8 rfl rfl) yt11_9 rfl rfl) yt11_10 rfl rfl) yt11_11 rfl rfl) yt11_12 rfl rfl) yt11_13 rfl rfl) yt11_14 rfl rfl) yt11_15 rfl rfl)
theorem yc11_0 : block (columnOK true (flip 11) yv11 ws angular11) 0 1 = true := by decide +kernel
theorem yc11_1 : block (columnOK true (flip 11) yv11 ws angular11) 1 1 = true := by decide +kernel
theorem yc11_2 : block (columnOK true (flip 11) yv11 ws angular11) 2 1 = true := by decide +kernel
theorem yc11_3 : block (columnOK true (flip 11) yv11 ws angular11) 3 1 = true := by decide +kernel
theorem yc11_4 : block (columnOK true (flip 11) yv11 ws angular11) 4 1 = true := by decide +kernel
theorem yc11_5 : block (columnOK true (flip 11) yv11 ws angular11) 5 1 = true := by decide +kernel
theorem yc11_6 : block (columnOK true (flip 11) yv11 ws angular11) 6 1 = true := by decide +kernel
theorem yc11_7 : block (columnOK true (flip 11) yv11 ws angular11) 7 1 = true := by decide +kernel
theorem yc11_8 : block (columnOK true (flip 11) yv11 ws angular11) 8 1 = true := by decide +kernel
theorem yc11_9 : block (columnOK true (flip 11) yv11 ws angular11) 9 1 = true := by decide +kernel
theorem yc11_10 : block (columnOK true (flip 11) yv11 ws angular11) 10 1 = true := by decide +kernel
theorem yc11_11 : block (columnOK true (flip 11) yv11 ws angular11) 11 1 = true := by decide +kernel
theorem yc11_12 : block (columnOK true (flip 11) yv11 ws angular11) 12 1 = true := by decide +kernel
theorem yc11_13 : block (columnOK true (flip 11) yv11 ws angular11) 13 1 = true := by decide +kernel
theorem yc11_14 : block (columnOK true (flip 11) yv11 ws angular11) 14 1 = true := by decide +kernel
theorem yc11_15 : block (columnOK true (flip 11) yv11 ws angular11) 15 1 = true := by decide +kernel
theorem yc11_16 : block (columnOK true (flip 11) yv11 ws angular11) 16 1 = true := by decide +kernel
theorem yc11_17 : block (columnOK true (flip 11) yv11 ws angular11) 17 1 = true := by decide +kernel
theorem yc11_18 : block (columnOK true (flip 11) yv11 ws angular11) 18 1 = true := by decide +kernel
theorem yc11_19 : block (columnOK true (flip 11) yv11 ws angular11) 19 1 = true := by decide +kernel
theorem yc11_20 : block (columnOK true (flip 11) yv11 ws angular11) 20 1 = true := by decide +kernel
theorem yc11_21 : block (columnOK true (flip 11) yv11 ws angular11) 21 1 = true := by decide +kernel
theorem yc11_22 : block (columnOK true (flip 11) yv11 ws angular11) 22 1 = true := by decide +kernel
theorem yc11_23 : block (columnOK true (flip 11) yv11 ws angular11) 23 1 = true := by decide +kernel
theorem yc11_24 : block (columnOK true (flip 11) yv11 ws angular11) 24 1 = true := by decide +kernel
theorem yc11_25 : block (columnOK true (flip 11) yv11 ws angular11) 25 1 = true := by decide +kernel
theorem yc11_26 : block (columnOK true (flip 11) yv11 ws angular11) 26 1 = true := by decide +kernel
theorem yc11_27 : block (columnOK true (flip 11) yv11 ws angular11) 27 1 = true := by decide +kernel
theorem yc11_28 : block (columnOK true (flip 11) yv11 ws angular11) 28 1 = true := by decide +kernel
theorem yc11_29 : block (columnOK true (flip 11) yv11 ws angular11) 29 1 = true := by decide +kernel
theorem yc11_30 : block (columnOK true (flip 11) yv11 ws angular11) 30 1 = true := by decide +kernel
theorem yc11_31 : block (columnOK true (flip 11) yv11 ws angular11) 31 1 = true := by decide +kernel
theorem yc11_32 : block (columnOK true (flip 11) yv11 ws angular11) 32 1 = true := by decide +kernel
theorem yc11_33 : block (columnOK true (flip 11) yv11 ws angular11) 33 1 = true := by decide +kernel
theorem yc11_34 : block (columnOK true (flip 11) yv11 ws angular11) 34 1 = true := by decide +kernel
theorem yc11_35 : block (columnOK true (flip 11) yv11 ws angular11) 35 1 = true := by decide +kernel
theorem yc11_36 : block (columnOK true (flip 11) yv11 ws angular11) 36 1 = true := by decide +kernel
theorem yc11_37 : block (columnOK true (flip 11) yv11 ws angular11) 37 1 = true := by decide +kernel
theorem yc11_38 : block (columnOK true (flip 11) yv11 ws angular11) 38 1 = true := by decide +kernel
theorem yc11_39 : block (columnOK true (flip 11) yv11 ws angular11) 39 1 = true := by decide +kernel
theorem yc11_40 : block (columnOK true (flip 11) yv11 ws angular11) 40 1 = true := by decide +kernel
theorem yc11_41 : block (columnOK true (flip 11) yv11 ws angular11) 41 1 = true := by decide +kernel
theorem yc11_42 : block (columnOK true (flip 11) yv11 ws angular11) 42 1 = true := by decide +kernel
theorem yc11_43 : block (columnOK true (flip 11) yv11 ws angular11) 43 1 = true := by decide +kernel
theorem yc11_44 : block (columnOK true (flip 11) yv11 ws angular11) 44 1 = true := by decide +kernel
theorem yc11_45 : block (columnOK true (flip 11) yv11 ws angular11) 45 1 = true := by decide +kernel
theorem yc11_46 : block (columnOK true (flip 11) yv11 ws angular11) 46 1 = true := by decide +kernel
theorem yc11_47 : block (columnOK true (flip 11) yv11 ws angular11) 47 1 = true := by decide +kernel
theorem yc11_48 : block (columnOK true (flip 11) yv11 ws angular11) 48 1 = true := by decide +kernel
theorem yc11_49 : block (columnOK true (flip 11) yv11 ws angular11) 49 1 = true := by decide +kernel
theorem yc11_50 : block (columnOK true (flip 11) yv11 ws angular11) 50 1 = true := by decide +kernel
theorem yc11_51 : block (columnOK true (flip 11) yv11 ws angular11) 51 1 = true := by decide +kernel
theorem yc11_52 : block (columnOK true (flip 11) yv11 ws angular11) 52 1 = true := by decide +kernel
theorem yc11_53 : block (columnOK true (flip 11) yv11 ws angular11) 53 1 = true := by decide +kernel
theorem yc11_54 : block (columnOK true (flip 11) yv11 ws angular11) 54 1 = true := by decide +kernel
theorem yc11_55 : block (columnOK true (flip 11) yv11 ws angular11) 55 1 = true := by decide +kernel
theorem yc11_56 : block (columnOK true (flip 11) yv11 ws angular11) 56 1 = true := by decide +kernel
theorem yc11_57 : block (columnOK true (flip 11) yv11 ws angular11) 57 1 = true := by decide +kernel
theorem yc11_58 : block (columnOK true (flip 11) yv11 ws angular11) 58 1 = true := by decide +kernel
theorem yc11_59 : block (columnOK true (flip 11) yv11 ws angular11) 59 1 = true := by decide +kernel
theorem yc11_60 : block (columnOK true (flip 11) yv11 ws angular11) 60 1 = true := by decide +kernel
theorem yc11 : every (columnOK true (flip 11) yv11 ws angular11) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc11_0 yc11_1 rfl rfl) yc11_2 rfl rfl) yc11_3 rfl rfl) yc11_4 rfl rfl) yc11_5 rfl rfl) yc11_6 rfl rfl) yc11_7 rfl rfl) yc11_8 rfl rfl) yc11_9 rfl rfl) yc11_10 rfl rfl) yc11_11 rfl rfl) yc11_12 rfl rfl) yc11_13 rfl rfl) yc11_14 rfl rfl) yc11_15 rfl rfl) yc11_16 rfl rfl) yc11_17 rfl rfl) yc11_18 rfl rfl) yc11_19 rfl rfl) yc11_20 rfl rfl) yc11_21 rfl rfl) yc11_22 rfl rfl) yc11_23 rfl rfl) yc11_24 rfl rfl) yc11_25 rfl rfl) yc11_26 rfl rfl) yc11_27 rfl rfl) yc11_28 rfl rfl) yc11_29 rfl rfl) yc11_30 rfl rfl) yc11_31 rfl rfl) yc11_32 rfl rfl) yc11_33 rfl rfl) yc11_34 rfl rfl) yc11_35 rfl rfl) yc11_36 rfl rfl) yc11_37 rfl rfl) yc11_38 rfl rfl) yc11_39 rfl rfl) yc11_40 rfl rfl) yc11_41 rfl rfl) yc11_42 rfl rfl) yc11_43 rfl rfl) yc11_44 rfl rfl) yc11_45 rfl rfl) yc11_46 rfl rfl) yc11_47 rfl rfl) yc11_48 rfl rfl) yc11_49 rfl rfl) yc11_50 rfl rfl) yc11_51 rfl rfl) yc11_52 rfl rfl) yc11_53 rfl rfl) yc11_54 rfl rfl) yc11_55 rfl rfl) yc11_56 rfl rfl) yc11_57 rfl rfl) yc11_58 rfl rfl) yc11_59 rfl rfl) yc11_60 rfl rfl)
theorem yl11 : link 1026 true (flip 11) (read b11) yv11 ws angular11 = true :=
  linkFull yt11 yc11 (by decide +kernel)
theorem mid11 : intermediateOK angular11 = true := by decide +kernel
theorem yc108_0 : block (columnOK true (flip 108) yv11 ws angular108) 0 1 = true := by decide +kernel
theorem yc108_1 : block (columnOK true (flip 108) yv11 ws angular108) 1 1 = true := by decide +kernel
theorem yc108_2 : block (columnOK true (flip 108) yv11 ws angular108) 2 1 = true := by decide +kernel
theorem yc108_3 : block (columnOK true (flip 108) yv11 ws angular108) 3 1 = true := by decide +kernel
theorem yc108_4 : block (columnOK true (flip 108) yv11 ws angular108) 4 1 = true := by decide +kernel
theorem yc108_5 : block (columnOK true (flip 108) yv11 ws angular108) 5 1 = true := by decide +kernel
theorem yc108_6 : block (columnOK true (flip 108) yv11 ws angular108) 6 1 = true := by decide +kernel
theorem yc108_7 : block (columnOK true (flip 108) yv11 ws angular108) 7 1 = true := by decide +kernel
theorem yc108_8 : block (columnOK true (flip 108) yv11 ws angular108) 8 1 = true := by decide +kernel
theorem yc108_9 : block (columnOK true (flip 108) yv11 ws angular108) 9 1 = true := by decide +kernel
theorem yc108_10 : block (columnOK true (flip 108) yv11 ws angular108) 10 1 = true := by decide +kernel
theorem yc108_11 : block (columnOK true (flip 108) yv11 ws angular108) 11 1 = true := by decide +kernel
theorem yc108_12 : block (columnOK true (flip 108) yv11 ws angular108) 12 1 = true := by decide +kernel
theorem yc108_13 : block (columnOK true (flip 108) yv11 ws angular108) 13 1 = true := by decide +kernel
theorem yc108_14 : block (columnOK true (flip 108) yv11 ws angular108) 14 1 = true := by decide +kernel
theorem yc108_15 : block (columnOK true (flip 108) yv11 ws angular108) 15 1 = true := by decide +kernel
theorem yc108_16 : block (columnOK true (flip 108) yv11 ws angular108) 16 1 = true := by decide +kernel
theorem yc108_17 : block (columnOK true (flip 108) yv11 ws angular108) 17 1 = true := by decide +kernel
theorem yc108_18 : block (columnOK true (flip 108) yv11 ws angular108) 18 1 = true := by decide +kernel
theorem yc108_19 : block (columnOK true (flip 108) yv11 ws angular108) 19 1 = true := by decide +kernel
theorem yc108_20 : block (columnOK true (flip 108) yv11 ws angular108) 20 1 = true := by decide +kernel
theorem yc108_21 : block (columnOK true (flip 108) yv11 ws angular108) 21 1 = true := by decide +kernel
theorem yc108_22 : block (columnOK true (flip 108) yv11 ws angular108) 22 1 = true := by decide +kernel
theorem yc108_23 : block (columnOK true (flip 108) yv11 ws angular108) 23 1 = true := by decide +kernel
theorem yc108_24 : block (columnOK true (flip 108) yv11 ws angular108) 24 1 = true := by decide +kernel
theorem yc108_25 : block (columnOK true (flip 108) yv11 ws angular108) 25 1 = true := by decide +kernel
theorem yc108_26 : block (columnOK true (flip 108) yv11 ws angular108) 26 1 = true := by decide +kernel
theorem yc108_27 : block (columnOK true (flip 108) yv11 ws angular108) 27 1 = true := by decide +kernel
theorem yc108_28 : block (columnOK true (flip 108) yv11 ws angular108) 28 1 = true := by decide +kernel
theorem yc108_29 : block (columnOK true (flip 108) yv11 ws angular108) 29 1 = true := by decide +kernel
theorem yc108_30 : block (columnOK true (flip 108) yv11 ws angular108) 30 1 = true := by decide +kernel
theorem yc108_31 : block (columnOK true (flip 108) yv11 ws angular108) 31 1 = true := by decide +kernel
theorem yc108_32 : block (columnOK true (flip 108) yv11 ws angular108) 32 1 = true := by decide +kernel
theorem yc108_33 : block (columnOK true (flip 108) yv11 ws angular108) 33 1 = true := by decide +kernel
theorem yc108_34 : block (columnOK true (flip 108) yv11 ws angular108) 34 1 = true := by decide +kernel
theorem yc108_35 : block (columnOK true (flip 108) yv11 ws angular108) 35 1 = true := by decide +kernel
theorem yc108_36 : block (columnOK true (flip 108) yv11 ws angular108) 36 1 = true := by decide +kernel
theorem yc108_37 : block (columnOK true (flip 108) yv11 ws angular108) 37 1 = true := by decide +kernel
theorem yc108_38 : block (columnOK true (flip 108) yv11 ws angular108) 38 1 = true := by decide +kernel
theorem yc108_39 : block (columnOK true (flip 108) yv11 ws angular108) 39 1 = true := by decide +kernel
theorem yc108_40 : block (columnOK true (flip 108) yv11 ws angular108) 40 1 = true := by decide +kernel
theorem yc108_41 : block (columnOK true (flip 108) yv11 ws angular108) 41 1 = true := by decide +kernel
theorem yc108_42 : block (columnOK true (flip 108) yv11 ws angular108) 42 1 = true := by decide +kernel
theorem yc108_43 : block (columnOK true (flip 108) yv11 ws angular108) 43 1 = true := by decide +kernel
theorem yc108_44 : block (columnOK true (flip 108) yv11 ws angular108) 44 1 = true := by decide +kernel
theorem yc108_45 : block (columnOK true (flip 108) yv11 ws angular108) 45 1 = true := by decide +kernel
theorem yc108_46 : block (columnOK true (flip 108) yv11 ws angular108) 46 1 = true := by decide +kernel
theorem yc108_47 : block (columnOK true (flip 108) yv11 ws angular108) 47 1 = true := by decide +kernel
theorem yc108_48 : block (columnOK true (flip 108) yv11 ws angular108) 48 1 = true := by decide +kernel
theorem yc108_49 : block (columnOK true (flip 108) yv11 ws angular108) 49 1 = true := by decide +kernel
theorem yc108_50 : block (columnOK true (flip 108) yv11 ws angular108) 50 1 = true := by decide +kernel
theorem yc108_51 : block (columnOK true (flip 108) yv11 ws angular108) 51 1 = true := by decide +kernel
theorem yc108_52 : block (columnOK true (flip 108) yv11 ws angular108) 52 1 = true := by decide +kernel
theorem yc108_53 : block (columnOK true (flip 108) yv11 ws angular108) 53 1 = true := by decide +kernel
theorem yc108_54 : block (columnOK true (flip 108) yv11 ws angular108) 54 1 = true := by decide +kernel
theorem yc108_55 : block (columnOK true (flip 108) yv11 ws angular108) 55 1 = true := by decide +kernel
theorem yc108_56 : block (columnOK true (flip 108) yv11 ws angular108) 56 1 = true := by decide +kernel
theorem yc108_57 : block (columnOK true (flip 108) yv11 ws angular108) 57 1 = true := by decide +kernel
theorem yc108_58 : block (columnOK true (flip 108) yv11 ws angular108) 58 1 = true := by decide +kernel
theorem yc108_59 : block (columnOK true (flip 108) yv11 ws angular108) 59 1 = true := by decide +kernel
theorem yc108_60 : block (columnOK true (flip 108) yv11 ws angular108) 60 1 = true := by decide +kernel
theorem yc108 : every (columnOK true (flip 108) yv11 ws angular108) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc108_0 yc108_1 rfl rfl) yc108_2 rfl rfl) yc108_3 rfl rfl) yc108_4 rfl rfl) yc108_5 rfl rfl) yc108_6 rfl rfl) yc108_7 rfl rfl) yc108_8 rfl rfl) yc108_9 rfl rfl) yc108_10 rfl rfl) yc108_11 rfl rfl) yc108_12 rfl rfl) yc108_13 rfl rfl) yc108_14 rfl rfl) yc108_15 rfl rfl) yc108_16 rfl rfl) yc108_17 rfl rfl) yc108_18 rfl rfl) yc108_19 rfl rfl) yc108_20 rfl rfl) yc108_21 rfl rfl) yc108_22 rfl rfl) yc108_23 rfl rfl) yc108_24 rfl rfl) yc108_25 rfl rfl) yc108_26 rfl rfl) yc108_27 rfl rfl) yc108_28 rfl rfl) yc108_29 rfl rfl) yc108_30 rfl rfl) yc108_31 rfl rfl) yc108_32 rfl rfl) yc108_33 rfl rfl) yc108_34 rfl rfl) yc108_35 rfl rfl) yc108_36 rfl rfl) yc108_37 rfl rfl) yc108_38 rfl rfl) yc108_39 rfl rfl) yc108_40 rfl rfl) yc108_41 rfl rfl) yc108_42 rfl rfl) yc108_43 rfl rfl) yc108_44 rfl rfl) yc108_45 rfl rfl) yc108_46 rfl rfl) yc108_47 rfl rfl) yc108_48 rfl rfl) yc108_49 rfl rfl) yc108_50 rfl rfl) yc108_51 rfl rfl) yc108_52 rfl rfl) yc108_53 rfl rfl) yc108_54 rfl rfl) yc108_55 rfl rfl) yc108_56 rfl rfl) yc108_57 rfl rfl) yc108_58 rfl rfl) yc108_59 rfl rfl) yc108_60 rfl rfl)
theorem yl108 : link 1026 true (flip 108) (read b11) yv11 ws angular108 = true :=
  linkFull yt11 yc108 (by decide +kernel)
theorem mid108 : intermediateOK angular108 = true := by decide +kernel
