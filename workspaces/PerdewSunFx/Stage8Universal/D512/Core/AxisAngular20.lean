import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a20 : Data := yReal 20
def b20 : Data := yImag 20
theorem yr20_0 : block (angChecks 20 a20 b20) 0 34 = true := angBlock_to_block 20 a20 b20 0 34 (by decide +kernel)
theorem yr20_1 : block (angChecks 20 a20 b20) 34 34 = true := angBlock_to_block 20 a20 b20 34 34 (by decide +kernel)
theorem yr20_2 : block (angChecks 20 a20 b20) 68 34 = true := angBlock_to_block 20 a20 b20 68 34 (by decide +kernel)
theorem yr20_3 : block (angChecks 20 a20 b20) 102 34 = true := angBlock_to_block 20 a20 b20 102 34 (by decide +kernel)
theorem yr20_4 : block (angChecks 20 a20 b20) 136 34 = true := angBlock_to_block 20 a20 b20 136 34 (by decide +kernel)
theorem yr20_5 : block (angChecks 20 a20 b20) 170 34 = true := angBlock_to_block 20 a20 b20 170 34 (by decide +kernel)
theorem yr20_6 : block (angChecks 20 a20 b20) 204 34 = true := angBlock_to_block 20 a20 b20 204 34 (by decide +kernel)
theorem yr20_7 : block (angChecks 20 a20 b20) 238 34 = true := angBlock_to_block 20 a20 b20 238 34 (by decide +kernel)
theorem yr20_8 : block (angChecks 20 a20 b20) 272 34 = true := angBlock_to_block 20 a20 b20 272 34 (by decide +kernel)
theorem yr20_9 : block (angChecks 20 a20 b20) 306 34 = true := angBlock_to_block 20 a20 b20 306 34 (by decide +kernel)
theorem yr20_10 : block (angChecks 20 a20 b20) 340 34 = true := angBlock_to_block 20 a20 b20 340 34 (by decide +kernel)
theorem yr20_11 : block (angChecks 20 a20 b20) 374 34 = true := angBlock_to_block 20 a20 b20 374 34 (by decide +kernel)
theorem yr20_12 : block (angChecks 20 a20 b20) 408 34 = true := angBlock_to_block 20 a20 b20 408 34 (by decide +kernel)
theorem yr20_13 : block (angChecks 20 a20 b20) 442 34 = true := angBlock_to_block 20 a20 b20 442 34 (by decide +kernel)
theorem yr20_14 : block (angChecks 20 a20 b20) 476 34 = true := angBlock_to_block 20 a20 b20 476 34 (by decide +kernel)
theorem yr20_15 : block (angChecks 20 a20 b20) 510 34 = true := angBlock_to_block 20 a20 b20 510 34 (by decide +kernel)
theorem yr20_16 : block (angChecks 20 a20 b20) 544 34 = true := angBlock_to_block 20 a20 b20 544 34 (by decide +kernel)
theorem yr20_17 : block (angChecks 20 a20 b20) 578 34 = true := angBlock_to_block 20 a20 b20 578 34 (by decide +kernel)
theorem yr20_18 : block (angChecks 20 a20 b20) 612 34 = true := angBlock_to_block 20 a20 b20 612 34 (by decide +kernel)
theorem yr20_19 : block (angChecks 20 a20 b20) 646 34 = true := angBlock_to_block 20 a20 b20 646 34 (by decide +kernel)
theorem yr20_20 : block (angChecks 20 a20 b20) 680 34 = true := angBlock_to_block 20 a20 b20 680 34 (by decide +kernel)
theorem yr20_21 : block (angChecks 20 a20 b20) 714 34 = true := angBlock_to_block 20 a20 b20 714 34 (by decide +kernel)
theorem yr20_22 : block (angChecks 20 a20 b20) 748 34 = true := angBlock_to_block 20 a20 b20 748 34 (by decide +kernel)
theorem yr20_23 : block (angChecks 20 a20 b20) 782 34 = true := angBlock_to_block 20 a20 b20 782 34 (by decide +kernel)
theorem yr20_24 : block (angChecks 20 a20 b20) 816 34 = true := angBlock_to_block 20 a20 b20 816 34 (by decide +kernel)
theorem yr20_25 : block (angChecks 20 a20 b20) 850 34 = true := angBlock_to_block 20 a20 b20 850 34 (by decide +kernel)
theorem yr20_26 : block (angChecks 20 a20 b20) 884 34 = true := angBlock_to_block 20 a20 b20 884 34 (by decide +kernel)
theorem yr20_27 : block (angChecks 20 a20 b20) 918 34 = true := angBlock_to_block 20 a20 b20 918 34 (by decide +kernel)
theorem yr20_28 : block (angChecks 20 a20 b20) 952 34 = true := angBlock_to_block 20 a20 b20 952 34 (by decide +kernel)
theorem yr20_29 : block (angChecks 20 a20 b20) 986 34 = true := angBlock_to_block 20 a20 b20 986 34 (by decide +kernel)
theorem yr20_30 : block (angChecks 20 a20 b20) 1020 6 = true := angBlock_to_block 20 a20 b20 1020 6 (by decide +kernel)
theorem yr20 : angularOK (ycell 20) (read a20) (read b20) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr20_0 yr20_1 rfl rfl) yr20_2 rfl rfl) yr20_3 rfl rfl) yr20_4 rfl rfl) yr20_5 rfl rfl) yr20_6 rfl rfl) yr20_7 rfl rfl) yr20_8 rfl rfl) yr20_9 rfl rfl) yr20_10 rfl rfl) yr20_11 rfl rfl) yr20_12 rfl rfl) yr20_13 rfl rfl) yr20_14 rfl rfl) yr20_15 rfl rfl) yr20_16 rfl rfl) yr20_17 rfl rfl) yr20_18 rfl rfl) yr20_19 rfl rfl) yr20_20 rfl rfl) yr20_21 rfl rfl) yr20_22 rfl rfl) yr20_23 rfl rfl) yr20_24 rfl rfl) yr20_25 rfl rfl) yr20_26 rfl rfl) yr20_27 rfl rfl) yr20_28 rfl rfl) yr20_29 rfl rfl) yr20_30 rfl rfl) (by decide +kernel)

def yv20 : PackedRows := yPacked 20
theorem yt20_0 : block (taylorOK (read b20) yv20) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 0 65 (by decide +kernel)
theorem yt20_1 : block (taylorOK (read b20) yv20) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 65 65 (by decide +kernel)
theorem yt20_2 : block (taylorOK (read b20) yv20) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 130 65 (by decide +kernel)
theorem yt20_3 : block (taylorOK (read b20) yv20) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 195 65 (by decide +kernel)
theorem yt20_4 : block (taylorOK (read b20) yv20) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 260 65 (by decide +kernel)
theorem yt20_5 : block (taylorOK (read b20) yv20) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 325 65 (by decide +kernel)
theorem yt20_6 : block (taylorOK (read b20) yv20) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 390 65 (by decide +kernel)
theorem yt20_7 : block (taylorOK (read b20) yv20) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 455 65 (by decide +kernel)
theorem yt20_8 : block (taylorOK (read b20) yv20) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 520 65 (by decide +kernel)
theorem yt20_9 : block (taylorOK (read b20) yv20) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 585 65 (by decide +kernel)
theorem yt20_10 : block (taylorOK (read b20) yv20) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 650 65 (by decide +kernel)
theorem yt20_11 : block (taylorOK (read b20) yv20) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 715 65 (by decide +kernel)
theorem yt20_12 : block (taylorOK (read b20) yv20) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 780 65 (by decide +kernel)
theorem yt20_13 : block (taylorOK (read b20) yv20) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 845 65 (by decide +kernel)
theorem yt20_14 : block (taylorOK (read b20) yv20) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 910 65 (by decide +kernel)
theorem yt20_15 : block (taylorOK (read b20) yv20) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b20 yv20 975 51 (by decide +kernel)
theorem yt20 : every (taylorOK (read b20) yv20) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt20_0 yt20_1 rfl rfl) yt20_2 rfl rfl) yt20_3 rfl rfl) yt20_4 rfl rfl) yt20_5 rfl rfl) yt20_6 rfl rfl) yt20_7 rfl rfl) yt20_8 rfl rfl) yt20_9 rfl rfl) yt20_10 rfl rfl) yt20_11 rfl rfl) yt20_12 rfl rfl) yt20_13 rfl rfl) yt20_14 rfl rfl) yt20_15 rfl rfl)
theorem yc20_0 : block (columnOK true (flip 20) yv20 ws angular20) 0 1 = true := by decide +kernel
theorem yc20_1 : block (columnOK true (flip 20) yv20 ws angular20) 1 1 = true := by decide +kernel
theorem yc20_2 : block (columnOK true (flip 20) yv20 ws angular20) 2 1 = true := by decide +kernel
theorem yc20_3 : block (columnOK true (flip 20) yv20 ws angular20) 3 1 = true := by decide +kernel
theorem yc20_4 : block (columnOK true (flip 20) yv20 ws angular20) 4 1 = true := by decide +kernel
theorem yc20_5 : block (columnOK true (flip 20) yv20 ws angular20) 5 1 = true := by decide +kernel
theorem yc20_6 : block (columnOK true (flip 20) yv20 ws angular20) 6 1 = true := by decide +kernel
theorem yc20_7 : block (columnOK true (flip 20) yv20 ws angular20) 7 1 = true := by decide +kernel
theorem yc20_8 : block (columnOK true (flip 20) yv20 ws angular20) 8 1 = true := by decide +kernel
theorem yc20_9 : block (columnOK true (flip 20) yv20 ws angular20) 9 1 = true := by decide +kernel
theorem yc20_10 : block (columnOK true (flip 20) yv20 ws angular20) 10 1 = true := by decide +kernel
theorem yc20_11 : block (columnOK true (flip 20) yv20 ws angular20) 11 1 = true := by decide +kernel
theorem yc20_12 : block (columnOK true (flip 20) yv20 ws angular20) 12 1 = true := by decide +kernel
theorem yc20_13 : block (columnOK true (flip 20) yv20 ws angular20) 13 1 = true := by decide +kernel
theorem yc20_14 : block (columnOK true (flip 20) yv20 ws angular20) 14 1 = true := by decide +kernel
theorem yc20_15 : block (columnOK true (flip 20) yv20 ws angular20) 15 1 = true := by decide +kernel
theorem yc20_16 : block (columnOK true (flip 20) yv20 ws angular20) 16 1 = true := by decide +kernel
theorem yc20_17 : block (columnOK true (flip 20) yv20 ws angular20) 17 1 = true := by decide +kernel
theorem yc20_18 : block (columnOK true (flip 20) yv20 ws angular20) 18 1 = true := by decide +kernel
theorem yc20_19 : block (columnOK true (flip 20) yv20 ws angular20) 19 1 = true := by decide +kernel
theorem yc20_20 : block (columnOK true (flip 20) yv20 ws angular20) 20 1 = true := by decide +kernel
theorem yc20_21 : block (columnOK true (flip 20) yv20 ws angular20) 21 1 = true := by decide +kernel
theorem yc20_22 : block (columnOK true (flip 20) yv20 ws angular20) 22 1 = true := by decide +kernel
theorem yc20_23 : block (columnOK true (flip 20) yv20 ws angular20) 23 1 = true := by decide +kernel
theorem yc20_24 : block (columnOK true (flip 20) yv20 ws angular20) 24 1 = true := by decide +kernel
theorem yc20_25 : block (columnOK true (flip 20) yv20 ws angular20) 25 1 = true := by decide +kernel
theorem yc20_26 : block (columnOK true (flip 20) yv20 ws angular20) 26 1 = true := by decide +kernel
theorem yc20_27 : block (columnOK true (flip 20) yv20 ws angular20) 27 1 = true := by decide +kernel
theorem yc20_28 : block (columnOK true (flip 20) yv20 ws angular20) 28 1 = true := by decide +kernel
theorem yc20_29 : block (columnOK true (flip 20) yv20 ws angular20) 29 1 = true := by decide +kernel
theorem yc20_30 : block (columnOK true (flip 20) yv20 ws angular20) 30 1 = true := by decide +kernel
theorem yc20_31 : block (columnOK true (flip 20) yv20 ws angular20) 31 1 = true := by decide +kernel
theorem yc20_32 : block (columnOK true (flip 20) yv20 ws angular20) 32 1 = true := by decide +kernel
theorem yc20_33 : block (columnOK true (flip 20) yv20 ws angular20) 33 1 = true := by decide +kernel
theorem yc20_34 : block (columnOK true (flip 20) yv20 ws angular20) 34 1 = true := by decide +kernel
theorem yc20_35 : block (columnOK true (flip 20) yv20 ws angular20) 35 1 = true := by decide +kernel
theorem yc20_36 : block (columnOK true (flip 20) yv20 ws angular20) 36 1 = true := by decide +kernel
theorem yc20_37 : block (columnOK true (flip 20) yv20 ws angular20) 37 1 = true := by decide +kernel
theorem yc20_38 : block (columnOK true (flip 20) yv20 ws angular20) 38 1 = true := by decide +kernel
theorem yc20_39 : block (columnOK true (flip 20) yv20 ws angular20) 39 1 = true := by decide +kernel
theorem yc20_40 : block (columnOK true (flip 20) yv20 ws angular20) 40 1 = true := by decide +kernel
theorem yc20_41 : block (columnOK true (flip 20) yv20 ws angular20) 41 1 = true := by decide +kernel
theorem yc20_42 : block (columnOK true (flip 20) yv20 ws angular20) 42 1 = true := by decide +kernel
theorem yc20_43 : block (columnOK true (flip 20) yv20 ws angular20) 43 1 = true := by decide +kernel
theorem yc20_44 : block (columnOK true (flip 20) yv20 ws angular20) 44 1 = true := by decide +kernel
theorem yc20_45 : block (columnOK true (flip 20) yv20 ws angular20) 45 1 = true := by decide +kernel
theorem yc20_46 : block (columnOK true (flip 20) yv20 ws angular20) 46 1 = true := by decide +kernel
theorem yc20_47 : block (columnOK true (flip 20) yv20 ws angular20) 47 1 = true := by decide +kernel
theorem yc20_48 : block (columnOK true (flip 20) yv20 ws angular20) 48 1 = true := by decide +kernel
theorem yc20_49 : block (columnOK true (flip 20) yv20 ws angular20) 49 1 = true := by decide +kernel
theorem yc20_50 : block (columnOK true (flip 20) yv20 ws angular20) 50 1 = true := by decide +kernel
theorem yc20_51 : block (columnOK true (flip 20) yv20 ws angular20) 51 1 = true := by decide +kernel
theorem yc20_52 : block (columnOK true (flip 20) yv20 ws angular20) 52 1 = true := by decide +kernel
theorem yc20_53 : block (columnOK true (flip 20) yv20 ws angular20) 53 1 = true := by decide +kernel
theorem yc20_54 : block (columnOK true (flip 20) yv20 ws angular20) 54 1 = true := by decide +kernel
theorem yc20_55 : block (columnOK true (flip 20) yv20 ws angular20) 55 1 = true := by decide +kernel
theorem yc20_56 : block (columnOK true (flip 20) yv20 ws angular20) 56 1 = true := by decide +kernel
theorem yc20_57 : block (columnOK true (flip 20) yv20 ws angular20) 57 1 = true := by decide +kernel
theorem yc20_58 : block (columnOK true (flip 20) yv20 ws angular20) 58 1 = true := by decide +kernel
theorem yc20_59 : block (columnOK true (flip 20) yv20 ws angular20) 59 1 = true := by decide +kernel
theorem yc20_60 : block (columnOK true (flip 20) yv20 ws angular20) 60 1 = true := by decide +kernel
theorem yc20 : every (columnOK true (flip 20) yv20 ws angular20) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc20_0 yc20_1 rfl rfl) yc20_2 rfl rfl) yc20_3 rfl rfl) yc20_4 rfl rfl) yc20_5 rfl rfl) yc20_6 rfl rfl) yc20_7 rfl rfl) yc20_8 rfl rfl) yc20_9 rfl rfl) yc20_10 rfl rfl) yc20_11 rfl rfl) yc20_12 rfl rfl) yc20_13 rfl rfl) yc20_14 rfl rfl) yc20_15 rfl rfl) yc20_16 rfl rfl) yc20_17 rfl rfl) yc20_18 rfl rfl) yc20_19 rfl rfl) yc20_20 rfl rfl) yc20_21 rfl rfl) yc20_22 rfl rfl) yc20_23 rfl rfl) yc20_24 rfl rfl) yc20_25 rfl rfl) yc20_26 rfl rfl) yc20_27 rfl rfl) yc20_28 rfl rfl) yc20_29 rfl rfl) yc20_30 rfl rfl) yc20_31 rfl rfl) yc20_32 rfl rfl) yc20_33 rfl rfl) yc20_34 rfl rfl) yc20_35 rfl rfl) yc20_36 rfl rfl) yc20_37 rfl rfl) yc20_38 rfl rfl) yc20_39 rfl rfl) yc20_40 rfl rfl) yc20_41 rfl rfl) yc20_42 rfl rfl) yc20_43 rfl rfl) yc20_44 rfl rfl) yc20_45 rfl rfl) yc20_46 rfl rfl) yc20_47 rfl rfl) yc20_48 rfl rfl) yc20_49 rfl rfl) yc20_50 rfl rfl) yc20_51 rfl rfl) yc20_52 rfl rfl) yc20_53 rfl rfl) yc20_54 rfl rfl) yc20_55 rfl rfl) yc20_56 rfl rfl) yc20_57 rfl rfl) yc20_58 rfl rfl) yc20_59 rfl rfl) yc20_60 rfl rfl)
theorem yl20 : link 1026 true (flip 20) (read b20) yv20 ws angular20 = true :=
  linkFull yt20 yc20 (by decide +kernel)
theorem mid20 : intermediateOK angular20 = true := by decide +kernel
theorem yc117_0 : block (columnOK true (flip 117) yv20 ws angular117) 0 1 = true := by decide +kernel
theorem yc117_1 : block (columnOK true (flip 117) yv20 ws angular117) 1 1 = true := by decide +kernel
theorem yc117_2 : block (columnOK true (flip 117) yv20 ws angular117) 2 1 = true := by decide +kernel
theorem yc117_3 : block (columnOK true (flip 117) yv20 ws angular117) 3 1 = true := by decide +kernel
theorem yc117_4 : block (columnOK true (flip 117) yv20 ws angular117) 4 1 = true := by decide +kernel
theorem yc117_5 : block (columnOK true (flip 117) yv20 ws angular117) 5 1 = true := by decide +kernel
theorem yc117_6 : block (columnOK true (flip 117) yv20 ws angular117) 6 1 = true := by decide +kernel
theorem yc117_7 : block (columnOK true (flip 117) yv20 ws angular117) 7 1 = true := by decide +kernel
theorem yc117_8 : block (columnOK true (flip 117) yv20 ws angular117) 8 1 = true := by decide +kernel
theorem yc117_9 : block (columnOK true (flip 117) yv20 ws angular117) 9 1 = true := by decide +kernel
theorem yc117_10 : block (columnOK true (flip 117) yv20 ws angular117) 10 1 = true := by decide +kernel
theorem yc117_11 : block (columnOK true (flip 117) yv20 ws angular117) 11 1 = true := by decide +kernel
theorem yc117_12 : block (columnOK true (flip 117) yv20 ws angular117) 12 1 = true := by decide +kernel
theorem yc117_13 : block (columnOK true (flip 117) yv20 ws angular117) 13 1 = true := by decide +kernel
theorem yc117_14 : block (columnOK true (flip 117) yv20 ws angular117) 14 1 = true := by decide +kernel
theorem yc117_15 : block (columnOK true (flip 117) yv20 ws angular117) 15 1 = true := by decide +kernel
theorem yc117_16 : block (columnOK true (flip 117) yv20 ws angular117) 16 1 = true := by decide +kernel
theorem yc117_17 : block (columnOK true (flip 117) yv20 ws angular117) 17 1 = true := by decide +kernel
theorem yc117_18 : block (columnOK true (flip 117) yv20 ws angular117) 18 1 = true := by decide +kernel
theorem yc117_19 : block (columnOK true (flip 117) yv20 ws angular117) 19 1 = true := by decide +kernel
theorem yc117_20 : block (columnOK true (flip 117) yv20 ws angular117) 20 1 = true := by decide +kernel
theorem yc117_21 : block (columnOK true (flip 117) yv20 ws angular117) 21 1 = true := by decide +kernel
theorem yc117_22 : block (columnOK true (flip 117) yv20 ws angular117) 22 1 = true := by decide +kernel
theorem yc117_23 : block (columnOK true (flip 117) yv20 ws angular117) 23 1 = true := by decide +kernel
theorem yc117_24 : block (columnOK true (flip 117) yv20 ws angular117) 24 1 = true := by decide +kernel
theorem yc117_25 : block (columnOK true (flip 117) yv20 ws angular117) 25 1 = true := by decide +kernel
theorem yc117_26 : block (columnOK true (flip 117) yv20 ws angular117) 26 1 = true := by decide +kernel
theorem yc117_27 : block (columnOK true (flip 117) yv20 ws angular117) 27 1 = true := by decide +kernel
theorem yc117_28 : block (columnOK true (flip 117) yv20 ws angular117) 28 1 = true := by decide +kernel
theorem yc117_29 : block (columnOK true (flip 117) yv20 ws angular117) 29 1 = true := by decide +kernel
theorem yc117_30 : block (columnOK true (flip 117) yv20 ws angular117) 30 1 = true := by decide +kernel
theorem yc117_31 : block (columnOK true (flip 117) yv20 ws angular117) 31 1 = true := by decide +kernel
theorem yc117_32 : block (columnOK true (flip 117) yv20 ws angular117) 32 1 = true := by decide +kernel
theorem yc117_33 : block (columnOK true (flip 117) yv20 ws angular117) 33 1 = true := by decide +kernel
theorem yc117_34 : block (columnOK true (flip 117) yv20 ws angular117) 34 1 = true := by decide +kernel
theorem yc117_35 : block (columnOK true (flip 117) yv20 ws angular117) 35 1 = true := by decide +kernel
theorem yc117_36 : block (columnOK true (flip 117) yv20 ws angular117) 36 1 = true := by decide +kernel
theorem yc117_37 : block (columnOK true (flip 117) yv20 ws angular117) 37 1 = true := by decide +kernel
theorem yc117_38 : block (columnOK true (flip 117) yv20 ws angular117) 38 1 = true := by decide +kernel
theorem yc117_39 : block (columnOK true (flip 117) yv20 ws angular117) 39 1 = true := by decide +kernel
theorem yc117_40 : block (columnOK true (flip 117) yv20 ws angular117) 40 1 = true := by decide +kernel
theorem yc117_41 : block (columnOK true (flip 117) yv20 ws angular117) 41 1 = true := by decide +kernel
theorem yc117_42 : block (columnOK true (flip 117) yv20 ws angular117) 42 1 = true := by decide +kernel
theorem yc117_43 : block (columnOK true (flip 117) yv20 ws angular117) 43 1 = true := by decide +kernel
theorem yc117_44 : block (columnOK true (flip 117) yv20 ws angular117) 44 1 = true := by decide +kernel
theorem yc117_45 : block (columnOK true (flip 117) yv20 ws angular117) 45 1 = true := by decide +kernel
theorem yc117_46 : block (columnOK true (flip 117) yv20 ws angular117) 46 1 = true := by decide +kernel
theorem yc117_47 : block (columnOK true (flip 117) yv20 ws angular117) 47 1 = true := by decide +kernel
theorem yc117_48 : block (columnOK true (flip 117) yv20 ws angular117) 48 1 = true := by decide +kernel
theorem yc117_49 : block (columnOK true (flip 117) yv20 ws angular117) 49 1 = true := by decide +kernel
theorem yc117_50 : block (columnOK true (flip 117) yv20 ws angular117) 50 1 = true := by decide +kernel
theorem yc117_51 : block (columnOK true (flip 117) yv20 ws angular117) 51 1 = true := by decide +kernel
theorem yc117_52 : block (columnOK true (flip 117) yv20 ws angular117) 52 1 = true := by decide +kernel
theorem yc117_53 : block (columnOK true (flip 117) yv20 ws angular117) 53 1 = true := by decide +kernel
theorem yc117_54 : block (columnOK true (flip 117) yv20 ws angular117) 54 1 = true := by decide +kernel
theorem yc117_55 : block (columnOK true (flip 117) yv20 ws angular117) 55 1 = true := by decide +kernel
theorem yc117_56 : block (columnOK true (flip 117) yv20 ws angular117) 56 1 = true := by decide +kernel
theorem yc117_57 : block (columnOK true (flip 117) yv20 ws angular117) 57 1 = true := by decide +kernel
theorem yc117_58 : block (columnOK true (flip 117) yv20 ws angular117) 58 1 = true := by decide +kernel
theorem yc117_59 : block (columnOK true (flip 117) yv20 ws angular117) 59 1 = true := by decide +kernel
theorem yc117_60 : block (columnOK true (flip 117) yv20 ws angular117) 60 1 = true := by decide +kernel
theorem yc117 : every (columnOK true (flip 117) yv20 ws angular117) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc117_0 yc117_1 rfl rfl) yc117_2 rfl rfl) yc117_3 rfl rfl) yc117_4 rfl rfl) yc117_5 rfl rfl) yc117_6 rfl rfl) yc117_7 rfl rfl) yc117_8 rfl rfl) yc117_9 rfl rfl) yc117_10 rfl rfl) yc117_11 rfl rfl) yc117_12 rfl rfl) yc117_13 rfl rfl) yc117_14 rfl rfl) yc117_15 rfl rfl) yc117_16 rfl rfl) yc117_17 rfl rfl) yc117_18 rfl rfl) yc117_19 rfl rfl) yc117_20 rfl rfl) yc117_21 rfl rfl) yc117_22 rfl rfl) yc117_23 rfl rfl) yc117_24 rfl rfl) yc117_25 rfl rfl) yc117_26 rfl rfl) yc117_27 rfl rfl) yc117_28 rfl rfl) yc117_29 rfl rfl) yc117_30 rfl rfl) yc117_31 rfl rfl) yc117_32 rfl rfl) yc117_33 rfl rfl) yc117_34 rfl rfl) yc117_35 rfl rfl) yc117_36 rfl rfl) yc117_37 rfl rfl) yc117_38 rfl rfl) yc117_39 rfl rfl) yc117_40 rfl rfl) yc117_41 rfl rfl) yc117_42 rfl rfl) yc117_43 rfl rfl) yc117_44 rfl rfl) yc117_45 rfl rfl) yc117_46 rfl rfl) yc117_47 rfl rfl) yc117_48 rfl rfl) yc117_49 rfl rfl) yc117_50 rfl rfl) yc117_51 rfl rfl) yc117_52 rfl rfl) yc117_53 rfl rfl) yc117_54 rfl rfl) yc117_55 rfl rfl) yc117_56 rfl rfl) yc117_57 rfl rfl) yc117_58 rfl rfl) yc117_59 rfl rfl) yc117_60 rfl rfl)
theorem yl117 : link 1026 true (flip 117) (read b20) yv20 ws angular117 = true :=
  linkFull yt20 yc117 (by decide +kernel)
theorem mid117 : intermediateOK angular117 = true := by decide +kernel
