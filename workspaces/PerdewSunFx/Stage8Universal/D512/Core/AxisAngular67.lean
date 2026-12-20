import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a67 : Data := yReal 67
def b67 : Data := yImag 67
theorem yr67_0 : block (angChecks 67 a67 b67) 0 34 = true := angBlock_to_block 67 a67 b67 0 34 (by decide +kernel)
theorem yr67_1 : block (angChecks 67 a67 b67) 34 34 = true := angBlock_to_block 67 a67 b67 34 34 (by decide +kernel)
theorem yr67_2 : block (angChecks 67 a67 b67) 68 34 = true := angBlock_to_block 67 a67 b67 68 34 (by decide +kernel)
theorem yr67_3 : block (angChecks 67 a67 b67) 102 34 = true := angBlock_to_block 67 a67 b67 102 34 (by decide +kernel)
theorem yr67_4 : block (angChecks 67 a67 b67) 136 34 = true := angBlock_to_block 67 a67 b67 136 34 (by decide +kernel)
theorem yr67_5 : block (angChecks 67 a67 b67) 170 34 = true := angBlock_to_block 67 a67 b67 170 34 (by decide +kernel)
theorem yr67_6 : block (angChecks 67 a67 b67) 204 34 = true := angBlock_to_block 67 a67 b67 204 34 (by decide +kernel)
theorem yr67_7 : block (angChecks 67 a67 b67) 238 34 = true := angBlock_to_block 67 a67 b67 238 34 (by decide +kernel)
theorem yr67_8 : block (angChecks 67 a67 b67) 272 34 = true := angBlock_to_block 67 a67 b67 272 34 (by decide +kernel)
theorem yr67_9 : block (angChecks 67 a67 b67) 306 34 = true := angBlock_to_block 67 a67 b67 306 34 (by decide +kernel)
theorem yr67_10 : block (angChecks 67 a67 b67) 340 34 = true := angBlock_to_block 67 a67 b67 340 34 (by decide +kernel)
theorem yr67_11 : block (angChecks 67 a67 b67) 374 34 = true := angBlock_to_block 67 a67 b67 374 34 (by decide +kernel)
theorem yr67_12 : block (angChecks 67 a67 b67) 408 34 = true := angBlock_to_block 67 a67 b67 408 34 (by decide +kernel)
theorem yr67_13 : block (angChecks 67 a67 b67) 442 34 = true := angBlock_to_block 67 a67 b67 442 34 (by decide +kernel)
theorem yr67_14 : block (angChecks 67 a67 b67) 476 34 = true := angBlock_to_block 67 a67 b67 476 34 (by decide +kernel)
theorem yr67_15 : block (angChecks 67 a67 b67) 510 34 = true := angBlock_to_block 67 a67 b67 510 34 (by decide +kernel)
theorem yr67_16 : block (angChecks 67 a67 b67) 544 34 = true := angBlock_to_block 67 a67 b67 544 34 (by decide +kernel)
theorem yr67_17 : block (angChecks 67 a67 b67) 578 34 = true := angBlock_to_block 67 a67 b67 578 34 (by decide +kernel)
theorem yr67_18 : block (angChecks 67 a67 b67) 612 34 = true := angBlock_to_block 67 a67 b67 612 34 (by decide +kernel)
theorem yr67_19 : block (angChecks 67 a67 b67) 646 34 = true := angBlock_to_block 67 a67 b67 646 34 (by decide +kernel)
theorem yr67_20 : block (angChecks 67 a67 b67) 680 34 = true := angBlock_to_block 67 a67 b67 680 34 (by decide +kernel)
theorem yr67_21 : block (angChecks 67 a67 b67) 714 34 = true := angBlock_to_block 67 a67 b67 714 34 (by decide +kernel)
theorem yr67_22 : block (angChecks 67 a67 b67) 748 34 = true := angBlock_to_block 67 a67 b67 748 34 (by decide +kernel)
theorem yr67_23 : block (angChecks 67 a67 b67) 782 34 = true := angBlock_to_block 67 a67 b67 782 34 (by decide +kernel)
theorem yr67_24 : block (angChecks 67 a67 b67) 816 34 = true := angBlock_to_block 67 a67 b67 816 34 (by decide +kernel)
theorem yr67_25 : block (angChecks 67 a67 b67) 850 34 = true := angBlock_to_block 67 a67 b67 850 34 (by decide +kernel)
theorem yr67_26 : block (angChecks 67 a67 b67) 884 34 = true := angBlock_to_block 67 a67 b67 884 34 (by decide +kernel)
theorem yr67_27 : block (angChecks 67 a67 b67) 918 34 = true := angBlock_to_block 67 a67 b67 918 34 (by decide +kernel)
theorem yr67_28 : block (angChecks 67 a67 b67) 952 34 = true := angBlock_to_block 67 a67 b67 952 34 (by decide +kernel)
theorem yr67_29 : block (angChecks 67 a67 b67) 986 34 = true := angBlock_to_block 67 a67 b67 986 34 (by decide +kernel)
theorem yr67_30 : block (angChecks 67 a67 b67) 1020 6 = true := angBlock_to_block 67 a67 b67 1020 6 (by decide +kernel)
theorem yr67 : angularOK (ycell 67) (read a67) (read b67) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr67_0 yr67_1 rfl rfl) yr67_2 rfl rfl) yr67_3 rfl rfl) yr67_4 rfl rfl) yr67_5 rfl rfl) yr67_6 rfl rfl) yr67_7 rfl rfl) yr67_8 rfl rfl) yr67_9 rfl rfl) yr67_10 rfl rfl) yr67_11 rfl rfl) yr67_12 rfl rfl) yr67_13 rfl rfl) yr67_14 rfl rfl) yr67_15 rfl rfl) yr67_16 rfl rfl) yr67_17 rfl rfl) yr67_18 rfl rfl) yr67_19 rfl rfl) yr67_20 rfl rfl) yr67_21 rfl rfl) yr67_22 rfl rfl) yr67_23 rfl rfl) yr67_24 rfl rfl) yr67_25 rfl rfl) yr67_26 rfl rfl) yr67_27 rfl rfl) yr67_28 rfl rfl) yr67_29 rfl rfl) yr67_30 rfl rfl) (by decide +kernel)

def yv67 : PackedRows := yPacked 67
theorem yt67_0 : block (taylorOK (read b67) yv67) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 0 65 (by decide +kernel)
theorem yt67_1 : block (taylorOK (read b67) yv67) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 65 65 (by decide +kernel)
theorem yt67_2 : block (taylorOK (read b67) yv67) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 130 65 (by decide +kernel)
theorem yt67_3 : block (taylorOK (read b67) yv67) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 195 65 (by decide +kernel)
theorem yt67_4 : block (taylorOK (read b67) yv67) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 260 65 (by decide +kernel)
theorem yt67_5 : block (taylorOK (read b67) yv67) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 325 65 (by decide +kernel)
theorem yt67_6 : block (taylorOK (read b67) yv67) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 390 65 (by decide +kernel)
theorem yt67_7 : block (taylorOK (read b67) yv67) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 455 65 (by decide +kernel)
theorem yt67_8 : block (taylorOK (read b67) yv67) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 520 65 (by decide +kernel)
theorem yt67_9 : block (taylorOK (read b67) yv67) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 585 65 (by decide +kernel)
theorem yt67_10 : block (taylorOK (read b67) yv67) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 650 65 (by decide +kernel)
theorem yt67_11 : block (taylorOK (read b67) yv67) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 715 65 (by decide +kernel)
theorem yt67_12 : block (taylorOK (read b67) yv67) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 780 65 (by decide +kernel)
theorem yt67_13 : block (taylorOK (read b67) yv67) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 845 65 (by decide +kernel)
theorem yt67_14 : block (taylorOK (read b67) yv67) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 910 65 (by decide +kernel)
theorem yt67_15 : block (taylorOK (read b67) yv67) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b67 yv67 975 51 (by decide +kernel)
theorem yt67 : every (taylorOK (read b67) yv67) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt67_0 yt67_1 rfl rfl) yt67_2 rfl rfl) yt67_3 rfl rfl) yt67_4 rfl rfl) yt67_5 rfl rfl) yt67_6 rfl rfl) yt67_7 rfl rfl) yt67_8 rfl rfl) yt67_9 rfl rfl) yt67_10 rfl rfl) yt67_11 rfl rfl) yt67_12 rfl rfl) yt67_13 rfl rfl) yt67_14 rfl rfl) yt67_15 rfl rfl)
theorem yc67_0 : block (columnOK true (flip 67) yv67 ws angular67) 0 1 = true := by decide +kernel
theorem yc67_1 : block (columnOK true (flip 67) yv67 ws angular67) 1 1 = true := by decide +kernel
theorem yc67_2 : block (columnOK true (flip 67) yv67 ws angular67) 2 1 = true := by decide +kernel
theorem yc67_3 : block (columnOK true (flip 67) yv67 ws angular67) 3 1 = true := by decide +kernel
theorem yc67_4 : block (columnOK true (flip 67) yv67 ws angular67) 4 1 = true := by decide +kernel
theorem yc67_5 : block (columnOK true (flip 67) yv67 ws angular67) 5 1 = true := by decide +kernel
theorem yc67_6 : block (columnOK true (flip 67) yv67 ws angular67) 6 1 = true := by decide +kernel
theorem yc67_7 : block (columnOK true (flip 67) yv67 ws angular67) 7 1 = true := by decide +kernel
theorem yc67_8 : block (columnOK true (flip 67) yv67 ws angular67) 8 1 = true := by decide +kernel
theorem yc67_9 : block (columnOK true (flip 67) yv67 ws angular67) 9 1 = true := by decide +kernel
theorem yc67_10 : block (columnOK true (flip 67) yv67 ws angular67) 10 1 = true := by decide +kernel
theorem yc67_11 : block (columnOK true (flip 67) yv67 ws angular67) 11 1 = true := by decide +kernel
theorem yc67_12 : block (columnOK true (flip 67) yv67 ws angular67) 12 1 = true := by decide +kernel
theorem yc67_13 : block (columnOK true (flip 67) yv67 ws angular67) 13 1 = true := by decide +kernel
theorem yc67_14 : block (columnOK true (flip 67) yv67 ws angular67) 14 1 = true := by decide +kernel
theorem yc67_15 : block (columnOK true (flip 67) yv67 ws angular67) 15 1 = true := by decide +kernel
theorem yc67_16 : block (columnOK true (flip 67) yv67 ws angular67) 16 1 = true := by decide +kernel
theorem yc67_17 : block (columnOK true (flip 67) yv67 ws angular67) 17 1 = true := by decide +kernel
theorem yc67_18 : block (columnOK true (flip 67) yv67 ws angular67) 18 1 = true := by decide +kernel
theorem yc67_19 : block (columnOK true (flip 67) yv67 ws angular67) 19 1 = true := by decide +kernel
theorem yc67_20 : block (columnOK true (flip 67) yv67 ws angular67) 20 1 = true := by decide +kernel
theorem yc67_21 : block (columnOK true (flip 67) yv67 ws angular67) 21 1 = true := by decide +kernel
theorem yc67_22 : block (columnOK true (flip 67) yv67 ws angular67) 22 1 = true := by decide +kernel
theorem yc67_23 : block (columnOK true (flip 67) yv67 ws angular67) 23 1 = true := by decide +kernel
theorem yc67_24 : block (columnOK true (flip 67) yv67 ws angular67) 24 1 = true := by decide +kernel
theorem yc67_25 : block (columnOK true (flip 67) yv67 ws angular67) 25 1 = true := by decide +kernel
theorem yc67_26 : block (columnOK true (flip 67) yv67 ws angular67) 26 1 = true := by decide +kernel
theorem yc67_27 : block (columnOK true (flip 67) yv67 ws angular67) 27 1 = true := by decide +kernel
theorem yc67_28 : block (columnOK true (flip 67) yv67 ws angular67) 28 1 = true := by decide +kernel
theorem yc67_29 : block (columnOK true (flip 67) yv67 ws angular67) 29 1 = true := by decide +kernel
theorem yc67_30 : block (columnOK true (flip 67) yv67 ws angular67) 30 1 = true := by decide +kernel
theorem yc67_31 : block (columnOK true (flip 67) yv67 ws angular67) 31 1 = true := by decide +kernel
theorem yc67_32 : block (columnOK true (flip 67) yv67 ws angular67) 32 1 = true := by decide +kernel
theorem yc67_33 : block (columnOK true (flip 67) yv67 ws angular67) 33 1 = true := by decide +kernel
theorem yc67_34 : block (columnOK true (flip 67) yv67 ws angular67) 34 1 = true := by decide +kernel
theorem yc67_35 : block (columnOK true (flip 67) yv67 ws angular67) 35 1 = true := by decide +kernel
theorem yc67_36 : block (columnOK true (flip 67) yv67 ws angular67) 36 1 = true := by decide +kernel
theorem yc67_37 : block (columnOK true (flip 67) yv67 ws angular67) 37 1 = true := by decide +kernel
theorem yc67_38 : block (columnOK true (flip 67) yv67 ws angular67) 38 1 = true := by decide +kernel
theorem yc67_39 : block (columnOK true (flip 67) yv67 ws angular67) 39 1 = true := by decide +kernel
theorem yc67_40 : block (columnOK true (flip 67) yv67 ws angular67) 40 1 = true := by decide +kernel
theorem yc67_41 : block (columnOK true (flip 67) yv67 ws angular67) 41 1 = true := by decide +kernel
theorem yc67_42 : block (columnOK true (flip 67) yv67 ws angular67) 42 1 = true := by decide +kernel
theorem yc67_43 : block (columnOK true (flip 67) yv67 ws angular67) 43 1 = true := by decide +kernel
theorem yc67_44 : block (columnOK true (flip 67) yv67 ws angular67) 44 1 = true := by decide +kernel
theorem yc67_45 : block (columnOK true (flip 67) yv67 ws angular67) 45 1 = true := by decide +kernel
theorem yc67_46 : block (columnOK true (flip 67) yv67 ws angular67) 46 1 = true := by decide +kernel
theorem yc67_47 : block (columnOK true (flip 67) yv67 ws angular67) 47 1 = true := by decide +kernel
theorem yc67_48 : block (columnOK true (flip 67) yv67 ws angular67) 48 1 = true := by decide +kernel
theorem yc67_49 : block (columnOK true (flip 67) yv67 ws angular67) 49 1 = true := by decide +kernel
theorem yc67_50 : block (columnOK true (flip 67) yv67 ws angular67) 50 1 = true := by decide +kernel
theorem yc67_51 : block (columnOK true (flip 67) yv67 ws angular67) 51 1 = true := by decide +kernel
theorem yc67_52 : block (columnOK true (flip 67) yv67 ws angular67) 52 1 = true := by decide +kernel
theorem yc67_53 : block (columnOK true (flip 67) yv67 ws angular67) 53 1 = true := by decide +kernel
theorem yc67_54 : block (columnOK true (flip 67) yv67 ws angular67) 54 1 = true := by decide +kernel
theorem yc67_55 : block (columnOK true (flip 67) yv67 ws angular67) 55 1 = true := by decide +kernel
theorem yc67_56 : block (columnOK true (flip 67) yv67 ws angular67) 56 1 = true := by decide +kernel
theorem yc67_57 : block (columnOK true (flip 67) yv67 ws angular67) 57 1 = true := by decide +kernel
theorem yc67_58 : block (columnOK true (flip 67) yv67 ws angular67) 58 1 = true := by decide +kernel
theorem yc67_59 : block (columnOK true (flip 67) yv67 ws angular67) 59 1 = true := by decide +kernel
theorem yc67_60 : block (columnOK true (flip 67) yv67 ws angular67) 60 1 = true := by decide +kernel
theorem yc67 : every (columnOK true (flip 67) yv67 ws angular67) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc67_0 yc67_1 rfl rfl) yc67_2 rfl rfl) yc67_3 rfl rfl) yc67_4 rfl rfl) yc67_5 rfl rfl) yc67_6 rfl rfl) yc67_7 rfl rfl) yc67_8 rfl rfl) yc67_9 rfl rfl) yc67_10 rfl rfl) yc67_11 rfl rfl) yc67_12 rfl rfl) yc67_13 rfl rfl) yc67_14 rfl rfl) yc67_15 rfl rfl) yc67_16 rfl rfl) yc67_17 rfl rfl) yc67_18 rfl rfl) yc67_19 rfl rfl) yc67_20 rfl rfl) yc67_21 rfl rfl) yc67_22 rfl rfl) yc67_23 rfl rfl) yc67_24 rfl rfl) yc67_25 rfl rfl) yc67_26 rfl rfl) yc67_27 rfl rfl) yc67_28 rfl rfl) yc67_29 rfl rfl) yc67_30 rfl rfl) yc67_31 rfl rfl) yc67_32 rfl rfl) yc67_33 rfl rfl) yc67_34 rfl rfl) yc67_35 rfl rfl) yc67_36 rfl rfl) yc67_37 rfl rfl) yc67_38 rfl rfl) yc67_39 rfl rfl) yc67_40 rfl rfl) yc67_41 rfl rfl) yc67_42 rfl rfl) yc67_43 rfl rfl) yc67_44 rfl rfl) yc67_45 rfl rfl) yc67_46 rfl rfl) yc67_47 rfl rfl) yc67_48 rfl rfl) yc67_49 rfl rfl) yc67_50 rfl rfl) yc67_51 rfl rfl) yc67_52 rfl rfl) yc67_53 rfl rfl) yc67_54 rfl rfl) yc67_55 rfl rfl) yc67_56 rfl rfl) yc67_57 rfl rfl) yc67_58 rfl rfl) yc67_59 rfl rfl) yc67_60 rfl rfl)
theorem yl67 : link 1026 true (flip 67) (read b67) yv67 ws angular67 = true :=
  linkFull yt67 yc67 (by decide +kernel)
theorem mid67 : intermediateOK angular67 = true := by decide +kernel
theorem yc164_0 : block (columnOK true (flip 164) yv67 ws angular164) 0 1 = true := by decide +kernel
theorem yc164_1 : block (columnOK true (flip 164) yv67 ws angular164) 1 1 = true := by decide +kernel
theorem yc164_2 : block (columnOK true (flip 164) yv67 ws angular164) 2 1 = true := by decide +kernel
theorem yc164_3 : block (columnOK true (flip 164) yv67 ws angular164) 3 1 = true := by decide +kernel
theorem yc164_4 : block (columnOK true (flip 164) yv67 ws angular164) 4 1 = true := by decide +kernel
theorem yc164_5 : block (columnOK true (flip 164) yv67 ws angular164) 5 1 = true := by decide +kernel
theorem yc164_6 : block (columnOK true (flip 164) yv67 ws angular164) 6 1 = true := by decide +kernel
theorem yc164_7 : block (columnOK true (flip 164) yv67 ws angular164) 7 1 = true := by decide +kernel
theorem yc164_8 : block (columnOK true (flip 164) yv67 ws angular164) 8 1 = true := by decide +kernel
theorem yc164_9 : block (columnOK true (flip 164) yv67 ws angular164) 9 1 = true := by decide +kernel
theorem yc164_10 : block (columnOK true (flip 164) yv67 ws angular164) 10 1 = true := by decide +kernel
theorem yc164_11 : block (columnOK true (flip 164) yv67 ws angular164) 11 1 = true := by decide +kernel
theorem yc164_12 : block (columnOK true (flip 164) yv67 ws angular164) 12 1 = true := by decide +kernel
theorem yc164_13 : block (columnOK true (flip 164) yv67 ws angular164) 13 1 = true := by decide +kernel
theorem yc164_14 : block (columnOK true (flip 164) yv67 ws angular164) 14 1 = true := by decide +kernel
theorem yc164_15 : block (columnOK true (flip 164) yv67 ws angular164) 15 1 = true := by decide +kernel
theorem yc164_16 : block (columnOK true (flip 164) yv67 ws angular164) 16 1 = true := by decide +kernel
theorem yc164_17 : block (columnOK true (flip 164) yv67 ws angular164) 17 1 = true := by decide +kernel
theorem yc164_18 : block (columnOK true (flip 164) yv67 ws angular164) 18 1 = true := by decide +kernel
theorem yc164_19 : block (columnOK true (flip 164) yv67 ws angular164) 19 1 = true := by decide +kernel
theorem yc164_20 : block (columnOK true (flip 164) yv67 ws angular164) 20 1 = true := by decide +kernel
theorem yc164_21 : block (columnOK true (flip 164) yv67 ws angular164) 21 1 = true := by decide +kernel
theorem yc164_22 : block (columnOK true (flip 164) yv67 ws angular164) 22 1 = true := by decide +kernel
theorem yc164_23 : block (columnOK true (flip 164) yv67 ws angular164) 23 1 = true := by decide +kernel
theorem yc164_24 : block (columnOK true (flip 164) yv67 ws angular164) 24 1 = true := by decide +kernel
theorem yc164_25 : block (columnOK true (flip 164) yv67 ws angular164) 25 1 = true := by decide +kernel
theorem yc164_26 : block (columnOK true (flip 164) yv67 ws angular164) 26 1 = true := by decide +kernel
theorem yc164_27 : block (columnOK true (flip 164) yv67 ws angular164) 27 1 = true := by decide +kernel
theorem yc164_28 : block (columnOK true (flip 164) yv67 ws angular164) 28 1 = true := by decide +kernel
theorem yc164_29 : block (columnOK true (flip 164) yv67 ws angular164) 29 1 = true := by decide +kernel
theorem yc164_30 : block (columnOK true (flip 164) yv67 ws angular164) 30 1 = true := by decide +kernel
theorem yc164_31 : block (columnOK true (flip 164) yv67 ws angular164) 31 1 = true := by decide +kernel
theorem yc164_32 : block (columnOK true (flip 164) yv67 ws angular164) 32 1 = true := by decide +kernel
theorem yc164_33 : block (columnOK true (flip 164) yv67 ws angular164) 33 1 = true := by decide +kernel
theorem yc164_34 : block (columnOK true (flip 164) yv67 ws angular164) 34 1 = true := by decide +kernel
theorem yc164_35 : block (columnOK true (flip 164) yv67 ws angular164) 35 1 = true := by decide +kernel
theorem yc164_36 : block (columnOK true (flip 164) yv67 ws angular164) 36 1 = true := by decide +kernel
theorem yc164_37 : block (columnOK true (flip 164) yv67 ws angular164) 37 1 = true := by decide +kernel
theorem yc164_38 : block (columnOK true (flip 164) yv67 ws angular164) 38 1 = true := by decide +kernel
theorem yc164_39 : block (columnOK true (flip 164) yv67 ws angular164) 39 1 = true := by decide +kernel
theorem yc164_40 : block (columnOK true (flip 164) yv67 ws angular164) 40 1 = true := by decide +kernel
theorem yc164_41 : block (columnOK true (flip 164) yv67 ws angular164) 41 1 = true := by decide +kernel
theorem yc164_42 : block (columnOK true (flip 164) yv67 ws angular164) 42 1 = true := by decide +kernel
theorem yc164_43 : block (columnOK true (flip 164) yv67 ws angular164) 43 1 = true := by decide +kernel
theorem yc164_44 : block (columnOK true (flip 164) yv67 ws angular164) 44 1 = true := by decide +kernel
theorem yc164_45 : block (columnOK true (flip 164) yv67 ws angular164) 45 1 = true := by decide +kernel
theorem yc164_46 : block (columnOK true (flip 164) yv67 ws angular164) 46 1 = true := by decide +kernel
theorem yc164_47 : block (columnOK true (flip 164) yv67 ws angular164) 47 1 = true := by decide +kernel
theorem yc164_48 : block (columnOK true (flip 164) yv67 ws angular164) 48 1 = true := by decide +kernel
theorem yc164_49 : block (columnOK true (flip 164) yv67 ws angular164) 49 1 = true := by decide +kernel
theorem yc164_50 : block (columnOK true (flip 164) yv67 ws angular164) 50 1 = true := by decide +kernel
theorem yc164_51 : block (columnOK true (flip 164) yv67 ws angular164) 51 1 = true := by decide +kernel
theorem yc164_52 : block (columnOK true (flip 164) yv67 ws angular164) 52 1 = true := by decide +kernel
theorem yc164_53 : block (columnOK true (flip 164) yv67 ws angular164) 53 1 = true := by decide +kernel
theorem yc164_54 : block (columnOK true (flip 164) yv67 ws angular164) 54 1 = true := by decide +kernel
theorem yc164_55 : block (columnOK true (flip 164) yv67 ws angular164) 55 1 = true := by decide +kernel
theorem yc164_56 : block (columnOK true (flip 164) yv67 ws angular164) 56 1 = true := by decide +kernel
theorem yc164_57 : block (columnOK true (flip 164) yv67 ws angular164) 57 1 = true := by decide +kernel
theorem yc164_58 : block (columnOK true (flip 164) yv67 ws angular164) 58 1 = true := by decide +kernel
theorem yc164_59 : block (columnOK true (flip 164) yv67 ws angular164) 59 1 = true := by decide +kernel
theorem yc164_60 : block (columnOK true (flip 164) yv67 ws angular164) 60 1 = true := by decide +kernel
theorem yc164 : every (columnOK true (flip 164) yv67 ws angular164) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc164_0 yc164_1 rfl rfl) yc164_2 rfl rfl) yc164_3 rfl rfl) yc164_4 rfl rfl) yc164_5 rfl rfl) yc164_6 rfl rfl) yc164_7 rfl rfl) yc164_8 rfl rfl) yc164_9 rfl rfl) yc164_10 rfl rfl) yc164_11 rfl rfl) yc164_12 rfl rfl) yc164_13 rfl rfl) yc164_14 rfl rfl) yc164_15 rfl rfl) yc164_16 rfl rfl) yc164_17 rfl rfl) yc164_18 rfl rfl) yc164_19 rfl rfl) yc164_20 rfl rfl) yc164_21 rfl rfl) yc164_22 rfl rfl) yc164_23 rfl rfl) yc164_24 rfl rfl) yc164_25 rfl rfl) yc164_26 rfl rfl) yc164_27 rfl rfl) yc164_28 rfl rfl) yc164_29 rfl rfl) yc164_30 rfl rfl) yc164_31 rfl rfl) yc164_32 rfl rfl) yc164_33 rfl rfl) yc164_34 rfl rfl) yc164_35 rfl rfl) yc164_36 rfl rfl) yc164_37 rfl rfl) yc164_38 rfl rfl) yc164_39 rfl rfl) yc164_40 rfl rfl) yc164_41 rfl rfl) yc164_42 rfl rfl) yc164_43 rfl rfl) yc164_44 rfl rfl) yc164_45 rfl rfl) yc164_46 rfl rfl) yc164_47 rfl rfl) yc164_48 rfl rfl) yc164_49 rfl rfl) yc164_50 rfl rfl) yc164_51 rfl rfl) yc164_52 rfl rfl) yc164_53 rfl rfl) yc164_54 rfl rfl) yc164_55 rfl rfl) yc164_56 rfl rfl) yc164_57 rfl rfl) yc164_58 rfl rfl) yc164_59 rfl rfl) yc164_60 rfl rfl)
theorem yl164 : link 1026 true (flip 164) (read b67) yv67 ws angular164 = true :=
  linkFull yt67 yc164 (by decide +kernel)
theorem mid164 : intermediateOK angular164 = true := by decide +kernel
