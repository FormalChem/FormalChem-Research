import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a85 : Data := yReal 85
def b85 : Data := yImag 85
theorem yr85_0 : block (angChecks 85 a85 b85) 0 34 = true := angBlock_to_block 85 a85 b85 0 34 (by decide +kernel)
theorem yr85_1 : block (angChecks 85 a85 b85) 34 34 = true := angBlock_to_block 85 a85 b85 34 34 (by decide +kernel)
theorem yr85_2 : block (angChecks 85 a85 b85) 68 34 = true := angBlock_to_block 85 a85 b85 68 34 (by decide +kernel)
theorem yr85_3 : block (angChecks 85 a85 b85) 102 34 = true := angBlock_to_block 85 a85 b85 102 34 (by decide +kernel)
theorem yr85_4 : block (angChecks 85 a85 b85) 136 34 = true := angBlock_to_block 85 a85 b85 136 34 (by decide +kernel)
theorem yr85_5 : block (angChecks 85 a85 b85) 170 34 = true := angBlock_to_block 85 a85 b85 170 34 (by decide +kernel)
theorem yr85_6 : block (angChecks 85 a85 b85) 204 34 = true := angBlock_to_block 85 a85 b85 204 34 (by decide +kernel)
theorem yr85_7 : block (angChecks 85 a85 b85) 238 34 = true := angBlock_to_block 85 a85 b85 238 34 (by decide +kernel)
theorem yr85_8 : block (angChecks 85 a85 b85) 272 34 = true := angBlock_to_block 85 a85 b85 272 34 (by decide +kernel)
theorem yr85_9 : block (angChecks 85 a85 b85) 306 34 = true := angBlock_to_block 85 a85 b85 306 34 (by decide +kernel)
theorem yr85_10 : block (angChecks 85 a85 b85) 340 34 = true := angBlock_to_block 85 a85 b85 340 34 (by decide +kernel)
theorem yr85_11 : block (angChecks 85 a85 b85) 374 34 = true := angBlock_to_block 85 a85 b85 374 34 (by decide +kernel)
theorem yr85_12 : block (angChecks 85 a85 b85) 408 34 = true := angBlock_to_block 85 a85 b85 408 34 (by decide +kernel)
theorem yr85_13 : block (angChecks 85 a85 b85) 442 34 = true := angBlock_to_block 85 a85 b85 442 34 (by decide +kernel)
theorem yr85_14 : block (angChecks 85 a85 b85) 476 34 = true := angBlock_to_block 85 a85 b85 476 34 (by decide +kernel)
theorem yr85_15 : block (angChecks 85 a85 b85) 510 34 = true := angBlock_to_block 85 a85 b85 510 34 (by decide +kernel)
theorem yr85_16 : block (angChecks 85 a85 b85) 544 34 = true := angBlock_to_block 85 a85 b85 544 34 (by decide +kernel)
theorem yr85_17 : block (angChecks 85 a85 b85) 578 34 = true := angBlock_to_block 85 a85 b85 578 34 (by decide +kernel)
theorem yr85_18 : block (angChecks 85 a85 b85) 612 34 = true := angBlock_to_block 85 a85 b85 612 34 (by decide +kernel)
theorem yr85_19 : block (angChecks 85 a85 b85) 646 34 = true := angBlock_to_block 85 a85 b85 646 34 (by decide +kernel)
theorem yr85_20 : block (angChecks 85 a85 b85) 680 34 = true := angBlock_to_block 85 a85 b85 680 34 (by decide +kernel)
theorem yr85_21 : block (angChecks 85 a85 b85) 714 34 = true := angBlock_to_block 85 a85 b85 714 34 (by decide +kernel)
theorem yr85_22 : block (angChecks 85 a85 b85) 748 34 = true := angBlock_to_block 85 a85 b85 748 34 (by decide +kernel)
theorem yr85_23 : block (angChecks 85 a85 b85) 782 34 = true := angBlock_to_block 85 a85 b85 782 34 (by decide +kernel)
theorem yr85_24 : block (angChecks 85 a85 b85) 816 34 = true := angBlock_to_block 85 a85 b85 816 34 (by decide +kernel)
theorem yr85_25 : block (angChecks 85 a85 b85) 850 34 = true := angBlock_to_block 85 a85 b85 850 34 (by decide +kernel)
theorem yr85_26 : block (angChecks 85 a85 b85) 884 34 = true := angBlock_to_block 85 a85 b85 884 34 (by decide +kernel)
theorem yr85_27 : block (angChecks 85 a85 b85) 918 34 = true := angBlock_to_block 85 a85 b85 918 34 (by decide +kernel)
theorem yr85_28 : block (angChecks 85 a85 b85) 952 34 = true := angBlock_to_block 85 a85 b85 952 34 (by decide +kernel)
theorem yr85_29 : block (angChecks 85 a85 b85) 986 34 = true := angBlock_to_block 85 a85 b85 986 34 (by decide +kernel)
theorem yr85_30 : block (angChecks 85 a85 b85) 1020 6 = true := angBlock_to_block 85 a85 b85 1020 6 (by decide +kernel)
theorem yr85 : angularOK (ycell 85) (read a85) (read b85) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr85_0 yr85_1 rfl rfl) yr85_2 rfl rfl) yr85_3 rfl rfl) yr85_4 rfl rfl) yr85_5 rfl rfl) yr85_6 rfl rfl) yr85_7 rfl rfl) yr85_8 rfl rfl) yr85_9 rfl rfl) yr85_10 rfl rfl) yr85_11 rfl rfl) yr85_12 rfl rfl) yr85_13 rfl rfl) yr85_14 rfl rfl) yr85_15 rfl rfl) yr85_16 rfl rfl) yr85_17 rfl rfl) yr85_18 rfl rfl) yr85_19 rfl rfl) yr85_20 rfl rfl) yr85_21 rfl rfl) yr85_22 rfl rfl) yr85_23 rfl rfl) yr85_24 rfl rfl) yr85_25 rfl rfl) yr85_26 rfl rfl) yr85_27 rfl rfl) yr85_28 rfl rfl) yr85_29 rfl rfl) yr85_30 rfl rfl) (by decide +kernel)

def yv85 : PackedRows := yPacked 85
theorem yt85_0 : block (taylorOK (read b85) yv85) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 0 65 (by decide +kernel)
theorem yt85_1 : block (taylorOK (read b85) yv85) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 65 65 (by decide +kernel)
theorem yt85_2 : block (taylorOK (read b85) yv85) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 130 65 (by decide +kernel)
theorem yt85_3 : block (taylorOK (read b85) yv85) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 195 65 (by decide +kernel)
theorem yt85_4 : block (taylorOK (read b85) yv85) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 260 65 (by decide +kernel)
theorem yt85_5 : block (taylorOK (read b85) yv85) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 325 65 (by decide +kernel)
theorem yt85_6 : block (taylorOK (read b85) yv85) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 390 65 (by decide +kernel)
theorem yt85_7 : block (taylorOK (read b85) yv85) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 455 65 (by decide +kernel)
theorem yt85_8 : block (taylorOK (read b85) yv85) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 520 65 (by decide +kernel)
theorem yt85_9 : block (taylorOK (read b85) yv85) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 585 65 (by decide +kernel)
theorem yt85_10 : block (taylorOK (read b85) yv85) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 650 65 (by decide +kernel)
theorem yt85_11 : block (taylorOK (read b85) yv85) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 715 65 (by decide +kernel)
theorem yt85_12 : block (taylorOK (read b85) yv85) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 780 65 (by decide +kernel)
theorem yt85_13 : block (taylorOK (read b85) yv85) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 845 65 (by decide +kernel)
theorem yt85_14 : block (taylorOK (read b85) yv85) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 910 65 (by decide +kernel)
theorem yt85_15 : block (taylorOK (read b85) yv85) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b85 yv85 975 51 (by decide +kernel)
theorem yt85 : every (taylorOK (read b85) yv85) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt85_0 yt85_1 rfl rfl) yt85_2 rfl rfl) yt85_3 rfl rfl) yt85_4 rfl rfl) yt85_5 rfl rfl) yt85_6 rfl rfl) yt85_7 rfl rfl) yt85_8 rfl rfl) yt85_9 rfl rfl) yt85_10 rfl rfl) yt85_11 rfl rfl) yt85_12 rfl rfl) yt85_13 rfl rfl) yt85_14 rfl rfl) yt85_15 rfl rfl)
theorem yc85_0 : block (columnOK true (flip 85) yv85 ws angular85) 0 1 = true := by decide +kernel
theorem yc85_1 : block (columnOK true (flip 85) yv85 ws angular85) 1 1 = true := by decide +kernel
theorem yc85_2 : block (columnOK true (flip 85) yv85 ws angular85) 2 1 = true := by decide +kernel
theorem yc85_3 : block (columnOK true (flip 85) yv85 ws angular85) 3 1 = true := by decide +kernel
theorem yc85_4 : block (columnOK true (flip 85) yv85 ws angular85) 4 1 = true := by decide +kernel
theorem yc85_5 : block (columnOK true (flip 85) yv85 ws angular85) 5 1 = true := by decide +kernel
theorem yc85_6 : block (columnOK true (flip 85) yv85 ws angular85) 6 1 = true := by decide +kernel
theorem yc85_7 : block (columnOK true (flip 85) yv85 ws angular85) 7 1 = true := by decide +kernel
theorem yc85_8 : block (columnOK true (flip 85) yv85 ws angular85) 8 1 = true := by decide +kernel
theorem yc85_9 : block (columnOK true (flip 85) yv85 ws angular85) 9 1 = true := by decide +kernel
theorem yc85_10 : block (columnOK true (flip 85) yv85 ws angular85) 10 1 = true := by decide +kernel
theorem yc85_11 : block (columnOK true (flip 85) yv85 ws angular85) 11 1 = true := by decide +kernel
theorem yc85_12 : block (columnOK true (flip 85) yv85 ws angular85) 12 1 = true := by decide +kernel
theorem yc85_13 : block (columnOK true (flip 85) yv85 ws angular85) 13 1 = true := by decide +kernel
theorem yc85_14 : block (columnOK true (flip 85) yv85 ws angular85) 14 1 = true := by decide +kernel
theorem yc85_15 : block (columnOK true (flip 85) yv85 ws angular85) 15 1 = true := by decide +kernel
theorem yc85_16 : block (columnOK true (flip 85) yv85 ws angular85) 16 1 = true := by decide +kernel
theorem yc85_17 : block (columnOK true (flip 85) yv85 ws angular85) 17 1 = true := by decide +kernel
theorem yc85_18 : block (columnOK true (flip 85) yv85 ws angular85) 18 1 = true := by decide +kernel
theorem yc85_19 : block (columnOK true (flip 85) yv85 ws angular85) 19 1 = true := by decide +kernel
theorem yc85_20 : block (columnOK true (flip 85) yv85 ws angular85) 20 1 = true := by decide +kernel
theorem yc85_21 : block (columnOK true (flip 85) yv85 ws angular85) 21 1 = true := by decide +kernel
theorem yc85_22 : block (columnOK true (flip 85) yv85 ws angular85) 22 1 = true := by decide +kernel
theorem yc85_23 : block (columnOK true (flip 85) yv85 ws angular85) 23 1 = true := by decide +kernel
theorem yc85_24 : block (columnOK true (flip 85) yv85 ws angular85) 24 1 = true := by decide +kernel
theorem yc85_25 : block (columnOK true (flip 85) yv85 ws angular85) 25 1 = true := by decide +kernel
theorem yc85_26 : block (columnOK true (flip 85) yv85 ws angular85) 26 1 = true := by decide +kernel
theorem yc85_27 : block (columnOK true (flip 85) yv85 ws angular85) 27 1 = true := by decide +kernel
theorem yc85_28 : block (columnOK true (flip 85) yv85 ws angular85) 28 1 = true := by decide +kernel
theorem yc85_29 : block (columnOK true (flip 85) yv85 ws angular85) 29 1 = true := by decide +kernel
theorem yc85_30 : block (columnOK true (flip 85) yv85 ws angular85) 30 1 = true := by decide +kernel
theorem yc85_31 : block (columnOK true (flip 85) yv85 ws angular85) 31 1 = true := by decide +kernel
theorem yc85_32 : block (columnOK true (flip 85) yv85 ws angular85) 32 1 = true := by decide +kernel
theorem yc85_33 : block (columnOK true (flip 85) yv85 ws angular85) 33 1 = true := by decide +kernel
theorem yc85_34 : block (columnOK true (flip 85) yv85 ws angular85) 34 1 = true := by decide +kernel
theorem yc85_35 : block (columnOK true (flip 85) yv85 ws angular85) 35 1 = true := by decide +kernel
theorem yc85_36 : block (columnOK true (flip 85) yv85 ws angular85) 36 1 = true := by decide +kernel
theorem yc85_37 : block (columnOK true (flip 85) yv85 ws angular85) 37 1 = true := by decide +kernel
theorem yc85_38 : block (columnOK true (flip 85) yv85 ws angular85) 38 1 = true := by decide +kernel
theorem yc85_39 : block (columnOK true (flip 85) yv85 ws angular85) 39 1 = true := by decide +kernel
theorem yc85_40 : block (columnOK true (flip 85) yv85 ws angular85) 40 1 = true := by decide +kernel
theorem yc85_41 : block (columnOK true (flip 85) yv85 ws angular85) 41 1 = true := by decide +kernel
theorem yc85_42 : block (columnOK true (flip 85) yv85 ws angular85) 42 1 = true := by decide +kernel
theorem yc85_43 : block (columnOK true (flip 85) yv85 ws angular85) 43 1 = true := by decide +kernel
theorem yc85_44 : block (columnOK true (flip 85) yv85 ws angular85) 44 1 = true := by decide +kernel
theorem yc85_45 : block (columnOK true (flip 85) yv85 ws angular85) 45 1 = true := by decide +kernel
theorem yc85_46 : block (columnOK true (flip 85) yv85 ws angular85) 46 1 = true := by decide +kernel
theorem yc85_47 : block (columnOK true (flip 85) yv85 ws angular85) 47 1 = true := by decide +kernel
theorem yc85_48 : block (columnOK true (flip 85) yv85 ws angular85) 48 1 = true := by decide +kernel
theorem yc85_49 : block (columnOK true (flip 85) yv85 ws angular85) 49 1 = true := by decide +kernel
theorem yc85_50 : block (columnOK true (flip 85) yv85 ws angular85) 50 1 = true := by decide +kernel
theorem yc85_51 : block (columnOK true (flip 85) yv85 ws angular85) 51 1 = true := by decide +kernel
theorem yc85_52 : block (columnOK true (flip 85) yv85 ws angular85) 52 1 = true := by decide +kernel
theorem yc85_53 : block (columnOK true (flip 85) yv85 ws angular85) 53 1 = true := by decide +kernel
theorem yc85_54 : block (columnOK true (flip 85) yv85 ws angular85) 54 1 = true := by decide +kernel
theorem yc85_55 : block (columnOK true (flip 85) yv85 ws angular85) 55 1 = true := by decide +kernel
theorem yc85_56 : block (columnOK true (flip 85) yv85 ws angular85) 56 1 = true := by decide +kernel
theorem yc85_57 : block (columnOK true (flip 85) yv85 ws angular85) 57 1 = true := by decide +kernel
theorem yc85_58 : block (columnOK true (flip 85) yv85 ws angular85) 58 1 = true := by decide +kernel
theorem yc85_59 : block (columnOK true (flip 85) yv85 ws angular85) 59 1 = true := by decide +kernel
theorem yc85_60 : block (columnOK true (flip 85) yv85 ws angular85) 60 1 = true := by decide +kernel
theorem yc85 : every (columnOK true (flip 85) yv85 ws angular85) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc85_0 yc85_1 rfl rfl) yc85_2 rfl rfl) yc85_3 rfl rfl) yc85_4 rfl rfl) yc85_5 rfl rfl) yc85_6 rfl rfl) yc85_7 rfl rfl) yc85_8 rfl rfl) yc85_9 rfl rfl) yc85_10 rfl rfl) yc85_11 rfl rfl) yc85_12 rfl rfl) yc85_13 rfl rfl) yc85_14 rfl rfl) yc85_15 rfl rfl) yc85_16 rfl rfl) yc85_17 rfl rfl) yc85_18 rfl rfl) yc85_19 rfl rfl) yc85_20 rfl rfl) yc85_21 rfl rfl) yc85_22 rfl rfl) yc85_23 rfl rfl) yc85_24 rfl rfl) yc85_25 rfl rfl) yc85_26 rfl rfl) yc85_27 rfl rfl) yc85_28 rfl rfl) yc85_29 rfl rfl) yc85_30 rfl rfl) yc85_31 rfl rfl) yc85_32 rfl rfl) yc85_33 rfl rfl) yc85_34 rfl rfl) yc85_35 rfl rfl) yc85_36 rfl rfl) yc85_37 rfl rfl) yc85_38 rfl rfl) yc85_39 rfl rfl) yc85_40 rfl rfl) yc85_41 rfl rfl) yc85_42 rfl rfl) yc85_43 rfl rfl) yc85_44 rfl rfl) yc85_45 rfl rfl) yc85_46 rfl rfl) yc85_47 rfl rfl) yc85_48 rfl rfl) yc85_49 rfl rfl) yc85_50 rfl rfl) yc85_51 rfl rfl) yc85_52 rfl rfl) yc85_53 rfl rfl) yc85_54 rfl rfl) yc85_55 rfl rfl) yc85_56 rfl rfl) yc85_57 rfl rfl) yc85_58 rfl rfl) yc85_59 rfl rfl) yc85_60 rfl rfl)
theorem yl85 : link 1026 true (flip 85) (read b85) yv85 ws angular85 = true :=
  linkFull yt85 yc85 (by decide +kernel)
theorem mid85 : intermediateOK angular85 = true := by decide +kernel
theorem yc182_0 : block (columnOK true (flip 182) yv85 ws angular182) 0 1 = true := by decide +kernel
theorem yc182_1 : block (columnOK true (flip 182) yv85 ws angular182) 1 1 = true := by decide +kernel
theorem yc182_2 : block (columnOK true (flip 182) yv85 ws angular182) 2 1 = true := by decide +kernel
theorem yc182_3 : block (columnOK true (flip 182) yv85 ws angular182) 3 1 = true := by decide +kernel
theorem yc182_4 : block (columnOK true (flip 182) yv85 ws angular182) 4 1 = true := by decide +kernel
theorem yc182_5 : block (columnOK true (flip 182) yv85 ws angular182) 5 1 = true := by decide +kernel
theorem yc182_6 : block (columnOK true (flip 182) yv85 ws angular182) 6 1 = true := by decide +kernel
theorem yc182_7 : block (columnOK true (flip 182) yv85 ws angular182) 7 1 = true := by decide +kernel
theorem yc182_8 : block (columnOK true (flip 182) yv85 ws angular182) 8 1 = true := by decide +kernel
theorem yc182_9 : block (columnOK true (flip 182) yv85 ws angular182) 9 1 = true := by decide +kernel
theorem yc182_10 : block (columnOK true (flip 182) yv85 ws angular182) 10 1 = true := by decide +kernel
theorem yc182_11 : block (columnOK true (flip 182) yv85 ws angular182) 11 1 = true := by decide +kernel
theorem yc182_12 : block (columnOK true (flip 182) yv85 ws angular182) 12 1 = true := by decide +kernel
theorem yc182_13 : block (columnOK true (flip 182) yv85 ws angular182) 13 1 = true := by decide +kernel
theorem yc182_14 : block (columnOK true (flip 182) yv85 ws angular182) 14 1 = true := by decide +kernel
theorem yc182_15 : block (columnOK true (flip 182) yv85 ws angular182) 15 1 = true := by decide +kernel
theorem yc182_16 : block (columnOK true (flip 182) yv85 ws angular182) 16 1 = true := by decide +kernel
theorem yc182_17 : block (columnOK true (flip 182) yv85 ws angular182) 17 1 = true := by decide +kernel
theorem yc182_18 : block (columnOK true (flip 182) yv85 ws angular182) 18 1 = true := by decide +kernel
theorem yc182_19 : block (columnOK true (flip 182) yv85 ws angular182) 19 1 = true := by decide +kernel
theorem yc182_20 : block (columnOK true (flip 182) yv85 ws angular182) 20 1 = true := by decide +kernel
theorem yc182_21 : block (columnOK true (flip 182) yv85 ws angular182) 21 1 = true := by decide +kernel
theorem yc182_22 : block (columnOK true (flip 182) yv85 ws angular182) 22 1 = true := by decide +kernel
theorem yc182_23 : block (columnOK true (flip 182) yv85 ws angular182) 23 1 = true := by decide +kernel
theorem yc182_24 : block (columnOK true (flip 182) yv85 ws angular182) 24 1 = true := by decide +kernel
theorem yc182_25 : block (columnOK true (flip 182) yv85 ws angular182) 25 1 = true := by decide +kernel
theorem yc182_26 : block (columnOK true (flip 182) yv85 ws angular182) 26 1 = true := by decide +kernel
theorem yc182_27 : block (columnOK true (flip 182) yv85 ws angular182) 27 1 = true := by decide +kernel
theorem yc182_28 : block (columnOK true (flip 182) yv85 ws angular182) 28 1 = true := by decide +kernel
theorem yc182_29 : block (columnOK true (flip 182) yv85 ws angular182) 29 1 = true := by decide +kernel
theorem yc182_30 : block (columnOK true (flip 182) yv85 ws angular182) 30 1 = true := by decide +kernel
theorem yc182_31 : block (columnOK true (flip 182) yv85 ws angular182) 31 1 = true := by decide +kernel
theorem yc182_32 : block (columnOK true (flip 182) yv85 ws angular182) 32 1 = true := by decide +kernel
theorem yc182_33 : block (columnOK true (flip 182) yv85 ws angular182) 33 1 = true := by decide +kernel
theorem yc182_34 : block (columnOK true (flip 182) yv85 ws angular182) 34 1 = true := by decide +kernel
theorem yc182_35 : block (columnOK true (flip 182) yv85 ws angular182) 35 1 = true := by decide +kernel
theorem yc182_36 : block (columnOK true (flip 182) yv85 ws angular182) 36 1 = true := by decide +kernel
theorem yc182_37 : block (columnOK true (flip 182) yv85 ws angular182) 37 1 = true := by decide +kernel
theorem yc182_38 : block (columnOK true (flip 182) yv85 ws angular182) 38 1 = true := by decide +kernel
theorem yc182_39 : block (columnOK true (flip 182) yv85 ws angular182) 39 1 = true := by decide +kernel
theorem yc182_40 : block (columnOK true (flip 182) yv85 ws angular182) 40 1 = true := by decide +kernel
theorem yc182_41 : block (columnOK true (flip 182) yv85 ws angular182) 41 1 = true := by decide +kernel
theorem yc182_42 : block (columnOK true (flip 182) yv85 ws angular182) 42 1 = true := by decide +kernel
theorem yc182_43 : block (columnOK true (flip 182) yv85 ws angular182) 43 1 = true := by decide +kernel
theorem yc182_44 : block (columnOK true (flip 182) yv85 ws angular182) 44 1 = true := by decide +kernel
theorem yc182_45 : block (columnOK true (flip 182) yv85 ws angular182) 45 1 = true := by decide +kernel
theorem yc182_46 : block (columnOK true (flip 182) yv85 ws angular182) 46 1 = true := by decide +kernel
theorem yc182_47 : block (columnOK true (flip 182) yv85 ws angular182) 47 1 = true := by decide +kernel
theorem yc182_48 : block (columnOK true (flip 182) yv85 ws angular182) 48 1 = true := by decide +kernel
theorem yc182_49 : block (columnOK true (flip 182) yv85 ws angular182) 49 1 = true := by decide +kernel
theorem yc182_50 : block (columnOK true (flip 182) yv85 ws angular182) 50 1 = true := by decide +kernel
theorem yc182_51 : block (columnOK true (flip 182) yv85 ws angular182) 51 1 = true := by decide +kernel
theorem yc182_52 : block (columnOK true (flip 182) yv85 ws angular182) 52 1 = true := by decide +kernel
theorem yc182_53 : block (columnOK true (flip 182) yv85 ws angular182) 53 1 = true := by decide +kernel
theorem yc182_54 : block (columnOK true (flip 182) yv85 ws angular182) 54 1 = true := by decide +kernel
theorem yc182_55 : block (columnOK true (flip 182) yv85 ws angular182) 55 1 = true := by decide +kernel
theorem yc182_56 : block (columnOK true (flip 182) yv85 ws angular182) 56 1 = true := by decide +kernel
theorem yc182_57 : block (columnOK true (flip 182) yv85 ws angular182) 57 1 = true := by decide +kernel
theorem yc182_58 : block (columnOK true (flip 182) yv85 ws angular182) 58 1 = true := by decide +kernel
theorem yc182_59 : block (columnOK true (flip 182) yv85 ws angular182) 59 1 = true := by decide +kernel
theorem yc182_60 : block (columnOK true (flip 182) yv85 ws angular182) 60 1 = true := by decide +kernel
theorem yc182 : every (columnOK true (flip 182) yv85 ws angular182) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc182_0 yc182_1 rfl rfl) yc182_2 rfl rfl) yc182_3 rfl rfl) yc182_4 rfl rfl) yc182_5 rfl rfl) yc182_6 rfl rfl) yc182_7 rfl rfl) yc182_8 rfl rfl) yc182_9 rfl rfl) yc182_10 rfl rfl) yc182_11 rfl rfl) yc182_12 rfl rfl) yc182_13 rfl rfl) yc182_14 rfl rfl) yc182_15 rfl rfl) yc182_16 rfl rfl) yc182_17 rfl rfl) yc182_18 rfl rfl) yc182_19 rfl rfl) yc182_20 rfl rfl) yc182_21 rfl rfl) yc182_22 rfl rfl) yc182_23 rfl rfl) yc182_24 rfl rfl) yc182_25 rfl rfl) yc182_26 rfl rfl) yc182_27 rfl rfl) yc182_28 rfl rfl) yc182_29 rfl rfl) yc182_30 rfl rfl) yc182_31 rfl rfl) yc182_32 rfl rfl) yc182_33 rfl rfl) yc182_34 rfl rfl) yc182_35 rfl rfl) yc182_36 rfl rfl) yc182_37 rfl rfl) yc182_38 rfl rfl) yc182_39 rfl rfl) yc182_40 rfl rfl) yc182_41 rfl rfl) yc182_42 rfl rfl) yc182_43 rfl rfl) yc182_44 rfl rfl) yc182_45 rfl rfl) yc182_46 rfl rfl) yc182_47 rfl rfl) yc182_48 rfl rfl) yc182_49 rfl rfl) yc182_50 rfl rfl) yc182_51 rfl rfl) yc182_52 rfl rfl) yc182_53 rfl rfl) yc182_54 rfl rfl) yc182_55 rfl rfl) yc182_56 rfl rfl) yc182_57 rfl rfl) yc182_58 rfl rfl) yc182_59 rfl rfl) yc182_60 rfl rfl)
theorem yl182 : link 1026 true (flip 182) (read b85) yv85 ws angular182 = true :=
  linkFull yt85 yc182 (by decide +kernel)
theorem mid182 : intermediateOK angular182 = true := by decide +kernel
