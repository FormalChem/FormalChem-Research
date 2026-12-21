import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a10 : Data := yReal 10
def b10 : Data := yImag 10
theorem yr10_0 : block (angChecks 10 a10 b10) 0 34 = true := angBlock_to_block 10 a10 b10 0 34 (by decide +kernel)
theorem yr10_1 : block (angChecks 10 a10 b10) 34 34 = true := angBlock_to_block 10 a10 b10 34 34 (by decide +kernel)
theorem yr10_2 : block (angChecks 10 a10 b10) 68 34 = true := angBlock_to_block 10 a10 b10 68 34 (by decide +kernel)
theorem yr10_3 : block (angChecks 10 a10 b10) 102 34 = true := angBlock_to_block 10 a10 b10 102 34 (by decide +kernel)
theorem yr10_4 : block (angChecks 10 a10 b10) 136 34 = true := angBlock_to_block 10 a10 b10 136 34 (by decide +kernel)
theorem yr10_5 : block (angChecks 10 a10 b10) 170 34 = true := angBlock_to_block 10 a10 b10 170 34 (by decide +kernel)
theorem yr10_6 : block (angChecks 10 a10 b10) 204 34 = true := angBlock_to_block 10 a10 b10 204 34 (by decide +kernel)
theorem yr10_7 : block (angChecks 10 a10 b10) 238 34 = true := angBlock_to_block 10 a10 b10 238 34 (by decide +kernel)
theorem yr10_8 : block (angChecks 10 a10 b10) 272 34 = true := angBlock_to_block 10 a10 b10 272 34 (by decide +kernel)
theorem yr10_9 : block (angChecks 10 a10 b10) 306 34 = true := angBlock_to_block 10 a10 b10 306 34 (by decide +kernel)
theorem yr10_10 : block (angChecks 10 a10 b10) 340 34 = true := angBlock_to_block 10 a10 b10 340 34 (by decide +kernel)
theorem yr10_11 : block (angChecks 10 a10 b10) 374 34 = true := angBlock_to_block 10 a10 b10 374 34 (by decide +kernel)
theorem yr10_12 : block (angChecks 10 a10 b10) 408 34 = true := angBlock_to_block 10 a10 b10 408 34 (by decide +kernel)
theorem yr10_13 : block (angChecks 10 a10 b10) 442 34 = true := angBlock_to_block 10 a10 b10 442 34 (by decide +kernel)
theorem yr10_14 : block (angChecks 10 a10 b10) 476 34 = true := angBlock_to_block 10 a10 b10 476 34 (by decide +kernel)
theorem yr10_15 : block (angChecks 10 a10 b10) 510 34 = true := angBlock_to_block 10 a10 b10 510 34 (by decide +kernel)
theorem yr10_16 : block (angChecks 10 a10 b10) 544 34 = true := angBlock_to_block 10 a10 b10 544 34 (by decide +kernel)
theorem yr10_17 : block (angChecks 10 a10 b10) 578 34 = true := angBlock_to_block 10 a10 b10 578 34 (by decide +kernel)
theorem yr10_18 : block (angChecks 10 a10 b10) 612 34 = true := angBlock_to_block 10 a10 b10 612 34 (by decide +kernel)
theorem yr10_19 : block (angChecks 10 a10 b10) 646 34 = true := angBlock_to_block 10 a10 b10 646 34 (by decide +kernel)
theorem yr10_20 : block (angChecks 10 a10 b10) 680 34 = true := angBlock_to_block 10 a10 b10 680 34 (by decide +kernel)
theorem yr10_21 : block (angChecks 10 a10 b10) 714 34 = true := angBlock_to_block 10 a10 b10 714 34 (by decide +kernel)
theorem yr10_22 : block (angChecks 10 a10 b10) 748 34 = true := angBlock_to_block 10 a10 b10 748 34 (by decide +kernel)
theorem yr10_23 : block (angChecks 10 a10 b10) 782 34 = true := angBlock_to_block 10 a10 b10 782 34 (by decide +kernel)
theorem yr10_24 : block (angChecks 10 a10 b10) 816 34 = true := angBlock_to_block 10 a10 b10 816 34 (by decide +kernel)
theorem yr10_25 : block (angChecks 10 a10 b10) 850 34 = true := angBlock_to_block 10 a10 b10 850 34 (by decide +kernel)
theorem yr10_26 : block (angChecks 10 a10 b10) 884 34 = true := angBlock_to_block 10 a10 b10 884 34 (by decide +kernel)
theorem yr10_27 : block (angChecks 10 a10 b10) 918 34 = true := angBlock_to_block 10 a10 b10 918 34 (by decide +kernel)
theorem yr10_28 : block (angChecks 10 a10 b10) 952 34 = true := angBlock_to_block 10 a10 b10 952 34 (by decide +kernel)
theorem yr10_29 : block (angChecks 10 a10 b10) 986 34 = true := angBlock_to_block 10 a10 b10 986 34 (by decide +kernel)
theorem yr10_30 : block (angChecks 10 a10 b10) 1020 6 = true := angBlock_to_block 10 a10 b10 1020 6 (by decide +kernel)
theorem yr10 : angularOK (ycell 10) (read a10) (read b10) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr10_0 yr10_1 rfl rfl) yr10_2 rfl rfl) yr10_3 rfl rfl) yr10_4 rfl rfl) yr10_5 rfl rfl) yr10_6 rfl rfl) yr10_7 rfl rfl) yr10_8 rfl rfl) yr10_9 rfl rfl) yr10_10 rfl rfl) yr10_11 rfl rfl) yr10_12 rfl rfl) yr10_13 rfl rfl) yr10_14 rfl rfl) yr10_15 rfl rfl) yr10_16 rfl rfl) yr10_17 rfl rfl) yr10_18 rfl rfl) yr10_19 rfl rfl) yr10_20 rfl rfl) yr10_21 rfl rfl) yr10_22 rfl rfl) yr10_23 rfl rfl) yr10_24 rfl rfl) yr10_25 rfl rfl) yr10_26 rfl rfl) yr10_27 rfl rfl) yr10_28 rfl rfl) yr10_29 rfl rfl) yr10_30 rfl rfl) (by decide +kernel)

def yv10 : PackedRows := yPacked 10
theorem yt10_0 : block (taylorOK (read b10) yv10) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 0 65 (by decide +kernel)
theorem yt10_1 : block (taylorOK (read b10) yv10) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 65 65 (by decide +kernel)
theorem yt10_2 : block (taylorOK (read b10) yv10) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 130 65 (by decide +kernel)
theorem yt10_3 : block (taylorOK (read b10) yv10) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 195 65 (by decide +kernel)
theorem yt10_4 : block (taylorOK (read b10) yv10) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 260 65 (by decide +kernel)
theorem yt10_5 : block (taylorOK (read b10) yv10) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 325 65 (by decide +kernel)
theorem yt10_6 : block (taylorOK (read b10) yv10) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 390 65 (by decide +kernel)
theorem yt10_7 : block (taylorOK (read b10) yv10) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 455 65 (by decide +kernel)
theorem yt10_8 : block (taylorOK (read b10) yv10) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 520 65 (by decide +kernel)
theorem yt10_9 : block (taylorOK (read b10) yv10) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 585 65 (by decide +kernel)
theorem yt10_10 : block (taylorOK (read b10) yv10) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 650 65 (by decide +kernel)
theorem yt10_11 : block (taylorOK (read b10) yv10) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 715 65 (by decide +kernel)
theorem yt10_12 : block (taylorOK (read b10) yv10) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 780 65 (by decide +kernel)
theorem yt10_13 : block (taylorOK (read b10) yv10) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 845 65 (by decide +kernel)
theorem yt10_14 : block (taylorOK (read b10) yv10) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 910 65 (by decide +kernel)
theorem yt10_15 : block (taylorOK (read b10) yv10) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b10 yv10 975 51 (by decide +kernel)
theorem yt10 : every (taylorOK (read b10) yv10) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt10_0 yt10_1 rfl rfl) yt10_2 rfl rfl) yt10_3 rfl rfl) yt10_4 rfl rfl) yt10_5 rfl rfl) yt10_6 rfl rfl) yt10_7 rfl rfl) yt10_8 rfl rfl) yt10_9 rfl rfl) yt10_10 rfl rfl) yt10_11 rfl rfl) yt10_12 rfl rfl) yt10_13 rfl rfl) yt10_14 rfl rfl) yt10_15 rfl rfl)
theorem yc10_0 : block (columnOK true (flip 10) yv10 ws angular10) 0 1 = true := by decide +kernel
theorem yc10_1 : block (columnOK true (flip 10) yv10 ws angular10) 1 1 = true := by decide +kernel
theorem yc10_2 : block (columnOK true (flip 10) yv10 ws angular10) 2 1 = true := by decide +kernel
theorem yc10_3 : block (columnOK true (flip 10) yv10 ws angular10) 3 1 = true := by decide +kernel
theorem yc10_4 : block (columnOK true (flip 10) yv10 ws angular10) 4 1 = true := by decide +kernel
theorem yc10_5 : block (columnOK true (flip 10) yv10 ws angular10) 5 1 = true := by decide +kernel
theorem yc10_6 : block (columnOK true (flip 10) yv10 ws angular10) 6 1 = true := by decide +kernel
theorem yc10_7 : block (columnOK true (flip 10) yv10 ws angular10) 7 1 = true := by decide +kernel
theorem yc10_8 : block (columnOK true (flip 10) yv10 ws angular10) 8 1 = true := by decide +kernel
theorem yc10_9 : block (columnOK true (flip 10) yv10 ws angular10) 9 1 = true := by decide +kernel
theorem yc10_10 : block (columnOK true (flip 10) yv10 ws angular10) 10 1 = true := by decide +kernel
theorem yc10_11 : block (columnOK true (flip 10) yv10 ws angular10) 11 1 = true := by decide +kernel
theorem yc10_12 : block (columnOK true (flip 10) yv10 ws angular10) 12 1 = true := by decide +kernel
theorem yc10_13 : block (columnOK true (flip 10) yv10 ws angular10) 13 1 = true := by decide +kernel
theorem yc10_14 : block (columnOK true (flip 10) yv10 ws angular10) 14 1 = true := by decide +kernel
theorem yc10_15 : block (columnOK true (flip 10) yv10 ws angular10) 15 1 = true := by decide +kernel
theorem yc10_16 : block (columnOK true (flip 10) yv10 ws angular10) 16 1 = true := by decide +kernel
theorem yc10_17 : block (columnOK true (flip 10) yv10 ws angular10) 17 1 = true := by decide +kernel
theorem yc10_18 : block (columnOK true (flip 10) yv10 ws angular10) 18 1 = true := by decide +kernel
theorem yc10_19 : block (columnOK true (flip 10) yv10 ws angular10) 19 1 = true := by decide +kernel
theorem yc10_20 : block (columnOK true (flip 10) yv10 ws angular10) 20 1 = true := by decide +kernel
theorem yc10_21 : block (columnOK true (flip 10) yv10 ws angular10) 21 1 = true := by decide +kernel
theorem yc10_22 : block (columnOK true (flip 10) yv10 ws angular10) 22 1 = true := by decide +kernel
theorem yc10_23 : block (columnOK true (flip 10) yv10 ws angular10) 23 1 = true := by decide +kernel
theorem yc10_24 : block (columnOK true (flip 10) yv10 ws angular10) 24 1 = true := by decide +kernel
theorem yc10_25 : block (columnOK true (flip 10) yv10 ws angular10) 25 1 = true := by decide +kernel
theorem yc10_26 : block (columnOK true (flip 10) yv10 ws angular10) 26 1 = true := by decide +kernel
theorem yc10_27 : block (columnOK true (flip 10) yv10 ws angular10) 27 1 = true := by decide +kernel
theorem yc10_28 : block (columnOK true (flip 10) yv10 ws angular10) 28 1 = true := by decide +kernel
theorem yc10_29 : block (columnOK true (flip 10) yv10 ws angular10) 29 1 = true := by decide +kernel
theorem yc10_30 : block (columnOK true (flip 10) yv10 ws angular10) 30 1 = true := by decide +kernel
theorem yc10_31 : block (columnOK true (flip 10) yv10 ws angular10) 31 1 = true := by decide +kernel
theorem yc10_32 : block (columnOK true (flip 10) yv10 ws angular10) 32 1 = true := by decide +kernel
theorem yc10_33 : block (columnOK true (flip 10) yv10 ws angular10) 33 1 = true := by decide +kernel
theorem yc10_34 : block (columnOK true (flip 10) yv10 ws angular10) 34 1 = true := by decide +kernel
theorem yc10_35 : block (columnOK true (flip 10) yv10 ws angular10) 35 1 = true := by decide +kernel
theorem yc10_36 : block (columnOK true (flip 10) yv10 ws angular10) 36 1 = true := by decide +kernel
theorem yc10_37 : block (columnOK true (flip 10) yv10 ws angular10) 37 1 = true := by decide +kernel
theorem yc10_38 : block (columnOK true (flip 10) yv10 ws angular10) 38 1 = true := by decide +kernel
theorem yc10_39 : block (columnOK true (flip 10) yv10 ws angular10) 39 1 = true := by decide +kernel
theorem yc10_40 : block (columnOK true (flip 10) yv10 ws angular10) 40 1 = true := by decide +kernel
theorem yc10_41 : block (columnOK true (flip 10) yv10 ws angular10) 41 1 = true := by decide +kernel
theorem yc10_42 : block (columnOK true (flip 10) yv10 ws angular10) 42 1 = true := by decide +kernel
theorem yc10_43 : block (columnOK true (flip 10) yv10 ws angular10) 43 1 = true := by decide +kernel
theorem yc10_44 : block (columnOK true (flip 10) yv10 ws angular10) 44 1 = true := by decide +kernel
theorem yc10_45 : block (columnOK true (flip 10) yv10 ws angular10) 45 1 = true := by decide +kernel
theorem yc10_46 : block (columnOK true (flip 10) yv10 ws angular10) 46 1 = true := by decide +kernel
theorem yc10_47 : block (columnOK true (flip 10) yv10 ws angular10) 47 1 = true := by decide +kernel
theorem yc10_48 : block (columnOK true (flip 10) yv10 ws angular10) 48 1 = true := by decide +kernel
theorem yc10_49 : block (columnOK true (flip 10) yv10 ws angular10) 49 1 = true := by decide +kernel
theorem yc10_50 : block (columnOK true (flip 10) yv10 ws angular10) 50 1 = true := by decide +kernel
theorem yc10_51 : block (columnOK true (flip 10) yv10 ws angular10) 51 1 = true := by decide +kernel
theorem yc10_52 : block (columnOK true (flip 10) yv10 ws angular10) 52 1 = true := by decide +kernel
theorem yc10_53 : block (columnOK true (flip 10) yv10 ws angular10) 53 1 = true := by decide +kernel
theorem yc10_54 : block (columnOK true (flip 10) yv10 ws angular10) 54 1 = true := by decide +kernel
theorem yc10_55 : block (columnOK true (flip 10) yv10 ws angular10) 55 1 = true := by decide +kernel
theorem yc10_56 : block (columnOK true (flip 10) yv10 ws angular10) 56 1 = true := by decide +kernel
theorem yc10_57 : block (columnOK true (flip 10) yv10 ws angular10) 57 1 = true := by decide +kernel
theorem yc10_58 : block (columnOK true (flip 10) yv10 ws angular10) 58 1 = true := by decide +kernel
theorem yc10_59 : block (columnOK true (flip 10) yv10 ws angular10) 59 1 = true := by decide +kernel
theorem yc10_60 : block (columnOK true (flip 10) yv10 ws angular10) 60 1 = true := by decide +kernel
theorem yc10 : every (columnOK true (flip 10) yv10 ws angular10) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc10_0 yc10_1 rfl rfl) yc10_2 rfl rfl) yc10_3 rfl rfl) yc10_4 rfl rfl) yc10_5 rfl rfl) yc10_6 rfl rfl) yc10_7 rfl rfl) yc10_8 rfl rfl) yc10_9 rfl rfl) yc10_10 rfl rfl) yc10_11 rfl rfl) yc10_12 rfl rfl) yc10_13 rfl rfl) yc10_14 rfl rfl) yc10_15 rfl rfl) yc10_16 rfl rfl) yc10_17 rfl rfl) yc10_18 rfl rfl) yc10_19 rfl rfl) yc10_20 rfl rfl) yc10_21 rfl rfl) yc10_22 rfl rfl) yc10_23 rfl rfl) yc10_24 rfl rfl) yc10_25 rfl rfl) yc10_26 rfl rfl) yc10_27 rfl rfl) yc10_28 rfl rfl) yc10_29 rfl rfl) yc10_30 rfl rfl) yc10_31 rfl rfl) yc10_32 rfl rfl) yc10_33 rfl rfl) yc10_34 rfl rfl) yc10_35 rfl rfl) yc10_36 rfl rfl) yc10_37 rfl rfl) yc10_38 rfl rfl) yc10_39 rfl rfl) yc10_40 rfl rfl) yc10_41 rfl rfl) yc10_42 rfl rfl) yc10_43 rfl rfl) yc10_44 rfl rfl) yc10_45 rfl rfl) yc10_46 rfl rfl) yc10_47 rfl rfl) yc10_48 rfl rfl) yc10_49 rfl rfl) yc10_50 rfl rfl) yc10_51 rfl rfl) yc10_52 rfl rfl) yc10_53 rfl rfl) yc10_54 rfl rfl) yc10_55 rfl rfl) yc10_56 rfl rfl) yc10_57 rfl rfl) yc10_58 rfl rfl) yc10_59 rfl rfl) yc10_60 rfl rfl)
theorem yl10 : link 1026 true (flip 10) (read b10) yv10 ws angular10 = true :=
  linkFull yt10 yc10 (by decide +kernel)
theorem mid10 : intermediateOK angular10 = true := by decide +kernel
theorem yc107_0 : block (columnOK true (flip 107) yv10 ws angular107) 0 1 = true := by decide +kernel
theorem yc107_1 : block (columnOK true (flip 107) yv10 ws angular107) 1 1 = true := by decide +kernel
theorem yc107_2 : block (columnOK true (flip 107) yv10 ws angular107) 2 1 = true := by decide +kernel
theorem yc107_3 : block (columnOK true (flip 107) yv10 ws angular107) 3 1 = true := by decide +kernel
theorem yc107_4 : block (columnOK true (flip 107) yv10 ws angular107) 4 1 = true := by decide +kernel
theorem yc107_5 : block (columnOK true (flip 107) yv10 ws angular107) 5 1 = true := by decide +kernel
theorem yc107_6 : block (columnOK true (flip 107) yv10 ws angular107) 6 1 = true := by decide +kernel
theorem yc107_7 : block (columnOK true (flip 107) yv10 ws angular107) 7 1 = true := by decide +kernel
theorem yc107_8 : block (columnOK true (flip 107) yv10 ws angular107) 8 1 = true := by decide +kernel
theorem yc107_9 : block (columnOK true (flip 107) yv10 ws angular107) 9 1 = true := by decide +kernel
theorem yc107_10 : block (columnOK true (flip 107) yv10 ws angular107) 10 1 = true := by decide +kernel
theorem yc107_11 : block (columnOK true (flip 107) yv10 ws angular107) 11 1 = true := by decide +kernel
theorem yc107_12 : block (columnOK true (flip 107) yv10 ws angular107) 12 1 = true := by decide +kernel
theorem yc107_13 : block (columnOK true (flip 107) yv10 ws angular107) 13 1 = true := by decide +kernel
theorem yc107_14 : block (columnOK true (flip 107) yv10 ws angular107) 14 1 = true := by decide +kernel
theorem yc107_15 : block (columnOK true (flip 107) yv10 ws angular107) 15 1 = true := by decide +kernel
theorem yc107_16 : block (columnOK true (flip 107) yv10 ws angular107) 16 1 = true := by decide +kernel
theorem yc107_17 : block (columnOK true (flip 107) yv10 ws angular107) 17 1 = true := by decide +kernel
theorem yc107_18 : block (columnOK true (flip 107) yv10 ws angular107) 18 1 = true := by decide +kernel
theorem yc107_19 : block (columnOK true (flip 107) yv10 ws angular107) 19 1 = true := by decide +kernel
theorem yc107_20 : block (columnOK true (flip 107) yv10 ws angular107) 20 1 = true := by decide +kernel
theorem yc107_21 : block (columnOK true (flip 107) yv10 ws angular107) 21 1 = true := by decide +kernel
theorem yc107_22 : block (columnOK true (flip 107) yv10 ws angular107) 22 1 = true := by decide +kernel
theorem yc107_23 : block (columnOK true (flip 107) yv10 ws angular107) 23 1 = true := by decide +kernel
theorem yc107_24 : block (columnOK true (flip 107) yv10 ws angular107) 24 1 = true := by decide +kernel
theorem yc107_25 : block (columnOK true (flip 107) yv10 ws angular107) 25 1 = true := by decide +kernel
theorem yc107_26 : block (columnOK true (flip 107) yv10 ws angular107) 26 1 = true := by decide +kernel
theorem yc107_27 : block (columnOK true (flip 107) yv10 ws angular107) 27 1 = true := by decide +kernel
theorem yc107_28 : block (columnOK true (flip 107) yv10 ws angular107) 28 1 = true := by decide +kernel
theorem yc107_29 : block (columnOK true (flip 107) yv10 ws angular107) 29 1 = true := by decide +kernel
theorem yc107_30 : block (columnOK true (flip 107) yv10 ws angular107) 30 1 = true := by decide +kernel
theorem yc107_31 : block (columnOK true (flip 107) yv10 ws angular107) 31 1 = true := by decide +kernel
theorem yc107_32 : block (columnOK true (flip 107) yv10 ws angular107) 32 1 = true := by decide +kernel
theorem yc107_33 : block (columnOK true (flip 107) yv10 ws angular107) 33 1 = true := by decide +kernel
theorem yc107_34 : block (columnOK true (flip 107) yv10 ws angular107) 34 1 = true := by decide +kernel
theorem yc107_35 : block (columnOK true (flip 107) yv10 ws angular107) 35 1 = true := by decide +kernel
theorem yc107_36 : block (columnOK true (flip 107) yv10 ws angular107) 36 1 = true := by decide +kernel
theorem yc107_37 : block (columnOK true (flip 107) yv10 ws angular107) 37 1 = true := by decide +kernel
theorem yc107_38 : block (columnOK true (flip 107) yv10 ws angular107) 38 1 = true := by decide +kernel
theorem yc107_39 : block (columnOK true (flip 107) yv10 ws angular107) 39 1 = true := by decide +kernel
theorem yc107_40 : block (columnOK true (flip 107) yv10 ws angular107) 40 1 = true := by decide +kernel
theorem yc107_41 : block (columnOK true (flip 107) yv10 ws angular107) 41 1 = true := by decide +kernel
theorem yc107_42 : block (columnOK true (flip 107) yv10 ws angular107) 42 1 = true := by decide +kernel
theorem yc107_43 : block (columnOK true (flip 107) yv10 ws angular107) 43 1 = true := by decide +kernel
theorem yc107_44 : block (columnOK true (flip 107) yv10 ws angular107) 44 1 = true := by decide +kernel
theorem yc107_45 : block (columnOK true (flip 107) yv10 ws angular107) 45 1 = true := by decide +kernel
theorem yc107_46 : block (columnOK true (flip 107) yv10 ws angular107) 46 1 = true := by decide +kernel
theorem yc107_47 : block (columnOK true (flip 107) yv10 ws angular107) 47 1 = true := by decide +kernel
theorem yc107_48 : block (columnOK true (flip 107) yv10 ws angular107) 48 1 = true := by decide +kernel
theorem yc107_49 : block (columnOK true (flip 107) yv10 ws angular107) 49 1 = true := by decide +kernel
theorem yc107_50 : block (columnOK true (flip 107) yv10 ws angular107) 50 1 = true := by decide +kernel
theorem yc107_51 : block (columnOK true (flip 107) yv10 ws angular107) 51 1 = true := by decide +kernel
theorem yc107_52 : block (columnOK true (flip 107) yv10 ws angular107) 52 1 = true := by decide +kernel
theorem yc107_53 : block (columnOK true (flip 107) yv10 ws angular107) 53 1 = true := by decide +kernel
theorem yc107_54 : block (columnOK true (flip 107) yv10 ws angular107) 54 1 = true := by decide +kernel
theorem yc107_55 : block (columnOK true (flip 107) yv10 ws angular107) 55 1 = true := by decide +kernel
theorem yc107_56 : block (columnOK true (flip 107) yv10 ws angular107) 56 1 = true := by decide +kernel
theorem yc107_57 : block (columnOK true (flip 107) yv10 ws angular107) 57 1 = true := by decide +kernel
theorem yc107_58 : block (columnOK true (flip 107) yv10 ws angular107) 58 1 = true := by decide +kernel
theorem yc107_59 : block (columnOK true (flip 107) yv10 ws angular107) 59 1 = true := by decide +kernel
theorem yc107_60 : block (columnOK true (flip 107) yv10 ws angular107) 60 1 = true := by decide +kernel
theorem yc107 : every (columnOK true (flip 107) yv10 ws angular107) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc107_0 yc107_1 rfl rfl) yc107_2 rfl rfl) yc107_3 rfl rfl) yc107_4 rfl rfl) yc107_5 rfl rfl) yc107_6 rfl rfl) yc107_7 rfl rfl) yc107_8 rfl rfl) yc107_9 rfl rfl) yc107_10 rfl rfl) yc107_11 rfl rfl) yc107_12 rfl rfl) yc107_13 rfl rfl) yc107_14 rfl rfl) yc107_15 rfl rfl) yc107_16 rfl rfl) yc107_17 rfl rfl) yc107_18 rfl rfl) yc107_19 rfl rfl) yc107_20 rfl rfl) yc107_21 rfl rfl) yc107_22 rfl rfl) yc107_23 rfl rfl) yc107_24 rfl rfl) yc107_25 rfl rfl) yc107_26 rfl rfl) yc107_27 rfl rfl) yc107_28 rfl rfl) yc107_29 rfl rfl) yc107_30 rfl rfl) yc107_31 rfl rfl) yc107_32 rfl rfl) yc107_33 rfl rfl) yc107_34 rfl rfl) yc107_35 rfl rfl) yc107_36 rfl rfl) yc107_37 rfl rfl) yc107_38 rfl rfl) yc107_39 rfl rfl) yc107_40 rfl rfl) yc107_41 rfl rfl) yc107_42 rfl rfl) yc107_43 rfl rfl) yc107_44 rfl rfl) yc107_45 rfl rfl) yc107_46 rfl rfl) yc107_47 rfl rfl) yc107_48 rfl rfl) yc107_49 rfl rfl) yc107_50 rfl rfl) yc107_51 rfl rfl) yc107_52 rfl rfl) yc107_53 rfl rfl) yc107_54 rfl rfl) yc107_55 rfl rfl) yc107_56 rfl rfl) yc107_57 rfl rfl) yc107_58 rfl rfl) yc107_59 rfl rfl) yc107_60 rfl rfl)
theorem yl107 : link 1026 true (flip 107) (read b10) yv10 ws angular107 = true :=
  linkFull yt10 yc107 (by decide +kernel)
theorem mid107 : intermediateOK angular107 = true := by decide +kernel
