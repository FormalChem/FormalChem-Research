import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a39 : Data := yReal 39
def b39 : Data := yImag 39
theorem yr39_0 : block (angChecks 39 a39 b39) 0 34 = true := angBlock_to_block 39 a39 b39 0 34 (by decide +kernel)
theorem yr39_1 : block (angChecks 39 a39 b39) 34 34 = true := angBlock_to_block 39 a39 b39 34 34 (by decide +kernel)
theorem yr39_2 : block (angChecks 39 a39 b39) 68 34 = true := angBlock_to_block 39 a39 b39 68 34 (by decide +kernel)
theorem yr39_3 : block (angChecks 39 a39 b39) 102 34 = true := angBlock_to_block 39 a39 b39 102 34 (by decide +kernel)
theorem yr39_4 : block (angChecks 39 a39 b39) 136 34 = true := angBlock_to_block 39 a39 b39 136 34 (by decide +kernel)
theorem yr39_5 : block (angChecks 39 a39 b39) 170 34 = true := angBlock_to_block 39 a39 b39 170 34 (by decide +kernel)
theorem yr39_6 : block (angChecks 39 a39 b39) 204 34 = true := angBlock_to_block 39 a39 b39 204 34 (by decide +kernel)
theorem yr39_7 : block (angChecks 39 a39 b39) 238 34 = true := angBlock_to_block 39 a39 b39 238 34 (by decide +kernel)
theorem yr39_8 : block (angChecks 39 a39 b39) 272 34 = true := angBlock_to_block 39 a39 b39 272 34 (by decide +kernel)
theorem yr39_9 : block (angChecks 39 a39 b39) 306 34 = true := angBlock_to_block 39 a39 b39 306 34 (by decide +kernel)
theorem yr39_10 : block (angChecks 39 a39 b39) 340 34 = true := angBlock_to_block 39 a39 b39 340 34 (by decide +kernel)
theorem yr39_11 : block (angChecks 39 a39 b39) 374 34 = true := angBlock_to_block 39 a39 b39 374 34 (by decide +kernel)
theorem yr39_12 : block (angChecks 39 a39 b39) 408 34 = true := angBlock_to_block 39 a39 b39 408 34 (by decide +kernel)
theorem yr39_13 : block (angChecks 39 a39 b39) 442 34 = true := angBlock_to_block 39 a39 b39 442 34 (by decide +kernel)
theorem yr39_14 : block (angChecks 39 a39 b39) 476 34 = true := angBlock_to_block 39 a39 b39 476 34 (by decide +kernel)
theorem yr39_15 : block (angChecks 39 a39 b39) 510 34 = true := angBlock_to_block 39 a39 b39 510 34 (by decide +kernel)
theorem yr39_16 : block (angChecks 39 a39 b39) 544 34 = true := angBlock_to_block 39 a39 b39 544 34 (by decide +kernel)
theorem yr39_17 : block (angChecks 39 a39 b39) 578 34 = true := angBlock_to_block 39 a39 b39 578 34 (by decide +kernel)
theorem yr39_18 : block (angChecks 39 a39 b39) 612 34 = true := angBlock_to_block 39 a39 b39 612 34 (by decide +kernel)
theorem yr39_19 : block (angChecks 39 a39 b39) 646 34 = true := angBlock_to_block 39 a39 b39 646 34 (by decide +kernel)
theorem yr39_20 : block (angChecks 39 a39 b39) 680 34 = true := angBlock_to_block 39 a39 b39 680 34 (by decide +kernel)
theorem yr39_21 : block (angChecks 39 a39 b39) 714 34 = true := angBlock_to_block 39 a39 b39 714 34 (by decide +kernel)
theorem yr39_22 : block (angChecks 39 a39 b39) 748 34 = true := angBlock_to_block 39 a39 b39 748 34 (by decide +kernel)
theorem yr39_23 : block (angChecks 39 a39 b39) 782 34 = true := angBlock_to_block 39 a39 b39 782 34 (by decide +kernel)
theorem yr39_24 : block (angChecks 39 a39 b39) 816 34 = true := angBlock_to_block 39 a39 b39 816 34 (by decide +kernel)
theorem yr39_25 : block (angChecks 39 a39 b39) 850 34 = true := angBlock_to_block 39 a39 b39 850 34 (by decide +kernel)
theorem yr39_26 : block (angChecks 39 a39 b39) 884 34 = true := angBlock_to_block 39 a39 b39 884 34 (by decide +kernel)
theorem yr39_27 : block (angChecks 39 a39 b39) 918 34 = true := angBlock_to_block 39 a39 b39 918 34 (by decide +kernel)
theorem yr39_28 : block (angChecks 39 a39 b39) 952 34 = true := angBlock_to_block 39 a39 b39 952 34 (by decide +kernel)
theorem yr39_29 : block (angChecks 39 a39 b39) 986 34 = true := angBlock_to_block 39 a39 b39 986 34 (by decide +kernel)
theorem yr39_30 : block (angChecks 39 a39 b39) 1020 6 = true := angBlock_to_block 39 a39 b39 1020 6 (by decide +kernel)
theorem yr39 : angularOK (ycell 39) (read a39) (read b39) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr39_0 yr39_1 rfl rfl) yr39_2 rfl rfl) yr39_3 rfl rfl) yr39_4 rfl rfl) yr39_5 rfl rfl) yr39_6 rfl rfl) yr39_7 rfl rfl) yr39_8 rfl rfl) yr39_9 rfl rfl) yr39_10 rfl rfl) yr39_11 rfl rfl) yr39_12 rfl rfl) yr39_13 rfl rfl) yr39_14 rfl rfl) yr39_15 rfl rfl) yr39_16 rfl rfl) yr39_17 rfl rfl) yr39_18 rfl rfl) yr39_19 rfl rfl) yr39_20 rfl rfl) yr39_21 rfl rfl) yr39_22 rfl rfl) yr39_23 rfl rfl) yr39_24 rfl rfl) yr39_25 rfl rfl) yr39_26 rfl rfl) yr39_27 rfl rfl) yr39_28 rfl rfl) yr39_29 rfl rfl) yr39_30 rfl rfl) (by decide +kernel)

def yv39 : PackedRows := yPacked 39
theorem yt39_0 : block (taylorOK (read b39) yv39) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 0 65 (by decide +kernel)
theorem yt39_1 : block (taylorOK (read b39) yv39) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 65 65 (by decide +kernel)
theorem yt39_2 : block (taylorOK (read b39) yv39) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 130 65 (by decide +kernel)
theorem yt39_3 : block (taylorOK (read b39) yv39) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 195 65 (by decide +kernel)
theorem yt39_4 : block (taylorOK (read b39) yv39) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 260 65 (by decide +kernel)
theorem yt39_5 : block (taylorOK (read b39) yv39) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 325 65 (by decide +kernel)
theorem yt39_6 : block (taylorOK (read b39) yv39) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 390 65 (by decide +kernel)
theorem yt39_7 : block (taylorOK (read b39) yv39) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 455 65 (by decide +kernel)
theorem yt39_8 : block (taylorOK (read b39) yv39) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 520 65 (by decide +kernel)
theorem yt39_9 : block (taylorOK (read b39) yv39) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 585 65 (by decide +kernel)
theorem yt39_10 : block (taylorOK (read b39) yv39) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 650 65 (by decide +kernel)
theorem yt39_11 : block (taylorOK (read b39) yv39) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 715 65 (by decide +kernel)
theorem yt39_12 : block (taylorOK (read b39) yv39) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 780 65 (by decide +kernel)
theorem yt39_13 : block (taylorOK (read b39) yv39) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 845 65 (by decide +kernel)
theorem yt39_14 : block (taylorOK (read b39) yv39) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 910 65 (by decide +kernel)
theorem yt39_15 : block (taylorOK (read b39) yv39) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b39 yv39 975 51 (by decide +kernel)
theorem yt39 : every (taylorOK (read b39) yv39) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt39_0 yt39_1 rfl rfl) yt39_2 rfl rfl) yt39_3 rfl rfl) yt39_4 rfl rfl) yt39_5 rfl rfl) yt39_6 rfl rfl) yt39_7 rfl rfl) yt39_8 rfl rfl) yt39_9 rfl rfl) yt39_10 rfl rfl) yt39_11 rfl rfl) yt39_12 rfl rfl) yt39_13 rfl rfl) yt39_14 rfl rfl) yt39_15 rfl rfl)
theorem yc39_0 : block (columnOK true (flip 39) yv39 ws angular39) 0 1 = true := by decide +kernel
theorem yc39_1 : block (columnOK true (flip 39) yv39 ws angular39) 1 1 = true := by decide +kernel
theorem yc39_2 : block (columnOK true (flip 39) yv39 ws angular39) 2 1 = true := by decide +kernel
theorem yc39_3 : block (columnOK true (flip 39) yv39 ws angular39) 3 1 = true := by decide +kernel
theorem yc39_4 : block (columnOK true (flip 39) yv39 ws angular39) 4 1 = true := by decide +kernel
theorem yc39_5 : block (columnOK true (flip 39) yv39 ws angular39) 5 1 = true := by decide +kernel
theorem yc39_6 : block (columnOK true (flip 39) yv39 ws angular39) 6 1 = true := by decide +kernel
theorem yc39_7 : block (columnOK true (flip 39) yv39 ws angular39) 7 1 = true := by decide +kernel
theorem yc39_8 : block (columnOK true (flip 39) yv39 ws angular39) 8 1 = true := by decide +kernel
theorem yc39_9 : block (columnOK true (flip 39) yv39 ws angular39) 9 1 = true := by decide +kernel
theorem yc39_10 : block (columnOK true (flip 39) yv39 ws angular39) 10 1 = true := by decide +kernel
theorem yc39_11 : block (columnOK true (flip 39) yv39 ws angular39) 11 1 = true := by decide +kernel
theorem yc39_12 : block (columnOK true (flip 39) yv39 ws angular39) 12 1 = true := by decide +kernel
theorem yc39_13 : block (columnOK true (flip 39) yv39 ws angular39) 13 1 = true := by decide +kernel
theorem yc39_14 : block (columnOK true (flip 39) yv39 ws angular39) 14 1 = true := by decide +kernel
theorem yc39_15 : block (columnOK true (flip 39) yv39 ws angular39) 15 1 = true := by decide +kernel
theorem yc39_16 : block (columnOK true (flip 39) yv39 ws angular39) 16 1 = true := by decide +kernel
theorem yc39_17 : block (columnOK true (flip 39) yv39 ws angular39) 17 1 = true := by decide +kernel
theorem yc39_18 : block (columnOK true (flip 39) yv39 ws angular39) 18 1 = true := by decide +kernel
theorem yc39_19 : block (columnOK true (flip 39) yv39 ws angular39) 19 1 = true := by decide +kernel
theorem yc39_20 : block (columnOK true (flip 39) yv39 ws angular39) 20 1 = true := by decide +kernel
theorem yc39_21 : block (columnOK true (flip 39) yv39 ws angular39) 21 1 = true := by decide +kernel
theorem yc39_22 : block (columnOK true (flip 39) yv39 ws angular39) 22 1 = true := by decide +kernel
theorem yc39_23 : block (columnOK true (flip 39) yv39 ws angular39) 23 1 = true := by decide +kernel
theorem yc39_24 : block (columnOK true (flip 39) yv39 ws angular39) 24 1 = true := by decide +kernel
theorem yc39_25 : block (columnOK true (flip 39) yv39 ws angular39) 25 1 = true := by decide +kernel
theorem yc39_26 : block (columnOK true (flip 39) yv39 ws angular39) 26 1 = true := by decide +kernel
theorem yc39_27 : block (columnOK true (flip 39) yv39 ws angular39) 27 1 = true := by decide +kernel
theorem yc39_28 : block (columnOK true (flip 39) yv39 ws angular39) 28 1 = true := by decide +kernel
theorem yc39_29 : block (columnOK true (flip 39) yv39 ws angular39) 29 1 = true := by decide +kernel
theorem yc39_30 : block (columnOK true (flip 39) yv39 ws angular39) 30 1 = true := by decide +kernel
theorem yc39_31 : block (columnOK true (flip 39) yv39 ws angular39) 31 1 = true := by decide +kernel
theorem yc39_32 : block (columnOK true (flip 39) yv39 ws angular39) 32 1 = true := by decide +kernel
theorem yc39_33 : block (columnOK true (flip 39) yv39 ws angular39) 33 1 = true := by decide +kernel
theorem yc39_34 : block (columnOK true (flip 39) yv39 ws angular39) 34 1 = true := by decide +kernel
theorem yc39_35 : block (columnOK true (flip 39) yv39 ws angular39) 35 1 = true := by decide +kernel
theorem yc39_36 : block (columnOK true (flip 39) yv39 ws angular39) 36 1 = true := by decide +kernel
theorem yc39_37 : block (columnOK true (flip 39) yv39 ws angular39) 37 1 = true := by decide +kernel
theorem yc39_38 : block (columnOK true (flip 39) yv39 ws angular39) 38 1 = true := by decide +kernel
theorem yc39_39 : block (columnOK true (flip 39) yv39 ws angular39) 39 1 = true := by decide +kernel
theorem yc39_40 : block (columnOK true (flip 39) yv39 ws angular39) 40 1 = true := by decide +kernel
theorem yc39_41 : block (columnOK true (flip 39) yv39 ws angular39) 41 1 = true := by decide +kernel
theorem yc39_42 : block (columnOK true (flip 39) yv39 ws angular39) 42 1 = true := by decide +kernel
theorem yc39_43 : block (columnOK true (flip 39) yv39 ws angular39) 43 1 = true := by decide +kernel
theorem yc39_44 : block (columnOK true (flip 39) yv39 ws angular39) 44 1 = true := by decide +kernel
theorem yc39_45 : block (columnOK true (flip 39) yv39 ws angular39) 45 1 = true := by decide +kernel
theorem yc39_46 : block (columnOK true (flip 39) yv39 ws angular39) 46 1 = true := by decide +kernel
theorem yc39_47 : block (columnOK true (flip 39) yv39 ws angular39) 47 1 = true := by decide +kernel
theorem yc39_48 : block (columnOK true (flip 39) yv39 ws angular39) 48 1 = true := by decide +kernel
theorem yc39_49 : block (columnOK true (flip 39) yv39 ws angular39) 49 1 = true := by decide +kernel
theorem yc39_50 : block (columnOK true (flip 39) yv39 ws angular39) 50 1 = true := by decide +kernel
theorem yc39_51 : block (columnOK true (flip 39) yv39 ws angular39) 51 1 = true := by decide +kernel
theorem yc39_52 : block (columnOK true (flip 39) yv39 ws angular39) 52 1 = true := by decide +kernel
theorem yc39_53 : block (columnOK true (flip 39) yv39 ws angular39) 53 1 = true := by decide +kernel
theorem yc39_54 : block (columnOK true (flip 39) yv39 ws angular39) 54 1 = true := by decide +kernel
theorem yc39_55 : block (columnOK true (flip 39) yv39 ws angular39) 55 1 = true := by decide +kernel
theorem yc39_56 : block (columnOK true (flip 39) yv39 ws angular39) 56 1 = true := by decide +kernel
theorem yc39_57 : block (columnOK true (flip 39) yv39 ws angular39) 57 1 = true := by decide +kernel
theorem yc39_58 : block (columnOK true (flip 39) yv39 ws angular39) 58 1 = true := by decide +kernel
theorem yc39_59 : block (columnOK true (flip 39) yv39 ws angular39) 59 1 = true := by decide +kernel
theorem yc39_60 : block (columnOK true (flip 39) yv39 ws angular39) 60 1 = true := by decide +kernel
theorem yc39 : every (columnOK true (flip 39) yv39 ws angular39) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc39_0 yc39_1 rfl rfl) yc39_2 rfl rfl) yc39_3 rfl rfl) yc39_4 rfl rfl) yc39_5 rfl rfl) yc39_6 rfl rfl) yc39_7 rfl rfl) yc39_8 rfl rfl) yc39_9 rfl rfl) yc39_10 rfl rfl) yc39_11 rfl rfl) yc39_12 rfl rfl) yc39_13 rfl rfl) yc39_14 rfl rfl) yc39_15 rfl rfl) yc39_16 rfl rfl) yc39_17 rfl rfl) yc39_18 rfl rfl) yc39_19 rfl rfl) yc39_20 rfl rfl) yc39_21 rfl rfl) yc39_22 rfl rfl) yc39_23 rfl rfl) yc39_24 rfl rfl) yc39_25 rfl rfl) yc39_26 rfl rfl) yc39_27 rfl rfl) yc39_28 rfl rfl) yc39_29 rfl rfl) yc39_30 rfl rfl) yc39_31 rfl rfl) yc39_32 rfl rfl) yc39_33 rfl rfl) yc39_34 rfl rfl) yc39_35 rfl rfl) yc39_36 rfl rfl) yc39_37 rfl rfl) yc39_38 rfl rfl) yc39_39 rfl rfl) yc39_40 rfl rfl) yc39_41 rfl rfl) yc39_42 rfl rfl) yc39_43 rfl rfl) yc39_44 rfl rfl) yc39_45 rfl rfl) yc39_46 rfl rfl) yc39_47 rfl rfl) yc39_48 rfl rfl) yc39_49 rfl rfl) yc39_50 rfl rfl) yc39_51 rfl rfl) yc39_52 rfl rfl) yc39_53 rfl rfl) yc39_54 rfl rfl) yc39_55 rfl rfl) yc39_56 rfl rfl) yc39_57 rfl rfl) yc39_58 rfl rfl) yc39_59 rfl rfl) yc39_60 rfl rfl)
theorem yl39 : link 1026 true (flip 39) (read b39) yv39 ws angular39 = true :=
  linkFull yt39 yc39 (by decide +kernel)
theorem mid39 : intermediateOK angular39 = true := by decide +kernel
theorem yc136_0 : block (columnOK true (flip 136) yv39 ws angular136) 0 1 = true := by decide +kernel
theorem yc136_1 : block (columnOK true (flip 136) yv39 ws angular136) 1 1 = true := by decide +kernel
theorem yc136_2 : block (columnOK true (flip 136) yv39 ws angular136) 2 1 = true := by decide +kernel
theorem yc136_3 : block (columnOK true (flip 136) yv39 ws angular136) 3 1 = true := by decide +kernel
theorem yc136_4 : block (columnOK true (flip 136) yv39 ws angular136) 4 1 = true := by decide +kernel
theorem yc136_5 : block (columnOK true (flip 136) yv39 ws angular136) 5 1 = true := by decide +kernel
theorem yc136_6 : block (columnOK true (flip 136) yv39 ws angular136) 6 1 = true := by decide +kernel
theorem yc136_7 : block (columnOK true (flip 136) yv39 ws angular136) 7 1 = true := by decide +kernel
theorem yc136_8 : block (columnOK true (flip 136) yv39 ws angular136) 8 1 = true := by decide +kernel
theorem yc136_9 : block (columnOK true (flip 136) yv39 ws angular136) 9 1 = true := by decide +kernel
theorem yc136_10 : block (columnOK true (flip 136) yv39 ws angular136) 10 1 = true := by decide +kernel
theorem yc136_11 : block (columnOK true (flip 136) yv39 ws angular136) 11 1 = true := by decide +kernel
theorem yc136_12 : block (columnOK true (flip 136) yv39 ws angular136) 12 1 = true := by decide +kernel
theorem yc136_13 : block (columnOK true (flip 136) yv39 ws angular136) 13 1 = true := by decide +kernel
theorem yc136_14 : block (columnOK true (flip 136) yv39 ws angular136) 14 1 = true := by decide +kernel
theorem yc136_15 : block (columnOK true (flip 136) yv39 ws angular136) 15 1 = true := by decide +kernel
theorem yc136_16 : block (columnOK true (flip 136) yv39 ws angular136) 16 1 = true := by decide +kernel
theorem yc136_17 : block (columnOK true (flip 136) yv39 ws angular136) 17 1 = true := by decide +kernel
theorem yc136_18 : block (columnOK true (flip 136) yv39 ws angular136) 18 1 = true := by decide +kernel
theorem yc136_19 : block (columnOK true (flip 136) yv39 ws angular136) 19 1 = true := by decide +kernel
theorem yc136_20 : block (columnOK true (flip 136) yv39 ws angular136) 20 1 = true := by decide +kernel
theorem yc136_21 : block (columnOK true (flip 136) yv39 ws angular136) 21 1 = true := by decide +kernel
theorem yc136_22 : block (columnOK true (flip 136) yv39 ws angular136) 22 1 = true := by decide +kernel
theorem yc136_23 : block (columnOK true (flip 136) yv39 ws angular136) 23 1 = true := by decide +kernel
theorem yc136_24 : block (columnOK true (flip 136) yv39 ws angular136) 24 1 = true := by decide +kernel
theorem yc136_25 : block (columnOK true (flip 136) yv39 ws angular136) 25 1 = true := by decide +kernel
theorem yc136_26 : block (columnOK true (flip 136) yv39 ws angular136) 26 1 = true := by decide +kernel
theorem yc136_27 : block (columnOK true (flip 136) yv39 ws angular136) 27 1 = true := by decide +kernel
theorem yc136_28 : block (columnOK true (flip 136) yv39 ws angular136) 28 1 = true := by decide +kernel
theorem yc136_29 : block (columnOK true (flip 136) yv39 ws angular136) 29 1 = true := by decide +kernel
theorem yc136_30 : block (columnOK true (flip 136) yv39 ws angular136) 30 1 = true := by decide +kernel
theorem yc136_31 : block (columnOK true (flip 136) yv39 ws angular136) 31 1 = true := by decide +kernel
theorem yc136_32 : block (columnOK true (flip 136) yv39 ws angular136) 32 1 = true := by decide +kernel
theorem yc136_33 : block (columnOK true (flip 136) yv39 ws angular136) 33 1 = true := by decide +kernel
theorem yc136_34 : block (columnOK true (flip 136) yv39 ws angular136) 34 1 = true := by decide +kernel
theorem yc136_35 : block (columnOK true (flip 136) yv39 ws angular136) 35 1 = true := by decide +kernel
theorem yc136_36 : block (columnOK true (flip 136) yv39 ws angular136) 36 1 = true := by decide +kernel
theorem yc136_37 : block (columnOK true (flip 136) yv39 ws angular136) 37 1 = true := by decide +kernel
theorem yc136_38 : block (columnOK true (flip 136) yv39 ws angular136) 38 1 = true := by decide +kernel
theorem yc136_39 : block (columnOK true (flip 136) yv39 ws angular136) 39 1 = true := by decide +kernel
theorem yc136_40 : block (columnOK true (flip 136) yv39 ws angular136) 40 1 = true := by decide +kernel
theorem yc136_41 : block (columnOK true (flip 136) yv39 ws angular136) 41 1 = true := by decide +kernel
theorem yc136_42 : block (columnOK true (flip 136) yv39 ws angular136) 42 1 = true := by decide +kernel
theorem yc136_43 : block (columnOK true (flip 136) yv39 ws angular136) 43 1 = true := by decide +kernel
theorem yc136_44 : block (columnOK true (flip 136) yv39 ws angular136) 44 1 = true := by decide +kernel
theorem yc136_45 : block (columnOK true (flip 136) yv39 ws angular136) 45 1 = true := by decide +kernel
theorem yc136_46 : block (columnOK true (flip 136) yv39 ws angular136) 46 1 = true := by decide +kernel
theorem yc136_47 : block (columnOK true (flip 136) yv39 ws angular136) 47 1 = true := by decide +kernel
theorem yc136_48 : block (columnOK true (flip 136) yv39 ws angular136) 48 1 = true := by decide +kernel
theorem yc136_49 : block (columnOK true (flip 136) yv39 ws angular136) 49 1 = true := by decide +kernel
theorem yc136_50 : block (columnOK true (flip 136) yv39 ws angular136) 50 1 = true := by decide +kernel
theorem yc136_51 : block (columnOK true (flip 136) yv39 ws angular136) 51 1 = true := by decide +kernel
theorem yc136_52 : block (columnOK true (flip 136) yv39 ws angular136) 52 1 = true := by decide +kernel
theorem yc136_53 : block (columnOK true (flip 136) yv39 ws angular136) 53 1 = true := by decide +kernel
theorem yc136_54 : block (columnOK true (flip 136) yv39 ws angular136) 54 1 = true := by decide +kernel
theorem yc136_55 : block (columnOK true (flip 136) yv39 ws angular136) 55 1 = true := by decide +kernel
theorem yc136_56 : block (columnOK true (flip 136) yv39 ws angular136) 56 1 = true := by decide +kernel
theorem yc136_57 : block (columnOK true (flip 136) yv39 ws angular136) 57 1 = true := by decide +kernel
theorem yc136_58 : block (columnOK true (flip 136) yv39 ws angular136) 58 1 = true := by decide +kernel
theorem yc136_59 : block (columnOK true (flip 136) yv39 ws angular136) 59 1 = true := by decide +kernel
theorem yc136_60 : block (columnOK true (flip 136) yv39 ws angular136) 60 1 = true := by decide +kernel
theorem yc136 : every (columnOK true (flip 136) yv39 ws angular136) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc136_0 yc136_1 rfl rfl) yc136_2 rfl rfl) yc136_3 rfl rfl) yc136_4 rfl rfl) yc136_5 rfl rfl) yc136_6 rfl rfl) yc136_7 rfl rfl) yc136_8 rfl rfl) yc136_9 rfl rfl) yc136_10 rfl rfl) yc136_11 rfl rfl) yc136_12 rfl rfl) yc136_13 rfl rfl) yc136_14 rfl rfl) yc136_15 rfl rfl) yc136_16 rfl rfl) yc136_17 rfl rfl) yc136_18 rfl rfl) yc136_19 rfl rfl) yc136_20 rfl rfl) yc136_21 rfl rfl) yc136_22 rfl rfl) yc136_23 rfl rfl) yc136_24 rfl rfl) yc136_25 rfl rfl) yc136_26 rfl rfl) yc136_27 rfl rfl) yc136_28 rfl rfl) yc136_29 rfl rfl) yc136_30 rfl rfl) yc136_31 rfl rfl) yc136_32 rfl rfl) yc136_33 rfl rfl) yc136_34 rfl rfl) yc136_35 rfl rfl) yc136_36 rfl rfl) yc136_37 rfl rfl) yc136_38 rfl rfl) yc136_39 rfl rfl) yc136_40 rfl rfl) yc136_41 rfl rfl) yc136_42 rfl rfl) yc136_43 rfl rfl) yc136_44 rfl rfl) yc136_45 rfl rfl) yc136_46 rfl rfl) yc136_47 rfl rfl) yc136_48 rfl rfl) yc136_49 rfl rfl) yc136_50 rfl rfl) yc136_51 rfl rfl) yc136_52 rfl rfl) yc136_53 rfl rfl) yc136_54 rfl rfl) yc136_55 rfl rfl) yc136_56 rfl rfl) yc136_57 rfl rfl) yc136_58 rfl rfl) yc136_59 rfl rfl) yc136_60 rfl rfl)
theorem yl136 : link 1026 true (flip 136) (read b39) yv39 ws angular136 = true :=
  linkFull yt39 yc136 (by decide +kernel)
theorem mid136 : intermediateOK angular136 = true := by decide +kernel
