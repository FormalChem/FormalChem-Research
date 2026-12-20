import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a43 : Data := yReal 43
def b43 : Data := yImag 43
theorem yr43_0 : block (angChecks 43 a43 b43) 0 34 = true := angBlock_to_block 43 a43 b43 0 34 (by decide +kernel)
theorem yr43_1 : block (angChecks 43 a43 b43) 34 34 = true := angBlock_to_block 43 a43 b43 34 34 (by decide +kernel)
theorem yr43_2 : block (angChecks 43 a43 b43) 68 34 = true := angBlock_to_block 43 a43 b43 68 34 (by decide +kernel)
theorem yr43_3 : block (angChecks 43 a43 b43) 102 34 = true := angBlock_to_block 43 a43 b43 102 34 (by decide +kernel)
theorem yr43_4 : block (angChecks 43 a43 b43) 136 34 = true := angBlock_to_block 43 a43 b43 136 34 (by decide +kernel)
theorem yr43_5 : block (angChecks 43 a43 b43) 170 34 = true := angBlock_to_block 43 a43 b43 170 34 (by decide +kernel)
theorem yr43_6 : block (angChecks 43 a43 b43) 204 34 = true := angBlock_to_block 43 a43 b43 204 34 (by decide +kernel)
theorem yr43_7 : block (angChecks 43 a43 b43) 238 34 = true := angBlock_to_block 43 a43 b43 238 34 (by decide +kernel)
theorem yr43_8 : block (angChecks 43 a43 b43) 272 34 = true := angBlock_to_block 43 a43 b43 272 34 (by decide +kernel)
theorem yr43_9 : block (angChecks 43 a43 b43) 306 34 = true := angBlock_to_block 43 a43 b43 306 34 (by decide +kernel)
theorem yr43_10 : block (angChecks 43 a43 b43) 340 34 = true := angBlock_to_block 43 a43 b43 340 34 (by decide +kernel)
theorem yr43_11 : block (angChecks 43 a43 b43) 374 34 = true := angBlock_to_block 43 a43 b43 374 34 (by decide +kernel)
theorem yr43_12 : block (angChecks 43 a43 b43) 408 34 = true := angBlock_to_block 43 a43 b43 408 34 (by decide +kernel)
theorem yr43_13 : block (angChecks 43 a43 b43) 442 34 = true := angBlock_to_block 43 a43 b43 442 34 (by decide +kernel)
theorem yr43_14 : block (angChecks 43 a43 b43) 476 34 = true := angBlock_to_block 43 a43 b43 476 34 (by decide +kernel)
theorem yr43_15 : block (angChecks 43 a43 b43) 510 34 = true := angBlock_to_block 43 a43 b43 510 34 (by decide +kernel)
theorem yr43_16 : block (angChecks 43 a43 b43) 544 34 = true := angBlock_to_block 43 a43 b43 544 34 (by decide +kernel)
theorem yr43_17 : block (angChecks 43 a43 b43) 578 34 = true := angBlock_to_block 43 a43 b43 578 34 (by decide +kernel)
theorem yr43_18 : block (angChecks 43 a43 b43) 612 34 = true := angBlock_to_block 43 a43 b43 612 34 (by decide +kernel)
theorem yr43_19 : block (angChecks 43 a43 b43) 646 34 = true := angBlock_to_block 43 a43 b43 646 34 (by decide +kernel)
theorem yr43_20 : block (angChecks 43 a43 b43) 680 34 = true := angBlock_to_block 43 a43 b43 680 34 (by decide +kernel)
theorem yr43_21 : block (angChecks 43 a43 b43) 714 34 = true := angBlock_to_block 43 a43 b43 714 34 (by decide +kernel)
theorem yr43_22 : block (angChecks 43 a43 b43) 748 34 = true := angBlock_to_block 43 a43 b43 748 34 (by decide +kernel)
theorem yr43_23 : block (angChecks 43 a43 b43) 782 34 = true := angBlock_to_block 43 a43 b43 782 34 (by decide +kernel)
theorem yr43_24 : block (angChecks 43 a43 b43) 816 34 = true := angBlock_to_block 43 a43 b43 816 34 (by decide +kernel)
theorem yr43_25 : block (angChecks 43 a43 b43) 850 34 = true := angBlock_to_block 43 a43 b43 850 34 (by decide +kernel)
theorem yr43_26 : block (angChecks 43 a43 b43) 884 34 = true := angBlock_to_block 43 a43 b43 884 34 (by decide +kernel)
theorem yr43_27 : block (angChecks 43 a43 b43) 918 34 = true := angBlock_to_block 43 a43 b43 918 34 (by decide +kernel)
theorem yr43_28 : block (angChecks 43 a43 b43) 952 34 = true := angBlock_to_block 43 a43 b43 952 34 (by decide +kernel)
theorem yr43_29 : block (angChecks 43 a43 b43) 986 34 = true := angBlock_to_block 43 a43 b43 986 34 (by decide +kernel)
theorem yr43_30 : block (angChecks 43 a43 b43) 1020 6 = true := angBlock_to_block 43 a43 b43 1020 6 (by decide +kernel)
theorem yr43 : angularOK (ycell 43) (read a43) (read b43) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr43_0 yr43_1 rfl rfl) yr43_2 rfl rfl) yr43_3 rfl rfl) yr43_4 rfl rfl) yr43_5 rfl rfl) yr43_6 rfl rfl) yr43_7 rfl rfl) yr43_8 rfl rfl) yr43_9 rfl rfl) yr43_10 rfl rfl) yr43_11 rfl rfl) yr43_12 rfl rfl) yr43_13 rfl rfl) yr43_14 rfl rfl) yr43_15 rfl rfl) yr43_16 rfl rfl) yr43_17 rfl rfl) yr43_18 rfl rfl) yr43_19 rfl rfl) yr43_20 rfl rfl) yr43_21 rfl rfl) yr43_22 rfl rfl) yr43_23 rfl rfl) yr43_24 rfl rfl) yr43_25 rfl rfl) yr43_26 rfl rfl) yr43_27 rfl rfl) yr43_28 rfl rfl) yr43_29 rfl rfl) yr43_30 rfl rfl) (by decide +kernel)

def yv43 : PackedRows := yPacked 43
theorem yt43_0 : block (taylorOK (read b43) yv43) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 0 65 (by decide +kernel)
theorem yt43_1 : block (taylorOK (read b43) yv43) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 65 65 (by decide +kernel)
theorem yt43_2 : block (taylorOK (read b43) yv43) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 130 65 (by decide +kernel)
theorem yt43_3 : block (taylorOK (read b43) yv43) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 195 65 (by decide +kernel)
theorem yt43_4 : block (taylorOK (read b43) yv43) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 260 65 (by decide +kernel)
theorem yt43_5 : block (taylorOK (read b43) yv43) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 325 65 (by decide +kernel)
theorem yt43_6 : block (taylorOK (read b43) yv43) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 390 65 (by decide +kernel)
theorem yt43_7 : block (taylorOK (read b43) yv43) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 455 65 (by decide +kernel)
theorem yt43_8 : block (taylorOK (read b43) yv43) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 520 65 (by decide +kernel)
theorem yt43_9 : block (taylorOK (read b43) yv43) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 585 65 (by decide +kernel)
theorem yt43_10 : block (taylorOK (read b43) yv43) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 650 65 (by decide +kernel)
theorem yt43_11 : block (taylorOK (read b43) yv43) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 715 65 (by decide +kernel)
theorem yt43_12 : block (taylorOK (read b43) yv43) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 780 65 (by decide +kernel)
theorem yt43_13 : block (taylorOK (read b43) yv43) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 845 65 (by decide +kernel)
theorem yt43_14 : block (taylorOK (read b43) yv43) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 910 65 (by decide +kernel)
theorem yt43_15 : block (taylorOK (read b43) yv43) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b43 yv43 975 51 (by decide +kernel)
theorem yt43 : every (taylorOK (read b43) yv43) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt43_0 yt43_1 rfl rfl) yt43_2 rfl rfl) yt43_3 rfl rfl) yt43_4 rfl rfl) yt43_5 rfl rfl) yt43_6 rfl rfl) yt43_7 rfl rfl) yt43_8 rfl rfl) yt43_9 rfl rfl) yt43_10 rfl rfl) yt43_11 rfl rfl) yt43_12 rfl rfl) yt43_13 rfl rfl) yt43_14 rfl rfl) yt43_15 rfl rfl)
theorem yc43_0 : block (columnOK true (flip 43) yv43 ws angular43) 0 1 = true := by decide +kernel
theorem yc43_1 : block (columnOK true (flip 43) yv43 ws angular43) 1 1 = true := by decide +kernel
theorem yc43_2 : block (columnOK true (flip 43) yv43 ws angular43) 2 1 = true := by decide +kernel
theorem yc43_3 : block (columnOK true (flip 43) yv43 ws angular43) 3 1 = true := by decide +kernel
theorem yc43_4 : block (columnOK true (flip 43) yv43 ws angular43) 4 1 = true := by decide +kernel
theorem yc43_5 : block (columnOK true (flip 43) yv43 ws angular43) 5 1 = true := by decide +kernel
theorem yc43_6 : block (columnOK true (flip 43) yv43 ws angular43) 6 1 = true := by decide +kernel
theorem yc43_7 : block (columnOK true (flip 43) yv43 ws angular43) 7 1 = true := by decide +kernel
theorem yc43_8 : block (columnOK true (flip 43) yv43 ws angular43) 8 1 = true := by decide +kernel
theorem yc43_9 : block (columnOK true (flip 43) yv43 ws angular43) 9 1 = true := by decide +kernel
theorem yc43_10 : block (columnOK true (flip 43) yv43 ws angular43) 10 1 = true := by decide +kernel
theorem yc43_11 : block (columnOK true (flip 43) yv43 ws angular43) 11 1 = true := by decide +kernel
theorem yc43_12 : block (columnOK true (flip 43) yv43 ws angular43) 12 1 = true := by decide +kernel
theorem yc43_13 : block (columnOK true (flip 43) yv43 ws angular43) 13 1 = true := by decide +kernel
theorem yc43_14 : block (columnOK true (flip 43) yv43 ws angular43) 14 1 = true := by decide +kernel
theorem yc43_15 : block (columnOK true (flip 43) yv43 ws angular43) 15 1 = true := by decide +kernel
theorem yc43_16 : block (columnOK true (flip 43) yv43 ws angular43) 16 1 = true := by decide +kernel
theorem yc43_17 : block (columnOK true (flip 43) yv43 ws angular43) 17 1 = true := by decide +kernel
theorem yc43_18 : block (columnOK true (flip 43) yv43 ws angular43) 18 1 = true := by decide +kernel
theorem yc43_19 : block (columnOK true (flip 43) yv43 ws angular43) 19 1 = true := by decide +kernel
theorem yc43_20 : block (columnOK true (flip 43) yv43 ws angular43) 20 1 = true := by decide +kernel
theorem yc43_21 : block (columnOK true (flip 43) yv43 ws angular43) 21 1 = true := by decide +kernel
theorem yc43_22 : block (columnOK true (flip 43) yv43 ws angular43) 22 1 = true := by decide +kernel
theorem yc43_23 : block (columnOK true (flip 43) yv43 ws angular43) 23 1 = true := by decide +kernel
theorem yc43_24 : block (columnOK true (flip 43) yv43 ws angular43) 24 1 = true := by decide +kernel
theorem yc43_25 : block (columnOK true (flip 43) yv43 ws angular43) 25 1 = true := by decide +kernel
theorem yc43_26 : block (columnOK true (flip 43) yv43 ws angular43) 26 1 = true := by decide +kernel
theorem yc43_27 : block (columnOK true (flip 43) yv43 ws angular43) 27 1 = true := by decide +kernel
theorem yc43_28 : block (columnOK true (flip 43) yv43 ws angular43) 28 1 = true := by decide +kernel
theorem yc43_29 : block (columnOK true (flip 43) yv43 ws angular43) 29 1 = true := by decide +kernel
theorem yc43_30 : block (columnOK true (flip 43) yv43 ws angular43) 30 1 = true := by decide +kernel
theorem yc43_31 : block (columnOK true (flip 43) yv43 ws angular43) 31 1 = true := by decide +kernel
theorem yc43_32 : block (columnOK true (flip 43) yv43 ws angular43) 32 1 = true := by decide +kernel
theorem yc43_33 : block (columnOK true (flip 43) yv43 ws angular43) 33 1 = true := by decide +kernel
theorem yc43_34 : block (columnOK true (flip 43) yv43 ws angular43) 34 1 = true := by decide +kernel
theorem yc43_35 : block (columnOK true (flip 43) yv43 ws angular43) 35 1 = true := by decide +kernel
theorem yc43_36 : block (columnOK true (flip 43) yv43 ws angular43) 36 1 = true := by decide +kernel
theorem yc43_37 : block (columnOK true (flip 43) yv43 ws angular43) 37 1 = true := by decide +kernel
theorem yc43_38 : block (columnOK true (flip 43) yv43 ws angular43) 38 1 = true := by decide +kernel
theorem yc43_39 : block (columnOK true (flip 43) yv43 ws angular43) 39 1 = true := by decide +kernel
theorem yc43_40 : block (columnOK true (flip 43) yv43 ws angular43) 40 1 = true := by decide +kernel
theorem yc43_41 : block (columnOK true (flip 43) yv43 ws angular43) 41 1 = true := by decide +kernel
theorem yc43_42 : block (columnOK true (flip 43) yv43 ws angular43) 42 1 = true := by decide +kernel
theorem yc43_43 : block (columnOK true (flip 43) yv43 ws angular43) 43 1 = true := by decide +kernel
theorem yc43_44 : block (columnOK true (flip 43) yv43 ws angular43) 44 1 = true := by decide +kernel
theorem yc43_45 : block (columnOK true (flip 43) yv43 ws angular43) 45 1 = true := by decide +kernel
theorem yc43_46 : block (columnOK true (flip 43) yv43 ws angular43) 46 1 = true := by decide +kernel
theorem yc43_47 : block (columnOK true (flip 43) yv43 ws angular43) 47 1 = true := by decide +kernel
theorem yc43_48 : block (columnOK true (flip 43) yv43 ws angular43) 48 1 = true := by decide +kernel
theorem yc43_49 : block (columnOK true (flip 43) yv43 ws angular43) 49 1 = true := by decide +kernel
theorem yc43_50 : block (columnOK true (flip 43) yv43 ws angular43) 50 1 = true := by decide +kernel
theorem yc43_51 : block (columnOK true (flip 43) yv43 ws angular43) 51 1 = true := by decide +kernel
theorem yc43_52 : block (columnOK true (flip 43) yv43 ws angular43) 52 1 = true := by decide +kernel
theorem yc43_53 : block (columnOK true (flip 43) yv43 ws angular43) 53 1 = true := by decide +kernel
theorem yc43_54 : block (columnOK true (flip 43) yv43 ws angular43) 54 1 = true := by decide +kernel
theorem yc43_55 : block (columnOK true (flip 43) yv43 ws angular43) 55 1 = true := by decide +kernel
theorem yc43_56 : block (columnOK true (flip 43) yv43 ws angular43) 56 1 = true := by decide +kernel
theorem yc43_57 : block (columnOK true (flip 43) yv43 ws angular43) 57 1 = true := by decide +kernel
theorem yc43_58 : block (columnOK true (flip 43) yv43 ws angular43) 58 1 = true := by decide +kernel
theorem yc43_59 : block (columnOK true (flip 43) yv43 ws angular43) 59 1 = true := by decide +kernel
theorem yc43_60 : block (columnOK true (flip 43) yv43 ws angular43) 60 1 = true := by decide +kernel
theorem yc43 : every (columnOK true (flip 43) yv43 ws angular43) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc43_0 yc43_1 rfl rfl) yc43_2 rfl rfl) yc43_3 rfl rfl) yc43_4 rfl rfl) yc43_5 rfl rfl) yc43_6 rfl rfl) yc43_7 rfl rfl) yc43_8 rfl rfl) yc43_9 rfl rfl) yc43_10 rfl rfl) yc43_11 rfl rfl) yc43_12 rfl rfl) yc43_13 rfl rfl) yc43_14 rfl rfl) yc43_15 rfl rfl) yc43_16 rfl rfl) yc43_17 rfl rfl) yc43_18 rfl rfl) yc43_19 rfl rfl) yc43_20 rfl rfl) yc43_21 rfl rfl) yc43_22 rfl rfl) yc43_23 rfl rfl) yc43_24 rfl rfl) yc43_25 rfl rfl) yc43_26 rfl rfl) yc43_27 rfl rfl) yc43_28 rfl rfl) yc43_29 rfl rfl) yc43_30 rfl rfl) yc43_31 rfl rfl) yc43_32 rfl rfl) yc43_33 rfl rfl) yc43_34 rfl rfl) yc43_35 rfl rfl) yc43_36 rfl rfl) yc43_37 rfl rfl) yc43_38 rfl rfl) yc43_39 rfl rfl) yc43_40 rfl rfl) yc43_41 rfl rfl) yc43_42 rfl rfl) yc43_43 rfl rfl) yc43_44 rfl rfl) yc43_45 rfl rfl) yc43_46 rfl rfl) yc43_47 rfl rfl) yc43_48 rfl rfl) yc43_49 rfl rfl) yc43_50 rfl rfl) yc43_51 rfl rfl) yc43_52 rfl rfl) yc43_53 rfl rfl) yc43_54 rfl rfl) yc43_55 rfl rfl) yc43_56 rfl rfl) yc43_57 rfl rfl) yc43_58 rfl rfl) yc43_59 rfl rfl) yc43_60 rfl rfl)
theorem yl43 : link 1026 true (flip 43) (read b43) yv43 ws angular43 = true :=
  linkFull yt43 yc43 (by decide +kernel)
theorem mid43 : intermediateOK angular43 = true := by decide +kernel
theorem yc140_0 : block (columnOK true (flip 140) yv43 ws angular140) 0 1 = true := by decide +kernel
theorem yc140_1 : block (columnOK true (flip 140) yv43 ws angular140) 1 1 = true := by decide +kernel
theorem yc140_2 : block (columnOK true (flip 140) yv43 ws angular140) 2 1 = true := by decide +kernel
theorem yc140_3 : block (columnOK true (flip 140) yv43 ws angular140) 3 1 = true := by decide +kernel
theorem yc140_4 : block (columnOK true (flip 140) yv43 ws angular140) 4 1 = true := by decide +kernel
theorem yc140_5 : block (columnOK true (flip 140) yv43 ws angular140) 5 1 = true := by decide +kernel
theorem yc140_6 : block (columnOK true (flip 140) yv43 ws angular140) 6 1 = true := by decide +kernel
theorem yc140_7 : block (columnOK true (flip 140) yv43 ws angular140) 7 1 = true := by decide +kernel
theorem yc140_8 : block (columnOK true (flip 140) yv43 ws angular140) 8 1 = true := by decide +kernel
theorem yc140_9 : block (columnOK true (flip 140) yv43 ws angular140) 9 1 = true := by decide +kernel
theorem yc140_10 : block (columnOK true (flip 140) yv43 ws angular140) 10 1 = true := by decide +kernel
theorem yc140_11 : block (columnOK true (flip 140) yv43 ws angular140) 11 1 = true := by decide +kernel
theorem yc140_12 : block (columnOK true (flip 140) yv43 ws angular140) 12 1 = true := by decide +kernel
theorem yc140_13 : block (columnOK true (flip 140) yv43 ws angular140) 13 1 = true := by decide +kernel
theorem yc140_14 : block (columnOK true (flip 140) yv43 ws angular140) 14 1 = true := by decide +kernel
theorem yc140_15 : block (columnOK true (flip 140) yv43 ws angular140) 15 1 = true := by decide +kernel
theorem yc140_16 : block (columnOK true (flip 140) yv43 ws angular140) 16 1 = true := by decide +kernel
theorem yc140_17 : block (columnOK true (flip 140) yv43 ws angular140) 17 1 = true := by decide +kernel
theorem yc140_18 : block (columnOK true (flip 140) yv43 ws angular140) 18 1 = true := by decide +kernel
theorem yc140_19 : block (columnOK true (flip 140) yv43 ws angular140) 19 1 = true := by decide +kernel
theorem yc140_20 : block (columnOK true (flip 140) yv43 ws angular140) 20 1 = true := by decide +kernel
theorem yc140_21 : block (columnOK true (flip 140) yv43 ws angular140) 21 1 = true := by decide +kernel
theorem yc140_22 : block (columnOK true (flip 140) yv43 ws angular140) 22 1 = true := by decide +kernel
theorem yc140_23 : block (columnOK true (flip 140) yv43 ws angular140) 23 1 = true := by decide +kernel
theorem yc140_24 : block (columnOK true (flip 140) yv43 ws angular140) 24 1 = true := by decide +kernel
theorem yc140_25 : block (columnOK true (flip 140) yv43 ws angular140) 25 1 = true := by decide +kernel
theorem yc140_26 : block (columnOK true (flip 140) yv43 ws angular140) 26 1 = true := by decide +kernel
theorem yc140_27 : block (columnOK true (flip 140) yv43 ws angular140) 27 1 = true := by decide +kernel
theorem yc140_28 : block (columnOK true (flip 140) yv43 ws angular140) 28 1 = true := by decide +kernel
theorem yc140_29 : block (columnOK true (flip 140) yv43 ws angular140) 29 1 = true := by decide +kernel
theorem yc140_30 : block (columnOK true (flip 140) yv43 ws angular140) 30 1 = true := by decide +kernel
theorem yc140_31 : block (columnOK true (flip 140) yv43 ws angular140) 31 1 = true := by decide +kernel
theorem yc140_32 : block (columnOK true (flip 140) yv43 ws angular140) 32 1 = true := by decide +kernel
theorem yc140_33 : block (columnOK true (flip 140) yv43 ws angular140) 33 1 = true := by decide +kernel
theorem yc140_34 : block (columnOK true (flip 140) yv43 ws angular140) 34 1 = true := by decide +kernel
theorem yc140_35 : block (columnOK true (flip 140) yv43 ws angular140) 35 1 = true := by decide +kernel
theorem yc140_36 : block (columnOK true (flip 140) yv43 ws angular140) 36 1 = true := by decide +kernel
theorem yc140_37 : block (columnOK true (flip 140) yv43 ws angular140) 37 1 = true := by decide +kernel
theorem yc140_38 : block (columnOK true (flip 140) yv43 ws angular140) 38 1 = true := by decide +kernel
theorem yc140_39 : block (columnOK true (flip 140) yv43 ws angular140) 39 1 = true := by decide +kernel
theorem yc140_40 : block (columnOK true (flip 140) yv43 ws angular140) 40 1 = true := by decide +kernel
theorem yc140_41 : block (columnOK true (flip 140) yv43 ws angular140) 41 1 = true := by decide +kernel
theorem yc140_42 : block (columnOK true (flip 140) yv43 ws angular140) 42 1 = true := by decide +kernel
theorem yc140_43 : block (columnOK true (flip 140) yv43 ws angular140) 43 1 = true := by decide +kernel
theorem yc140_44 : block (columnOK true (flip 140) yv43 ws angular140) 44 1 = true := by decide +kernel
theorem yc140_45 : block (columnOK true (flip 140) yv43 ws angular140) 45 1 = true := by decide +kernel
theorem yc140_46 : block (columnOK true (flip 140) yv43 ws angular140) 46 1 = true := by decide +kernel
theorem yc140_47 : block (columnOK true (flip 140) yv43 ws angular140) 47 1 = true := by decide +kernel
theorem yc140_48 : block (columnOK true (flip 140) yv43 ws angular140) 48 1 = true := by decide +kernel
theorem yc140_49 : block (columnOK true (flip 140) yv43 ws angular140) 49 1 = true := by decide +kernel
theorem yc140_50 : block (columnOK true (flip 140) yv43 ws angular140) 50 1 = true := by decide +kernel
theorem yc140_51 : block (columnOK true (flip 140) yv43 ws angular140) 51 1 = true := by decide +kernel
theorem yc140_52 : block (columnOK true (flip 140) yv43 ws angular140) 52 1 = true := by decide +kernel
theorem yc140_53 : block (columnOK true (flip 140) yv43 ws angular140) 53 1 = true := by decide +kernel
theorem yc140_54 : block (columnOK true (flip 140) yv43 ws angular140) 54 1 = true := by decide +kernel
theorem yc140_55 : block (columnOK true (flip 140) yv43 ws angular140) 55 1 = true := by decide +kernel
theorem yc140_56 : block (columnOK true (flip 140) yv43 ws angular140) 56 1 = true := by decide +kernel
theorem yc140_57 : block (columnOK true (flip 140) yv43 ws angular140) 57 1 = true := by decide +kernel
theorem yc140_58 : block (columnOK true (flip 140) yv43 ws angular140) 58 1 = true := by decide +kernel
theorem yc140_59 : block (columnOK true (flip 140) yv43 ws angular140) 59 1 = true := by decide +kernel
theorem yc140_60 : block (columnOK true (flip 140) yv43 ws angular140) 60 1 = true := by decide +kernel
theorem yc140 : every (columnOK true (flip 140) yv43 ws angular140) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc140_0 yc140_1 rfl rfl) yc140_2 rfl rfl) yc140_3 rfl rfl) yc140_4 rfl rfl) yc140_5 rfl rfl) yc140_6 rfl rfl) yc140_7 rfl rfl) yc140_8 rfl rfl) yc140_9 rfl rfl) yc140_10 rfl rfl) yc140_11 rfl rfl) yc140_12 rfl rfl) yc140_13 rfl rfl) yc140_14 rfl rfl) yc140_15 rfl rfl) yc140_16 rfl rfl) yc140_17 rfl rfl) yc140_18 rfl rfl) yc140_19 rfl rfl) yc140_20 rfl rfl) yc140_21 rfl rfl) yc140_22 rfl rfl) yc140_23 rfl rfl) yc140_24 rfl rfl) yc140_25 rfl rfl) yc140_26 rfl rfl) yc140_27 rfl rfl) yc140_28 rfl rfl) yc140_29 rfl rfl) yc140_30 rfl rfl) yc140_31 rfl rfl) yc140_32 rfl rfl) yc140_33 rfl rfl) yc140_34 rfl rfl) yc140_35 rfl rfl) yc140_36 rfl rfl) yc140_37 rfl rfl) yc140_38 rfl rfl) yc140_39 rfl rfl) yc140_40 rfl rfl) yc140_41 rfl rfl) yc140_42 rfl rfl) yc140_43 rfl rfl) yc140_44 rfl rfl) yc140_45 rfl rfl) yc140_46 rfl rfl) yc140_47 rfl rfl) yc140_48 rfl rfl) yc140_49 rfl rfl) yc140_50 rfl rfl) yc140_51 rfl rfl) yc140_52 rfl rfl) yc140_53 rfl rfl) yc140_54 rfl rfl) yc140_55 rfl rfl) yc140_56 rfl rfl) yc140_57 rfl rfl) yc140_58 rfl rfl) yc140_59 rfl rfl) yc140_60 rfl rfl)
theorem yl140 : link 1026 true (flip 140) (read b43) yv43 ws angular140 = true :=
  linkFull yt43 yc140 (by decide +kernel)
theorem mid140 : intermediateOK angular140 = true := by decide +kernel
