import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a30 : Data := yReal 30
def b30 : Data := yImag 30
theorem yr30_0 : block (angChecks 30 a30 b30) 0 34 = true := angBlock_to_block 30 a30 b30 0 34 (by decide +kernel)
theorem yr30_1 : block (angChecks 30 a30 b30) 34 34 = true := angBlock_to_block 30 a30 b30 34 34 (by decide +kernel)
theorem yr30_2 : block (angChecks 30 a30 b30) 68 34 = true := angBlock_to_block 30 a30 b30 68 34 (by decide +kernel)
theorem yr30_3 : block (angChecks 30 a30 b30) 102 34 = true := angBlock_to_block 30 a30 b30 102 34 (by decide +kernel)
theorem yr30_4 : block (angChecks 30 a30 b30) 136 34 = true := angBlock_to_block 30 a30 b30 136 34 (by decide +kernel)
theorem yr30_5 : block (angChecks 30 a30 b30) 170 34 = true := angBlock_to_block 30 a30 b30 170 34 (by decide +kernel)
theorem yr30_6 : block (angChecks 30 a30 b30) 204 34 = true := angBlock_to_block 30 a30 b30 204 34 (by decide +kernel)
theorem yr30_7 : block (angChecks 30 a30 b30) 238 34 = true := angBlock_to_block 30 a30 b30 238 34 (by decide +kernel)
theorem yr30_8 : block (angChecks 30 a30 b30) 272 34 = true := angBlock_to_block 30 a30 b30 272 34 (by decide +kernel)
theorem yr30_9 : block (angChecks 30 a30 b30) 306 34 = true := angBlock_to_block 30 a30 b30 306 34 (by decide +kernel)
theorem yr30_10 : block (angChecks 30 a30 b30) 340 34 = true := angBlock_to_block 30 a30 b30 340 34 (by decide +kernel)
theorem yr30_11 : block (angChecks 30 a30 b30) 374 34 = true := angBlock_to_block 30 a30 b30 374 34 (by decide +kernel)
theorem yr30_12 : block (angChecks 30 a30 b30) 408 34 = true := angBlock_to_block 30 a30 b30 408 34 (by decide +kernel)
theorem yr30_13 : block (angChecks 30 a30 b30) 442 34 = true := angBlock_to_block 30 a30 b30 442 34 (by decide +kernel)
theorem yr30_14 : block (angChecks 30 a30 b30) 476 34 = true := angBlock_to_block 30 a30 b30 476 34 (by decide +kernel)
theorem yr30_15 : block (angChecks 30 a30 b30) 510 34 = true := angBlock_to_block 30 a30 b30 510 34 (by decide +kernel)
theorem yr30_16 : block (angChecks 30 a30 b30) 544 34 = true := angBlock_to_block 30 a30 b30 544 34 (by decide +kernel)
theorem yr30_17 : block (angChecks 30 a30 b30) 578 34 = true := angBlock_to_block 30 a30 b30 578 34 (by decide +kernel)
theorem yr30_18 : block (angChecks 30 a30 b30) 612 34 = true := angBlock_to_block 30 a30 b30 612 34 (by decide +kernel)
theorem yr30_19 : block (angChecks 30 a30 b30) 646 34 = true := angBlock_to_block 30 a30 b30 646 34 (by decide +kernel)
theorem yr30_20 : block (angChecks 30 a30 b30) 680 34 = true := angBlock_to_block 30 a30 b30 680 34 (by decide +kernel)
theorem yr30_21 : block (angChecks 30 a30 b30) 714 34 = true := angBlock_to_block 30 a30 b30 714 34 (by decide +kernel)
theorem yr30_22 : block (angChecks 30 a30 b30) 748 34 = true := angBlock_to_block 30 a30 b30 748 34 (by decide +kernel)
theorem yr30_23 : block (angChecks 30 a30 b30) 782 34 = true := angBlock_to_block 30 a30 b30 782 34 (by decide +kernel)
theorem yr30_24 : block (angChecks 30 a30 b30) 816 34 = true := angBlock_to_block 30 a30 b30 816 34 (by decide +kernel)
theorem yr30_25 : block (angChecks 30 a30 b30) 850 34 = true := angBlock_to_block 30 a30 b30 850 34 (by decide +kernel)
theorem yr30_26 : block (angChecks 30 a30 b30) 884 34 = true := angBlock_to_block 30 a30 b30 884 34 (by decide +kernel)
theorem yr30_27 : block (angChecks 30 a30 b30) 918 34 = true := angBlock_to_block 30 a30 b30 918 34 (by decide +kernel)
theorem yr30_28 : block (angChecks 30 a30 b30) 952 34 = true := angBlock_to_block 30 a30 b30 952 34 (by decide +kernel)
theorem yr30_29 : block (angChecks 30 a30 b30) 986 34 = true := angBlock_to_block 30 a30 b30 986 34 (by decide +kernel)
theorem yr30_30 : block (angChecks 30 a30 b30) 1020 6 = true := angBlock_to_block 30 a30 b30 1020 6 (by decide +kernel)
theorem yr30 : angularOK (ycell 30) (read a30) (read b30) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr30_0 yr30_1 rfl rfl) yr30_2 rfl rfl) yr30_3 rfl rfl) yr30_4 rfl rfl) yr30_5 rfl rfl) yr30_6 rfl rfl) yr30_7 rfl rfl) yr30_8 rfl rfl) yr30_9 rfl rfl) yr30_10 rfl rfl) yr30_11 rfl rfl) yr30_12 rfl rfl) yr30_13 rfl rfl) yr30_14 rfl rfl) yr30_15 rfl rfl) yr30_16 rfl rfl) yr30_17 rfl rfl) yr30_18 rfl rfl) yr30_19 rfl rfl) yr30_20 rfl rfl) yr30_21 rfl rfl) yr30_22 rfl rfl) yr30_23 rfl rfl) yr30_24 rfl rfl) yr30_25 rfl rfl) yr30_26 rfl rfl) yr30_27 rfl rfl) yr30_28 rfl rfl) yr30_29 rfl rfl) yr30_30 rfl rfl) (by decide +kernel)

def yv30 : PackedRows := yPacked 30
theorem yt30_0 : block (taylorOK (read b30) yv30) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 0 65 (by decide +kernel)
theorem yt30_1 : block (taylorOK (read b30) yv30) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 65 65 (by decide +kernel)
theorem yt30_2 : block (taylorOK (read b30) yv30) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 130 65 (by decide +kernel)
theorem yt30_3 : block (taylorOK (read b30) yv30) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 195 65 (by decide +kernel)
theorem yt30_4 : block (taylorOK (read b30) yv30) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 260 65 (by decide +kernel)
theorem yt30_5 : block (taylorOK (read b30) yv30) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 325 65 (by decide +kernel)
theorem yt30_6 : block (taylorOK (read b30) yv30) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 390 65 (by decide +kernel)
theorem yt30_7 : block (taylorOK (read b30) yv30) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 455 65 (by decide +kernel)
theorem yt30_8 : block (taylorOK (read b30) yv30) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 520 65 (by decide +kernel)
theorem yt30_9 : block (taylorOK (read b30) yv30) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 585 65 (by decide +kernel)
theorem yt30_10 : block (taylorOK (read b30) yv30) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 650 65 (by decide +kernel)
theorem yt30_11 : block (taylorOK (read b30) yv30) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 715 65 (by decide +kernel)
theorem yt30_12 : block (taylorOK (read b30) yv30) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 780 65 (by decide +kernel)
theorem yt30_13 : block (taylorOK (read b30) yv30) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 845 65 (by decide +kernel)
theorem yt30_14 : block (taylorOK (read b30) yv30) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 910 65 (by decide +kernel)
theorem yt30_15 : block (taylorOK (read b30) yv30) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b30 yv30 975 51 (by decide +kernel)
theorem yt30 : every (taylorOK (read b30) yv30) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt30_0 yt30_1 rfl rfl) yt30_2 rfl rfl) yt30_3 rfl rfl) yt30_4 rfl rfl) yt30_5 rfl rfl) yt30_6 rfl rfl) yt30_7 rfl rfl) yt30_8 rfl rfl) yt30_9 rfl rfl) yt30_10 rfl rfl) yt30_11 rfl rfl) yt30_12 rfl rfl) yt30_13 rfl rfl) yt30_14 rfl rfl) yt30_15 rfl rfl)
theorem yc30_0 : block (columnOK true (flip 30) yv30 ws angular30) 0 1 = true := by decide +kernel
theorem yc30_1 : block (columnOK true (flip 30) yv30 ws angular30) 1 1 = true := by decide +kernel
theorem yc30_2 : block (columnOK true (flip 30) yv30 ws angular30) 2 1 = true := by decide +kernel
theorem yc30_3 : block (columnOK true (flip 30) yv30 ws angular30) 3 1 = true := by decide +kernel
theorem yc30_4 : block (columnOK true (flip 30) yv30 ws angular30) 4 1 = true := by decide +kernel
theorem yc30_5 : block (columnOK true (flip 30) yv30 ws angular30) 5 1 = true := by decide +kernel
theorem yc30_6 : block (columnOK true (flip 30) yv30 ws angular30) 6 1 = true := by decide +kernel
theorem yc30_7 : block (columnOK true (flip 30) yv30 ws angular30) 7 1 = true := by decide +kernel
theorem yc30_8 : block (columnOK true (flip 30) yv30 ws angular30) 8 1 = true := by decide +kernel
theorem yc30_9 : block (columnOK true (flip 30) yv30 ws angular30) 9 1 = true := by decide +kernel
theorem yc30_10 : block (columnOK true (flip 30) yv30 ws angular30) 10 1 = true := by decide +kernel
theorem yc30_11 : block (columnOK true (flip 30) yv30 ws angular30) 11 1 = true := by decide +kernel
theorem yc30_12 : block (columnOK true (flip 30) yv30 ws angular30) 12 1 = true := by decide +kernel
theorem yc30_13 : block (columnOK true (flip 30) yv30 ws angular30) 13 1 = true := by decide +kernel
theorem yc30_14 : block (columnOK true (flip 30) yv30 ws angular30) 14 1 = true := by decide +kernel
theorem yc30_15 : block (columnOK true (flip 30) yv30 ws angular30) 15 1 = true := by decide +kernel
theorem yc30_16 : block (columnOK true (flip 30) yv30 ws angular30) 16 1 = true := by decide +kernel
theorem yc30_17 : block (columnOK true (flip 30) yv30 ws angular30) 17 1 = true := by decide +kernel
theorem yc30_18 : block (columnOK true (flip 30) yv30 ws angular30) 18 1 = true := by decide +kernel
theorem yc30_19 : block (columnOK true (flip 30) yv30 ws angular30) 19 1 = true := by decide +kernel
theorem yc30_20 : block (columnOK true (flip 30) yv30 ws angular30) 20 1 = true := by decide +kernel
theorem yc30_21 : block (columnOK true (flip 30) yv30 ws angular30) 21 1 = true := by decide +kernel
theorem yc30_22 : block (columnOK true (flip 30) yv30 ws angular30) 22 1 = true := by decide +kernel
theorem yc30_23 : block (columnOK true (flip 30) yv30 ws angular30) 23 1 = true := by decide +kernel
theorem yc30_24 : block (columnOK true (flip 30) yv30 ws angular30) 24 1 = true := by decide +kernel
theorem yc30_25 : block (columnOK true (flip 30) yv30 ws angular30) 25 1 = true := by decide +kernel
theorem yc30_26 : block (columnOK true (flip 30) yv30 ws angular30) 26 1 = true := by decide +kernel
theorem yc30_27 : block (columnOK true (flip 30) yv30 ws angular30) 27 1 = true := by decide +kernel
theorem yc30_28 : block (columnOK true (flip 30) yv30 ws angular30) 28 1 = true := by decide +kernel
theorem yc30_29 : block (columnOK true (flip 30) yv30 ws angular30) 29 1 = true := by decide +kernel
theorem yc30_30 : block (columnOK true (flip 30) yv30 ws angular30) 30 1 = true := by decide +kernel
theorem yc30_31 : block (columnOK true (flip 30) yv30 ws angular30) 31 1 = true := by decide +kernel
theorem yc30_32 : block (columnOK true (flip 30) yv30 ws angular30) 32 1 = true := by decide +kernel
theorem yc30_33 : block (columnOK true (flip 30) yv30 ws angular30) 33 1 = true := by decide +kernel
theorem yc30_34 : block (columnOK true (flip 30) yv30 ws angular30) 34 1 = true := by decide +kernel
theorem yc30_35 : block (columnOK true (flip 30) yv30 ws angular30) 35 1 = true := by decide +kernel
theorem yc30_36 : block (columnOK true (flip 30) yv30 ws angular30) 36 1 = true := by decide +kernel
theorem yc30_37 : block (columnOK true (flip 30) yv30 ws angular30) 37 1 = true := by decide +kernel
theorem yc30_38 : block (columnOK true (flip 30) yv30 ws angular30) 38 1 = true := by decide +kernel
theorem yc30_39 : block (columnOK true (flip 30) yv30 ws angular30) 39 1 = true := by decide +kernel
theorem yc30_40 : block (columnOK true (flip 30) yv30 ws angular30) 40 1 = true := by decide +kernel
theorem yc30_41 : block (columnOK true (flip 30) yv30 ws angular30) 41 1 = true := by decide +kernel
theorem yc30_42 : block (columnOK true (flip 30) yv30 ws angular30) 42 1 = true := by decide +kernel
theorem yc30_43 : block (columnOK true (flip 30) yv30 ws angular30) 43 1 = true := by decide +kernel
theorem yc30_44 : block (columnOK true (flip 30) yv30 ws angular30) 44 1 = true := by decide +kernel
theorem yc30_45 : block (columnOK true (flip 30) yv30 ws angular30) 45 1 = true := by decide +kernel
theorem yc30_46 : block (columnOK true (flip 30) yv30 ws angular30) 46 1 = true := by decide +kernel
theorem yc30_47 : block (columnOK true (flip 30) yv30 ws angular30) 47 1 = true := by decide +kernel
theorem yc30_48 : block (columnOK true (flip 30) yv30 ws angular30) 48 1 = true := by decide +kernel
theorem yc30_49 : block (columnOK true (flip 30) yv30 ws angular30) 49 1 = true := by decide +kernel
theorem yc30_50 : block (columnOK true (flip 30) yv30 ws angular30) 50 1 = true := by decide +kernel
theorem yc30_51 : block (columnOK true (flip 30) yv30 ws angular30) 51 1 = true := by decide +kernel
theorem yc30_52 : block (columnOK true (flip 30) yv30 ws angular30) 52 1 = true := by decide +kernel
theorem yc30_53 : block (columnOK true (flip 30) yv30 ws angular30) 53 1 = true := by decide +kernel
theorem yc30_54 : block (columnOK true (flip 30) yv30 ws angular30) 54 1 = true := by decide +kernel
theorem yc30_55 : block (columnOK true (flip 30) yv30 ws angular30) 55 1 = true := by decide +kernel
theorem yc30_56 : block (columnOK true (flip 30) yv30 ws angular30) 56 1 = true := by decide +kernel
theorem yc30_57 : block (columnOK true (flip 30) yv30 ws angular30) 57 1 = true := by decide +kernel
theorem yc30_58 : block (columnOK true (flip 30) yv30 ws angular30) 58 1 = true := by decide +kernel
theorem yc30_59 : block (columnOK true (flip 30) yv30 ws angular30) 59 1 = true := by decide +kernel
theorem yc30_60 : block (columnOK true (flip 30) yv30 ws angular30) 60 1 = true := by decide +kernel
theorem yc30 : every (columnOK true (flip 30) yv30 ws angular30) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc30_0 yc30_1 rfl rfl) yc30_2 rfl rfl) yc30_3 rfl rfl) yc30_4 rfl rfl) yc30_5 rfl rfl) yc30_6 rfl rfl) yc30_7 rfl rfl) yc30_8 rfl rfl) yc30_9 rfl rfl) yc30_10 rfl rfl) yc30_11 rfl rfl) yc30_12 rfl rfl) yc30_13 rfl rfl) yc30_14 rfl rfl) yc30_15 rfl rfl) yc30_16 rfl rfl) yc30_17 rfl rfl) yc30_18 rfl rfl) yc30_19 rfl rfl) yc30_20 rfl rfl) yc30_21 rfl rfl) yc30_22 rfl rfl) yc30_23 rfl rfl) yc30_24 rfl rfl) yc30_25 rfl rfl) yc30_26 rfl rfl) yc30_27 rfl rfl) yc30_28 rfl rfl) yc30_29 rfl rfl) yc30_30 rfl rfl) yc30_31 rfl rfl) yc30_32 rfl rfl) yc30_33 rfl rfl) yc30_34 rfl rfl) yc30_35 rfl rfl) yc30_36 rfl rfl) yc30_37 rfl rfl) yc30_38 rfl rfl) yc30_39 rfl rfl) yc30_40 rfl rfl) yc30_41 rfl rfl) yc30_42 rfl rfl) yc30_43 rfl rfl) yc30_44 rfl rfl) yc30_45 rfl rfl) yc30_46 rfl rfl) yc30_47 rfl rfl) yc30_48 rfl rfl) yc30_49 rfl rfl) yc30_50 rfl rfl) yc30_51 rfl rfl) yc30_52 rfl rfl) yc30_53 rfl rfl) yc30_54 rfl rfl) yc30_55 rfl rfl) yc30_56 rfl rfl) yc30_57 rfl rfl) yc30_58 rfl rfl) yc30_59 rfl rfl) yc30_60 rfl rfl)
theorem yl30 : link 1026 true (flip 30) (read b30) yv30 ws angular30 = true :=
  linkFull yt30 yc30 (by decide +kernel)
theorem mid30 : intermediateOK angular30 = true := by decide +kernel
theorem yc127_0 : block (columnOK true (flip 127) yv30 ws angular127) 0 1 = true := by decide +kernel
theorem yc127_1 : block (columnOK true (flip 127) yv30 ws angular127) 1 1 = true := by decide +kernel
theorem yc127_2 : block (columnOK true (flip 127) yv30 ws angular127) 2 1 = true := by decide +kernel
theorem yc127_3 : block (columnOK true (flip 127) yv30 ws angular127) 3 1 = true := by decide +kernel
theorem yc127_4 : block (columnOK true (flip 127) yv30 ws angular127) 4 1 = true := by decide +kernel
theorem yc127_5 : block (columnOK true (flip 127) yv30 ws angular127) 5 1 = true := by decide +kernel
theorem yc127_6 : block (columnOK true (flip 127) yv30 ws angular127) 6 1 = true := by decide +kernel
theorem yc127_7 : block (columnOK true (flip 127) yv30 ws angular127) 7 1 = true := by decide +kernel
theorem yc127_8 : block (columnOK true (flip 127) yv30 ws angular127) 8 1 = true := by decide +kernel
theorem yc127_9 : block (columnOK true (flip 127) yv30 ws angular127) 9 1 = true := by decide +kernel
theorem yc127_10 : block (columnOK true (flip 127) yv30 ws angular127) 10 1 = true := by decide +kernel
theorem yc127_11 : block (columnOK true (flip 127) yv30 ws angular127) 11 1 = true := by decide +kernel
theorem yc127_12 : block (columnOK true (flip 127) yv30 ws angular127) 12 1 = true := by decide +kernel
theorem yc127_13 : block (columnOK true (flip 127) yv30 ws angular127) 13 1 = true := by decide +kernel
theorem yc127_14 : block (columnOK true (flip 127) yv30 ws angular127) 14 1 = true := by decide +kernel
theorem yc127_15 : block (columnOK true (flip 127) yv30 ws angular127) 15 1 = true := by decide +kernel
theorem yc127_16 : block (columnOK true (flip 127) yv30 ws angular127) 16 1 = true := by decide +kernel
theorem yc127_17 : block (columnOK true (flip 127) yv30 ws angular127) 17 1 = true := by decide +kernel
theorem yc127_18 : block (columnOK true (flip 127) yv30 ws angular127) 18 1 = true := by decide +kernel
theorem yc127_19 : block (columnOK true (flip 127) yv30 ws angular127) 19 1 = true := by decide +kernel
theorem yc127_20 : block (columnOK true (flip 127) yv30 ws angular127) 20 1 = true := by decide +kernel
theorem yc127_21 : block (columnOK true (flip 127) yv30 ws angular127) 21 1 = true := by decide +kernel
theorem yc127_22 : block (columnOK true (flip 127) yv30 ws angular127) 22 1 = true := by decide +kernel
theorem yc127_23 : block (columnOK true (flip 127) yv30 ws angular127) 23 1 = true := by decide +kernel
theorem yc127_24 : block (columnOK true (flip 127) yv30 ws angular127) 24 1 = true := by decide +kernel
theorem yc127_25 : block (columnOK true (flip 127) yv30 ws angular127) 25 1 = true := by decide +kernel
theorem yc127_26 : block (columnOK true (flip 127) yv30 ws angular127) 26 1 = true := by decide +kernel
theorem yc127_27 : block (columnOK true (flip 127) yv30 ws angular127) 27 1 = true := by decide +kernel
theorem yc127_28 : block (columnOK true (flip 127) yv30 ws angular127) 28 1 = true := by decide +kernel
theorem yc127_29 : block (columnOK true (flip 127) yv30 ws angular127) 29 1 = true := by decide +kernel
theorem yc127_30 : block (columnOK true (flip 127) yv30 ws angular127) 30 1 = true := by decide +kernel
theorem yc127_31 : block (columnOK true (flip 127) yv30 ws angular127) 31 1 = true := by decide +kernel
theorem yc127_32 : block (columnOK true (flip 127) yv30 ws angular127) 32 1 = true := by decide +kernel
theorem yc127_33 : block (columnOK true (flip 127) yv30 ws angular127) 33 1 = true := by decide +kernel
theorem yc127_34 : block (columnOK true (flip 127) yv30 ws angular127) 34 1 = true := by decide +kernel
theorem yc127_35 : block (columnOK true (flip 127) yv30 ws angular127) 35 1 = true := by decide +kernel
theorem yc127_36 : block (columnOK true (flip 127) yv30 ws angular127) 36 1 = true := by decide +kernel
theorem yc127_37 : block (columnOK true (flip 127) yv30 ws angular127) 37 1 = true := by decide +kernel
theorem yc127_38 : block (columnOK true (flip 127) yv30 ws angular127) 38 1 = true := by decide +kernel
theorem yc127_39 : block (columnOK true (flip 127) yv30 ws angular127) 39 1 = true := by decide +kernel
theorem yc127_40 : block (columnOK true (flip 127) yv30 ws angular127) 40 1 = true := by decide +kernel
theorem yc127_41 : block (columnOK true (flip 127) yv30 ws angular127) 41 1 = true := by decide +kernel
theorem yc127_42 : block (columnOK true (flip 127) yv30 ws angular127) 42 1 = true := by decide +kernel
theorem yc127_43 : block (columnOK true (flip 127) yv30 ws angular127) 43 1 = true := by decide +kernel
theorem yc127_44 : block (columnOK true (flip 127) yv30 ws angular127) 44 1 = true := by decide +kernel
theorem yc127_45 : block (columnOK true (flip 127) yv30 ws angular127) 45 1 = true := by decide +kernel
theorem yc127_46 : block (columnOK true (flip 127) yv30 ws angular127) 46 1 = true := by decide +kernel
theorem yc127_47 : block (columnOK true (flip 127) yv30 ws angular127) 47 1 = true := by decide +kernel
theorem yc127_48 : block (columnOK true (flip 127) yv30 ws angular127) 48 1 = true := by decide +kernel
theorem yc127_49 : block (columnOK true (flip 127) yv30 ws angular127) 49 1 = true := by decide +kernel
theorem yc127_50 : block (columnOK true (flip 127) yv30 ws angular127) 50 1 = true := by decide +kernel
theorem yc127_51 : block (columnOK true (flip 127) yv30 ws angular127) 51 1 = true := by decide +kernel
theorem yc127_52 : block (columnOK true (flip 127) yv30 ws angular127) 52 1 = true := by decide +kernel
theorem yc127_53 : block (columnOK true (flip 127) yv30 ws angular127) 53 1 = true := by decide +kernel
theorem yc127_54 : block (columnOK true (flip 127) yv30 ws angular127) 54 1 = true := by decide +kernel
theorem yc127_55 : block (columnOK true (flip 127) yv30 ws angular127) 55 1 = true := by decide +kernel
theorem yc127_56 : block (columnOK true (flip 127) yv30 ws angular127) 56 1 = true := by decide +kernel
theorem yc127_57 : block (columnOK true (flip 127) yv30 ws angular127) 57 1 = true := by decide +kernel
theorem yc127_58 : block (columnOK true (flip 127) yv30 ws angular127) 58 1 = true := by decide +kernel
theorem yc127_59 : block (columnOK true (flip 127) yv30 ws angular127) 59 1 = true := by decide +kernel
theorem yc127_60 : block (columnOK true (flip 127) yv30 ws angular127) 60 1 = true := by decide +kernel
theorem yc127 : every (columnOK true (flip 127) yv30 ws angular127) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc127_0 yc127_1 rfl rfl) yc127_2 rfl rfl) yc127_3 rfl rfl) yc127_4 rfl rfl) yc127_5 rfl rfl) yc127_6 rfl rfl) yc127_7 rfl rfl) yc127_8 rfl rfl) yc127_9 rfl rfl) yc127_10 rfl rfl) yc127_11 rfl rfl) yc127_12 rfl rfl) yc127_13 rfl rfl) yc127_14 rfl rfl) yc127_15 rfl rfl) yc127_16 rfl rfl) yc127_17 rfl rfl) yc127_18 rfl rfl) yc127_19 rfl rfl) yc127_20 rfl rfl) yc127_21 rfl rfl) yc127_22 rfl rfl) yc127_23 rfl rfl) yc127_24 rfl rfl) yc127_25 rfl rfl) yc127_26 rfl rfl) yc127_27 rfl rfl) yc127_28 rfl rfl) yc127_29 rfl rfl) yc127_30 rfl rfl) yc127_31 rfl rfl) yc127_32 rfl rfl) yc127_33 rfl rfl) yc127_34 rfl rfl) yc127_35 rfl rfl) yc127_36 rfl rfl) yc127_37 rfl rfl) yc127_38 rfl rfl) yc127_39 rfl rfl) yc127_40 rfl rfl) yc127_41 rfl rfl) yc127_42 rfl rfl) yc127_43 rfl rfl) yc127_44 rfl rfl) yc127_45 rfl rfl) yc127_46 rfl rfl) yc127_47 rfl rfl) yc127_48 rfl rfl) yc127_49 rfl rfl) yc127_50 rfl rfl) yc127_51 rfl rfl) yc127_52 rfl rfl) yc127_53 rfl rfl) yc127_54 rfl rfl) yc127_55 rfl rfl) yc127_56 rfl rfl) yc127_57 rfl rfl) yc127_58 rfl rfl) yc127_59 rfl rfl) yc127_60 rfl rfl)
theorem yl127 : link 1026 true (flip 127) (read b30) yv30 ws angular127 = true :=
  linkFull yt30 yc127 (by decide +kernel)
theorem mid127 : intermediateOK angular127 = true := by decide +kernel
