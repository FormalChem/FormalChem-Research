import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a57 : Data := yReal 57
def b57 : Data := yImag 57
theorem yr57_0 : block (angChecks 57 a57 b57) 0 34 = true := angBlock_to_block 57 a57 b57 0 34 (by decide +kernel)
theorem yr57_1 : block (angChecks 57 a57 b57) 34 34 = true := angBlock_to_block 57 a57 b57 34 34 (by decide +kernel)
theorem yr57_2 : block (angChecks 57 a57 b57) 68 34 = true := angBlock_to_block 57 a57 b57 68 34 (by decide +kernel)
theorem yr57_3 : block (angChecks 57 a57 b57) 102 34 = true := angBlock_to_block 57 a57 b57 102 34 (by decide +kernel)
theorem yr57_4 : block (angChecks 57 a57 b57) 136 34 = true := angBlock_to_block 57 a57 b57 136 34 (by decide +kernel)
theorem yr57_5 : block (angChecks 57 a57 b57) 170 34 = true := angBlock_to_block 57 a57 b57 170 34 (by decide +kernel)
theorem yr57_6 : block (angChecks 57 a57 b57) 204 34 = true := angBlock_to_block 57 a57 b57 204 34 (by decide +kernel)
theorem yr57_7 : block (angChecks 57 a57 b57) 238 34 = true := angBlock_to_block 57 a57 b57 238 34 (by decide +kernel)
theorem yr57_8 : block (angChecks 57 a57 b57) 272 34 = true := angBlock_to_block 57 a57 b57 272 34 (by decide +kernel)
theorem yr57_9 : block (angChecks 57 a57 b57) 306 34 = true := angBlock_to_block 57 a57 b57 306 34 (by decide +kernel)
theorem yr57_10 : block (angChecks 57 a57 b57) 340 34 = true := angBlock_to_block 57 a57 b57 340 34 (by decide +kernel)
theorem yr57_11 : block (angChecks 57 a57 b57) 374 34 = true := angBlock_to_block 57 a57 b57 374 34 (by decide +kernel)
theorem yr57_12 : block (angChecks 57 a57 b57) 408 34 = true := angBlock_to_block 57 a57 b57 408 34 (by decide +kernel)
theorem yr57_13 : block (angChecks 57 a57 b57) 442 34 = true := angBlock_to_block 57 a57 b57 442 34 (by decide +kernel)
theorem yr57_14 : block (angChecks 57 a57 b57) 476 34 = true := angBlock_to_block 57 a57 b57 476 34 (by decide +kernel)
theorem yr57_15 : block (angChecks 57 a57 b57) 510 34 = true := angBlock_to_block 57 a57 b57 510 34 (by decide +kernel)
theorem yr57_16 : block (angChecks 57 a57 b57) 544 34 = true := angBlock_to_block 57 a57 b57 544 34 (by decide +kernel)
theorem yr57_17 : block (angChecks 57 a57 b57) 578 34 = true := angBlock_to_block 57 a57 b57 578 34 (by decide +kernel)
theorem yr57_18 : block (angChecks 57 a57 b57) 612 34 = true := angBlock_to_block 57 a57 b57 612 34 (by decide +kernel)
theorem yr57_19 : block (angChecks 57 a57 b57) 646 34 = true := angBlock_to_block 57 a57 b57 646 34 (by decide +kernel)
theorem yr57_20 : block (angChecks 57 a57 b57) 680 34 = true := angBlock_to_block 57 a57 b57 680 34 (by decide +kernel)
theorem yr57_21 : block (angChecks 57 a57 b57) 714 34 = true := angBlock_to_block 57 a57 b57 714 34 (by decide +kernel)
theorem yr57_22 : block (angChecks 57 a57 b57) 748 34 = true := angBlock_to_block 57 a57 b57 748 34 (by decide +kernel)
theorem yr57_23 : block (angChecks 57 a57 b57) 782 34 = true := angBlock_to_block 57 a57 b57 782 34 (by decide +kernel)
theorem yr57_24 : block (angChecks 57 a57 b57) 816 34 = true := angBlock_to_block 57 a57 b57 816 34 (by decide +kernel)
theorem yr57_25 : block (angChecks 57 a57 b57) 850 34 = true := angBlock_to_block 57 a57 b57 850 34 (by decide +kernel)
theorem yr57_26 : block (angChecks 57 a57 b57) 884 34 = true := angBlock_to_block 57 a57 b57 884 34 (by decide +kernel)
theorem yr57_27 : block (angChecks 57 a57 b57) 918 34 = true := angBlock_to_block 57 a57 b57 918 34 (by decide +kernel)
theorem yr57_28 : block (angChecks 57 a57 b57) 952 34 = true := angBlock_to_block 57 a57 b57 952 34 (by decide +kernel)
theorem yr57_29 : block (angChecks 57 a57 b57) 986 34 = true := angBlock_to_block 57 a57 b57 986 34 (by decide +kernel)
theorem yr57_30 : block (angChecks 57 a57 b57) 1020 6 = true := angBlock_to_block 57 a57 b57 1020 6 (by decide +kernel)
theorem yr57 : angularOK (ycell 57) (read a57) (read b57) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr57_0 yr57_1 rfl rfl) yr57_2 rfl rfl) yr57_3 rfl rfl) yr57_4 rfl rfl) yr57_5 rfl rfl) yr57_6 rfl rfl) yr57_7 rfl rfl) yr57_8 rfl rfl) yr57_9 rfl rfl) yr57_10 rfl rfl) yr57_11 rfl rfl) yr57_12 rfl rfl) yr57_13 rfl rfl) yr57_14 rfl rfl) yr57_15 rfl rfl) yr57_16 rfl rfl) yr57_17 rfl rfl) yr57_18 rfl rfl) yr57_19 rfl rfl) yr57_20 rfl rfl) yr57_21 rfl rfl) yr57_22 rfl rfl) yr57_23 rfl rfl) yr57_24 rfl rfl) yr57_25 rfl rfl) yr57_26 rfl rfl) yr57_27 rfl rfl) yr57_28 rfl rfl) yr57_29 rfl rfl) yr57_30 rfl rfl) (by decide +kernel)

def yv57 : PackedRows := yPacked 57
theorem yt57_0 : block (taylorOK (read b57) yv57) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 0 65 (by decide +kernel)
theorem yt57_1 : block (taylorOK (read b57) yv57) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 65 65 (by decide +kernel)
theorem yt57_2 : block (taylorOK (read b57) yv57) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 130 65 (by decide +kernel)
theorem yt57_3 : block (taylorOK (read b57) yv57) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 195 65 (by decide +kernel)
theorem yt57_4 : block (taylorOK (read b57) yv57) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 260 65 (by decide +kernel)
theorem yt57_5 : block (taylorOK (read b57) yv57) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 325 65 (by decide +kernel)
theorem yt57_6 : block (taylorOK (read b57) yv57) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 390 65 (by decide +kernel)
theorem yt57_7 : block (taylorOK (read b57) yv57) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 455 65 (by decide +kernel)
theorem yt57_8 : block (taylorOK (read b57) yv57) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 520 65 (by decide +kernel)
theorem yt57_9 : block (taylorOK (read b57) yv57) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 585 65 (by decide +kernel)
theorem yt57_10 : block (taylorOK (read b57) yv57) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 650 65 (by decide +kernel)
theorem yt57_11 : block (taylorOK (read b57) yv57) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 715 65 (by decide +kernel)
theorem yt57_12 : block (taylorOK (read b57) yv57) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 780 65 (by decide +kernel)
theorem yt57_13 : block (taylorOK (read b57) yv57) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 845 65 (by decide +kernel)
theorem yt57_14 : block (taylorOK (read b57) yv57) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 910 65 (by decide +kernel)
theorem yt57_15 : block (taylorOK (read b57) yv57) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b57 yv57 975 51 (by decide +kernel)
theorem yt57 : every (taylorOK (read b57) yv57) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt57_0 yt57_1 rfl rfl) yt57_2 rfl rfl) yt57_3 rfl rfl) yt57_4 rfl rfl) yt57_5 rfl rfl) yt57_6 rfl rfl) yt57_7 rfl rfl) yt57_8 rfl rfl) yt57_9 rfl rfl) yt57_10 rfl rfl) yt57_11 rfl rfl) yt57_12 rfl rfl) yt57_13 rfl rfl) yt57_14 rfl rfl) yt57_15 rfl rfl)
theorem yc57_0 : block (columnOK true (flip 57) yv57 ws angular57) 0 1 = true := by decide +kernel
theorem yc57_1 : block (columnOK true (flip 57) yv57 ws angular57) 1 1 = true := by decide +kernel
theorem yc57_2 : block (columnOK true (flip 57) yv57 ws angular57) 2 1 = true := by decide +kernel
theorem yc57_3 : block (columnOK true (flip 57) yv57 ws angular57) 3 1 = true := by decide +kernel
theorem yc57_4 : block (columnOK true (flip 57) yv57 ws angular57) 4 1 = true := by decide +kernel
theorem yc57_5 : block (columnOK true (flip 57) yv57 ws angular57) 5 1 = true := by decide +kernel
theorem yc57_6 : block (columnOK true (flip 57) yv57 ws angular57) 6 1 = true := by decide +kernel
theorem yc57_7 : block (columnOK true (flip 57) yv57 ws angular57) 7 1 = true := by decide +kernel
theorem yc57_8 : block (columnOK true (flip 57) yv57 ws angular57) 8 1 = true := by decide +kernel
theorem yc57_9 : block (columnOK true (flip 57) yv57 ws angular57) 9 1 = true := by decide +kernel
theorem yc57_10 : block (columnOK true (flip 57) yv57 ws angular57) 10 1 = true := by decide +kernel
theorem yc57_11 : block (columnOK true (flip 57) yv57 ws angular57) 11 1 = true := by decide +kernel
theorem yc57_12 : block (columnOK true (flip 57) yv57 ws angular57) 12 1 = true := by decide +kernel
theorem yc57_13 : block (columnOK true (flip 57) yv57 ws angular57) 13 1 = true := by decide +kernel
theorem yc57_14 : block (columnOK true (flip 57) yv57 ws angular57) 14 1 = true := by decide +kernel
theorem yc57_15 : block (columnOK true (flip 57) yv57 ws angular57) 15 1 = true := by decide +kernel
theorem yc57_16 : block (columnOK true (flip 57) yv57 ws angular57) 16 1 = true := by decide +kernel
theorem yc57_17 : block (columnOK true (flip 57) yv57 ws angular57) 17 1 = true := by decide +kernel
theorem yc57_18 : block (columnOK true (flip 57) yv57 ws angular57) 18 1 = true := by decide +kernel
theorem yc57_19 : block (columnOK true (flip 57) yv57 ws angular57) 19 1 = true := by decide +kernel
theorem yc57_20 : block (columnOK true (flip 57) yv57 ws angular57) 20 1 = true := by decide +kernel
theorem yc57_21 : block (columnOK true (flip 57) yv57 ws angular57) 21 1 = true := by decide +kernel
theorem yc57_22 : block (columnOK true (flip 57) yv57 ws angular57) 22 1 = true := by decide +kernel
theorem yc57_23 : block (columnOK true (flip 57) yv57 ws angular57) 23 1 = true := by decide +kernel
theorem yc57_24 : block (columnOK true (flip 57) yv57 ws angular57) 24 1 = true := by decide +kernel
theorem yc57_25 : block (columnOK true (flip 57) yv57 ws angular57) 25 1 = true := by decide +kernel
theorem yc57_26 : block (columnOK true (flip 57) yv57 ws angular57) 26 1 = true := by decide +kernel
theorem yc57_27 : block (columnOK true (flip 57) yv57 ws angular57) 27 1 = true := by decide +kernel
theorem yc57_28 : block (columnOK true (flip 57) yv57 ws angular57) 28 1 = true := by decide +kernel
theorem yc57_29 : block (columnOK true (flip 57) yv57 ws angular57) 29 1 = true := by decide +kernel
theorem yc57_30 : block (columnOK true (flip 57) yv57 ws angular57) 30 1 = true := by decide +kernel
theorem yc57_31 : block (columnOK true (flip 57) yv57 ws angular57) 31 1 = true := by decide +kernel
theorem yc57_32 : block (columnOK true (flip 57) yv57 ws angular57) 32 1 = true := by decide +kernel
theorem yc57_33 : block (columnOK true (flip 57) yv57 ws angular57) 33 1 = true := by decide +kernel
theorem yc57_34 : block (columnOK true (flip 57) yv57 ws angular57) 34 1 = true := by decide +kernel
theorem yc57_35 : block (columnOK true (flip 57) yv57 ws angular57) 35 1 = true := by decide +kernel
theorem yc57_36 : block (columnOK true (flip 57) yv57 ws angular57) 36 1 = true := by decide +kernel
theorem yc57_37 : block (columnOK true (flip 57) yv57 ws angular57) 37 1 = true := by decide +kernel
theorem yc57_38 : block (columnOK true (flip 57) yv57 ws angular57) 38 1 = true := by decide +kernel
theorem yc57_39 : block (columnOK true (flip 57) yv57 ws angular57) 39 1 = true := by decide +kernel
theorem yc57_40 : block (columnOK true (flip 57) yv57 ws angular57) 40 1 = true := by decide +kernel
theorem yc57_41 : block (columnOK true (flip 57) yv57 ws angular57) 41 1 = true := by decide +kernel
theorem yc57_42 : block (columnOK true (flip 57) yv57 ws angular57) 42 1 = true := by decide +kernel
theorem yc57_43 : block (columnOK true (flip 57) yv57 ws angular57) 43 1 = true := by decide +kernel
theorem yc57_44 : block (columnOK true (flip 57) yv57 ws angular57) 44 1 = true := by decide +kernel
theorem yc57_45 : block (columnOK true (flip 57) yv57 ws angular57) 45 1 = true := by decide +kernel
theorem yc57_46 : block (columnOK true (flip 57) yv57 ws angular57) 46 1 = true := by decide +kernel
theorem yc57_47 : block (columnOK true (flip 57) yv57 ws angular57) 47 1 = true := by decide +kernel
theorem yc57_48 : block (columnOK true (flip 57) yv57 ws angular57) 48 1 = true := by decide +kernel
theorem yc57_49 : block (columnOK true (flip 57) yv57 ws angular57) 49 1 = true := by decide +kernel
theorem yc57_50 : block (columnOK true (flip 57) yv57 ws angular57) 50 1 = true := by decide +kernel
theorem yc57_51 : block (columnOK true (flip 57) yv57 ws angular57) 51 1 = true := by decide +kernel
theorem yc57_52 : block (columnOK true (flip 57) yv57 ws angular57) 52 1 = true := by decide +kernel
theorem yc57_53 : block (columnOK true (flip 57) yv57 ws angular57) 53 1 = true := by decide +kernel
theorem yc57_54 : block (columnOK true (flip 57) yv57 ws angular57) 54 1 = true := by decide +kernel
theorem yc57_55 : block (columnOK true (flip 57) yv57 ws angular57) 55 1 = true := by decide +kernel
theorem yc57_56 : block (columnOK true (flip 57) yv57 ws angular57) 56 1 = true := by decide +kernel
theorem yc57_57 : block (columnOK true (flip 57) yv57 ws angular57) 57 1 = true := by decide +kernel
theorem yc57_58 : block (columnOK true (flip 57) yv57 ws angular57) 58 1 = true := by decide +kernel
theorem yc57_59 : block (columnOK true (flip 57) yv57 ws angular57) 59 1 = true := by decide +kernel
theorem yc57_60 : block (columnOK true (flip 57) yv57 ws angular57) 60 1 = true := by decide +kernel
theorem yc57 : every (columnOK true (flip 57) yv57 ws angular57) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc57_0 yc57_1 rfl rfl) yc57_2 rfl rfl) yc57_3 rfl rfl) yc57_4 rfl rfl) yc57_5 rfl rfl) yc57_6 rfl rfl) yc57_7 rfl rfl) yc57_8 rfl rfl) yc57_9 rfl rfl) yc57_10 rfl rfl) yc57_11 rfl rfl) yc57_12 rfl rfl) yc57_13 rfl rfl) yc57_14 rfl rfl) yc57_15 rfl rfl) yc57_16 rfl rfl) yc57_17 rfl rfl) yc57_18 rfl rfl) yc57_19 rfl rfl) yc57_20 rfl rfl) yc57_21 rfl rfl) yc57_22 rfl rfl) yc57_23 rfl rfl) yc57_24 rfl rfl) yc57_25 rfl rfl) yc57_26 rfl rfl) yc57_27 rfl rfl) yc57_28 rfl rfl) yc57_29 rfl rfl) yc57_30 rfl rfl) yc57_31 rfl rfl) yc57_32 rfl rfl) yc57_33 rfl rfl) yc57_34 rfl rfl) yc57_35 rfl rfl) yc57_36 rfl rfl) yc57_37 rfl rfl) yc57_38 rfl rfl) yc57_39 rfl rfl) yc57_40 rfl rfl) yc57_41 rfl rfl) yc57_42 rfl rfl) yc57_43 rfl rfl) yc57_44 rfl rfl) yc57_45 rfl rfl) yc57_46 rfl rfl) yc57_47 rfl rfl) yc57_48 rfl rfl) yc57_49 rfl rfl) yc57_50 rfl rfl) yc57_51 rfl rfl) yc57_52 rfl rfl) yc57_53 rfl rfl) yc57_54 rfl rfl) yc57_55 rfl rfl) yc57_56 rfl rfl) yc57_57 rfl rfl) yc57_58 rfl rfl) yc57_59 rfl rfl) yc57_60 rfl rfl)
theorem yl57 : link 1026 true (flip 57) (read b57) yv57 ws angular57 = true :=
  linkFull yt57 yc57 (by decide +kernel)
theorem mid57 : intermediateOK angular57 = true := by decide +kernel
theorem yc154_0 : block (columnOK true (flip 154) yv57 ws angular154) 0 1 = true := by decide +kernel
theorem yc154_1 : block (columnOK true (flip 154) yv57 ws angular154) 1 1 = true := by decide +kernel
theorem yc154_2 : block (columnOK true (flip 154) yv57 ws angular154) 2 1 = true := by decide +kernel
theorem yc154_3 : block (columnOK true (flip 154) yv57 ws angular154) 3 1 = true := by decide +kernel
theorem yc154_4 : block (columnOK true (flip 154) yv57 ws angular154) 4 1 = true := by decide +kernel
theorem yc154_5 : block (columnOK true (flip 154) yv57 ws angular154) 5 1 = true := by decide +kernel
theorem yc154_6 : block (columnOK true (flip 154) yv57 ws angular154) 6 1 = true := by decide +kernel
theorem yc154_7 : block (columnOK true (flip 154) yv57 ws angular154) 7 1 = true := by decide +kernel
theorem yc154_8 : block (columnOK true (flip 154) yv57 ws angular154) 8 1 = true := by decide +kernel
theorem yc154_9 : block (columnOK true (flip 154) yv57 ws angular154) 9 1 = true := by decide +kernel
theorem yc154_10 : block (columnOK true (flip 154) yv57 ws angular154) 10 1 = true := by decide +kernel
theorem yc154_11 : block (columnOK true (flip 154) yv57 ws angular154) 11 1 = true := by decide +kernel
theorem yc154_12 : block (columnOK true (flip 154) yv57 ws angular154) 12 1 = true := by decide +kernel
theorem yc154_13 : block (columnOK true (flip 154) yv57 ws angular154) 13 1 = true := by decide +kernel
theorem yc154_14 : block (columnOK true (flip 154) yv57 ws angular154) 14 1 = true := by decide +kernel
theorem yc154_15 : block (columnOK true (flip 154) yv57 ws angular154) 15 1 = true := by decide +kernel
theorem yc154_16 : block (columnOK true (flip 154) yv57 ws angular154) 16 1 = true := by decide +kernel
theorem yc154_17 : block (columnOK true (flip 154) yv57 ws angular154) 17 1 = true := by decide +kernel
theorem yc154_18 : block (columnOK true (flip 154) yv57 ws angular154) 18 1 = true := by decide +kernel
theorem yc154_19 : block (columnOK true (flip 154) yv57 ws angular154) 19 1 = true := by decide +kernel
theorem yc154_20 : block (columnOK true (flip 154) yv57 ws angular154) 20 1 = true := by decide +kernel
theorem yc154_21 : block (columnOK true (flip 154) yv57 ws angular154) 21 1 = true := by decide +kernel
theorem yc154_22 : block (columnOK true (flip 154) yv57 ws angular154) 22 1 = true := by decide +kernel
theorem yc154_23 : block (columnOK true (flip 154) yv57 ws angular154) 23 1 = true := by decide +kernel
theorem yc154_24 : block (columnOK true (flip 154) yv57 ws angular154) 24 1 = true := by decide +kernel
theorem yc154_25 : block (columnOK true (flip 154) yv57 ws angular154) 25 1 = true := by decide +kernel
theorem yc154_26 : block (columnOK true (flip 154) yv57 ws angular154) 26 1 = true := by decide +kernel
theorem yc154_27 : block (columnOK true (flip 154) yv57 ws angular154) 27 1 = true := by decide +kernel
theorem yc154_28 : block (columnOK true (flip 154) yv57 ws angular154) 28 1 = true := by decide +kernel
theorem yc154_29 : block (columnOK true (flip 154) yv57 ws angular154) 29 1 = true := by decide +kernel
theorem yc154_30 : block (columnOK true (flip 154) yv57 ws angular154) 30 1 = true := by decide +kernel
theorem yc154_31 : block (columnOK true (flip 154) yv57 ws angular154) 31 1 = true := by decide +kernel
theorem yc154_32 : block (columnOK true (flip 154) yv57 ws angular154) 32 1 = true := by decide +kernel
theorem yc154_33 : block (columnOK true (flip 154) yv57 ws angular154) 33 1 = true := by decide +kernel
theorem yc154_34 : block (columnOK true (flip 154) yv57 ws angular154) 34 1 = true := by decide +kernel
theorem yc154_35 : block (columnOK true (flip 154) yv57 ws angular154) 35 1 = true := by decide +kernel
theorem yc154_36 : block (columnOK true (flip 154) yv57 ws angular154) 36 1 = true := by decide +kernel
theorem yc154_37 : block (columnOK true (flip 154) yv57 ws angular154) 37 1 = true := by decide +kernel
theorem yc154_38 : block (columnOK true (flip 154) yv57 ws angular154) 38 1 = true := by decide +kernel
theorem yc154_39 : block (columnOK true (flip 154) yv57 ws angular154) 39 1 = true := by decide +kernel
theorem yc154_40 : block (columnOK true (flip 154) yv57 ws angular154) 40 1 = true := by decide +kernel
theorem yc154_41 : block (columnOK true (flip 154) yv57 ws angular154) 41 1 = true := by decide +kernel
theorem yc154_42 : block (columnOK true (flip 154) yv57 ws angular154) 42 1 = true := by decide +kernel
theorem yc154_43 : block (columnOK true (flip 154) yv57 ws angular154) 43 1 = true := by decide +kernel
theorem yc154_44 : block (columnOK true (flip 154) yv57 ws angular154) 44 1 = true := by decide +kernel
theorem yc154_45 : block (columnOK true (flip 154) yv57 ws angular154) 45 1 = true := by decide +kernel
theorem yc154_46 : block (columnOK true (flip 154) yv57 ws angular154) 46 1 = true := by decide +kernel
theorem yc154_47 : block (columnOK true (flip 154) yv57 ws angular154) 47 1 = true := by decide +kernel
theorem yc154_48 : block (columnOK true (flip 154) yv57 ws angular154) 48 1 = true := by decide +kernel
theorem yc154_49 : block (columnOK true (flip 154) yv57 ws angular154) 49 1 = true := by decide +kernel
theorem yc154_50 : block (columnOK true (flip 154) yv57 ws angular154) 50 1 = true := by decide +kernel
theorem yc154_51 : block (columnOK true (flip 154) yv57 ws angular154) 51 1 = true := by decide +kernel
theorem yc154_52 : block (columnOK true (flip 154) yv57 ws angular154) 52 1 = true := by decide +kernel
theorem yc154_53 : block (columnOK true (flip 154) yv57 ws angular154) 53 1 = true := by decide +kernel
theorem yc154_54 : block (columnOK true (flip 154) yv57 ws angular154) 54 1 = true := by decide +kernel
theorem yc154_55 : block (columnOK true (flip 154) yv57 ws angular154) 55 1 = true := by decide +kernel
theorem yc154_56 : block (columnOK true (flip 154) yv57 ws angular154) 56 1 = true := by decide +kernel
theorem yc154_57 : block (columnOK true (flip 154) yv57 ws angular154) 57 1 = true := by decide +kernel
theorem yc154_58 : block (columnOK true (flip 154) yv57 ws angular154) 58 1 = true := by decide +kernel
theorem yc154_59 : block (columnOK true (flip 154) yv57 ws angular154) 59 1 = true := by decide +kernel
theorem yc154_60 : block (columnOK true (flip 154) yv57 ws angular154) 60 1 = true := by decide +kernel
theorem yc154 : every (columnOK true (flip 154) yv57 ws angular154) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc154_0 yc154_1 rfl rfl) yc154_2 rfl rfl) yc154_3 rfl rfl) yc154_4 rfl rfl) yc154_5 rfl rfl) yc154_6 rfl rfl) yc154_7 rfl rfl) yc154_8 rfl rfl) yc154_9 rfl rfl) yc154_10 rfl rfl) yc154_11 rfl rfl) yc154_12 rfl rfl) yc154_13 rfl rfl) yc154_14 rfl rfl) yc154_15 rfl rfl) yc154_16 rfl rfl) yc154_17 rfl rfl) yc154_18 rfl rfl) yc154_19 rfl rfl) yc154_20 rfl rfl) yc154_21 rfl rfl) yc154_22 rfl rfl) yc154_23 rfl rfl) yc154_24 rfl rfl) yc154_25 rfl rfl) yc154_26 rfl rfl) yc154_27 rfl rfl) yc154_28 rfl rfl) yc154_29 rfl rfl) yc154_30 rfl rfl) yc154_31 rfl rfl) yc154_32 rfl rfl) yc154_33 rfl rfl) yc154_34 rfl rfl) yc154_35 rfl rfl) yc154_36 rfl rfl) yc154_37 rfl rfl) yc154_38 rfl rfl) yc154_39 rfl rfl) yc154_40 rfl rfl) yc154_41 rfl rfl) yc154_42 rfl rfl) yc154_43 rfl rfl) yc154_44 rfl rfl) yc154_45 rfl rfl) yc154_46 rfl rfl) yc154_47 rfl rfl) yc154_48 rfl rfl) yc154_49 rfl rfl) yc154_50 rfl rfl) yc154_51 rfl rfl) yc154_52 rfl rfl) yc154_53 rfl rfl) yc154_54 rfl rfl) yc154_55 rfl rfl) yc154_56 rfl rfl) yc154_57 rfl rfl) yc154_58 rfl rfl) yc154_59 rfl rfl) yc154_60 rfl rfl)
theorem yl154 : link 1026 true (flip 154) (read b57) yv57 ws angular154 = true :=
  linkFull yt57 yc154 (by decide +kernel)
theorem mid154 : intermediateOK angular154 = true := by decide +kernel
