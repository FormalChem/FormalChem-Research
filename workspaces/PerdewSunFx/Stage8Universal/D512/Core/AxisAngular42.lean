import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a42 : Data := yReal 42
def b42 : Data := yImag 42
theorem yr42_0 : block (angChecks 42 a42 b42) 0 34 = true := angBlock_to_block 42 a42 b42 0 34 (by decide +kernel)
theorem yr42_1 : block (angChecks 42 a42 b42) 34 34 = true := angBlock_to_block 42 a42 b42 34 34 (by decide +kernel)
theorem yr42_2 : block (angChecks 42 a42 b42) 68 34 = true := angBlock_to_block 42 a42 b42 68 34 (by decide +kernel)
theorem yr42_3 : block (angChecks 42 a42 b42) 102 34 = true := angBlock_to_block 42 a42 b42 102 34 (by decide +kernel)
theorem yr42_4 : block (angChecks 42 a42 b42) 136 34 = true := angBlock_to_block 42 a42 b42 136 34 (by decide +kernel)
theorem yr42_5 : block (angChecks 42 a42 b42) 170 34 = true := angBlock_to_block 42 a42 b42 170 34 (by decide +kernel)
theorem yr42_6 : block (angChecks 42 a42 b42) 204 34 = true := angBlock_to_block 42 a42 b42 204 34 (by decide +kernel)
theorem yr42_7 : block (angChecks 42 a42 b42) 238 34 = true := angBlock_to_block 42 a42 b42 238 34 (by decide +kernel)
theorem yr42_8 : block (angChecks 42 a42 b42) 272 34 = true := angBlock_to_block 42 a42 b42 272 34 (by decide +kernel)
theorem yr42_9 : block (angChecks 42 a42 b42) 306 34 = true := angBlock_to_block 42 a42 b42 306 34 (by decide +kernel)
theorem yr42_10 : block (angChecks 42 a42 b42) 340 34 = true := angBlock_to_block 42 a42 b42 340 34 (by decide +kernel)
theorem yr42_11 : block (angChecks 42 a42 b42) 374 34 = true := angBlock_to_block 42 a42 b42 374 34 (by decide +kernel)
theorem yr42_12 : block (angChecks 42 a42 b42) 408 34 = true := angBlock_to_block 42 a42 b42 408 34 (by decide +kernel)
theorem yr42_13 : block (angChecks 42 a42 b42) 442 34 = true := angBlock_to_block 42 a42 b42 442 34 (by decide +kernel)
theorem yr42_14 : block (angChecks 42 a42 b42) 476 34 = true := angBlock_to_block 42 a42 b42 476 34 (by decide +kernel)
theorem yr42_15 : block (angChecks 42 a42 b42) 510 34 = true := angBlock_to_block 42 a42 b42 510 34 (by decide +kernel)
theorem yr42_16 : block (angChecks 42 a42 b42) 544 34 = true := angBlock_to_block 42 a42 b42 544 34 (by decide +kernel)
theorem yr42_17 : block (angChecks 42 a42 b42) 578 34 = true := angBlock_to_block 42 a42 b42 578 34 (by decide +kernel)
theorem yr42_18 : block (angChecks 42 a42 b42) 612 34 = true := angBlock_to_block 42 a42 b42 612 34 (by decide +kernel)
theorem yr42_19 : block (angChecks 42 a42 b42) 646 34 = true := angBlock_to_block 42 a42 b42 646 34 (by decide +kernel)
theorem yr42_20 : block (angChecks 42 a42 b42) 680 34 = true := angBlock_to_block 42 a42 b42 680 34 (by decide +kernel)
theorem yr42_21 : block (angChecks 42 a42 b42) 714 34 = true := angBlock_to_block 42 a42 b42 714 34 (by decide +kernel)
theorem yr42_22 : block (angChecks 42 a42 b42) 748 34 = true := angBlock_to_block 42 a42 b42 748 34 (by decide +kernel)
theorem yr42_23 : block (angChecks 42 a42 b42) 782 34 = true := angBlock_to_block 42 a42 b42 782 34 (by decide +kernel)
theorem yr42_24 : block (angChecks 42 a42 b42) 816 34 = true := angBlock_to_block 42 a42 b42 816 34 (by decide +kernel)
theorem yr42_25 : block (angChecks 42 a42 b42) 850 34 = true := angBlock_to_block 42 a42 b42 850 34 (by decide +kernel)
theorem yr42_26 : block (angChecks 42 a42 b42) 884 34 = true := angBlock_to_block 42 a42 b42 884 34 (by decide +kernel)
theorem yr42_27 : block (angChecks 42 a42 b42) 918 34 = true := angBlock_to_block 42 a42 b42 918 34 (by decide +kernel)
theorem yr42_28 : block (angChecks 42 a42 b42) 952 34 = true := angBlock_to_block 42 a42 b42 952 34 (by decide +kernel)
theorem yr42_29 : block (angChecks 42 a42 b42) 986 34 = true := angBlock_to_block 42 a42 b42 986 34 (by decide +kernel)
theorem yr42_30 : block (angChecks 42 a42 b42) 1020 6 = true := angBlock_to_block 42 a42 b42 1020 6 (by decide +kernel)
theorem yr42 : angularOK (ycell 42) (read a42) (read b42) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr42_0 yr42_1 rfl rfl) yr42_2 rfl rfl) yr42_3 rfl rfl) yr42_4 rfl rfl) yr42_5 rfl rfl) yr42_6 rfl rfl) yr42_7 rfl rfl) yr42_8 rfl rfl) yr42_9 rfl rfl) yr42_10 rfl rfl) yr42_11 rfl rfl) yr42_12 rfl rfl) yr42_13 rfl rfl) yr42_14 rfl rfl) yr42_15 rfl rfl) yr42_16 rfl rfl) yr42_17 rfl rfl) yr42_18 rfl rfl) yr42_19 rfl rfl) yr42_20 rfl rfl) yr42_21 rfl rfl) yr42_22 rfl rfl) yr42_23 rfl rfl) yr42_24 rfl rfl) yr42_25 rfl rfl) yr42_26 rfl rfl) yr42_27 rfl rfl) yr42_28 rfl rfl) yr42_29 rfl rfl) yr42_30 rfl rfl) (by decide +kernel)

def yv42 : PackedRows := yPacked 42
theorem yt42_0 : block (taylorOK (read b42) yv42) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 0 65 (by decide +kernel)
theorem yt42_1 : block (taylorOK (read b42) yv42) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 65 65 (by decide +kernel)
theorem yt42_2 : block (taylorOK (read b42) yv42) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 130 65 (by decide +kernel)
theorem yt42_3 : block (taylorOK (read b42) yv42) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 195 65 (by decide +kernel)
theorem yt42_4 : block (taylorOK (read b42) yv42) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 260 65 (by decide +kernel)
theorem yt42_5 : block (taylorOK (read b42) yv42) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 325 65 (by decide +kernel)
theorem yt42_6 : block (taylorOK (read b42) yv42) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 390 65 (by decide +kernel)
theorem yt42_7 : block (taylorOK (read b42) yv42) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 455 65 (by decide +kernel)
theorem yt42_8 : block (taylorOK (read b42) yv42) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 520 65 (by decide +kernel)
theorem yt42_9 : block (taylorOK (read b42) yv42) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 585 65 (by decide +kernel)
theorem yt42_10 : block (taylorOK (read b42) yv42) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 650 65 (by decide +kernel)
theorem yt42_11 : block (taylorOK (read b42) yv42) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 715 65 (by decide +kernel)
theorem yt42_12 : block (taylorOK (read b42) yv42) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 780 65 (by decide +kernel)
theorem yt42_13 : block (taylorOK (read b42) yv42) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 845 65 (by decide +kernel)
theorem yt42_14 : block (taylorOK (read b42) yv42) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 910 65 (by decide +kernel)
theorem yt42_15 : block (taylorOK (read b42) yv42) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b42 yv42 975 51 (by decide +kernel)
theorem yt42 : every (taylorOK (read b42) yv42) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt42_0 yt42_1 rfl rfl) yt42_2 rfl rfl) yt42_3 rfl rfl) yt42_4 rfl rfl) yt42_5 rfl rfl) yt42_6 rfl rfl) yt42_7 rfl rfl) yt42_8 rfl rfl) yt42_9 rfl rfl) yt42_10 rfl rfl) yt42_11 rfl rfl) yt42_12 rfl rfl) yt42_13 rfl rfl) yt42_14 rfl rfl) yt42_15 rfl rfl)
theorem yc42_0 : block (columnOK true (flip 42) yv42 ws angular42) 0 1 = true := by decide +kernel
theorem yc42_1 : block (columnOK true (flip 42) yv42 ws angular42) 1 1 = true := by decide +kernel
theorem yc42_2 : block (columnOK true (flip 42) yv42 ws angular42) 2 1 = true := by decide +kernel
theorem yc42_3 : block (columnOK true (flip 42) yv42 ws angular42) 3 1 = true := by decide +kernel
theorem yc42_4 : block (columnOK true (flip 42) yv42 ws angular42) 4 1 = true := by decide +kernel
theorem yc42_5 : block (columnOK true (flip 42) yv42 ws angular42) 5 1 = true := by decide +kernel
theorem yc42_6 : block (columnOK true (flip 42) yv42 ws angular42) 6 1 = true := by decide +kernel
theorem yc42_7 : block (columnOK true (flip 42) yv42 ws angular42) 7 1 = true := by decide +kernel
theorem yc42_8 : block (columnOK true (flip 42) yv42 ws angular42) 8 1 = true := by decide +kernel
theorem yc42_9 : block (columnOK true (flip 42) yv42 ws angular42) 9 1 = true := by decide +kernel
theorem yc42_10 : block (columnOK true (flip 42) yv42 ws angular42) 10 1 = true := by decide +kernel
theorem yc42_11 : block (columnOK true (flip 42) yv42 ws angular42) 11 1 = true := by decide +kernel
theorem yc42_12 : block (columnOK true (flip 42) yv42 ws angular42) 12 1 = true := by decide +kernel
theorem yc42_13 : block (columnOK true (flip 42) yv42 ws angular42) 13 1 = true := by decide +kernel
theorem yc42_14 : block (columnOK true (flip 42) yv42 ws angular42) 14 1 = true := by decide +kernel
theorem yc42_15 : block (columnOK true (flip 42) yv42 ws angular42) 15 1 = true := by decide +kernel
theorem yc42_16 : block (columnOK true (flip 42) yv42 ws angular42) 16 1 = true := by decide +kernel
theorem yc42_17 : block (columnOK true (flip 42) yv42 ws angular42) 17 1 = true := by decide +kernel
theorem yc42_18 : block (columnOK true (flip 42) yv42 ws angular42) 18 1 = true := by decide +kernel
theorem yc42_19 : block (columnOK true (flip 42) yv42 ws angular42) 19 1 = true := by decide +kernel
theorem yc42_20 : block (columnOK true (flip 42) yv42 ws angular42) 20 1 = true := by decide +kernel
theorem yc42_21 : block (columnOK true (flip 42) yv42 ws angular42) 21 1 = true := by decide +kernel
theorem yc42_22 : block (columnOK true (flip 42) yv42 ws angular42) 22 1 = true := by decide +kernel
theorem yc42_23 : block (columnOK true (flip 42) yv42 ws angular42) 23 1 = true := by decide +kernel
theorem yc42_24 : block (columnOK true (flip 42) yv42 ws angular42) 24 1 = true := by decide +kernel
theorem yc42_25 : block (columnOK true (flip 42) yv42 ws angular42) 25 1 = true := by decide +kernel
theorem yc42_26 : block (columnOK true (flip 42) yv42 ws angular42) 26 1 = true := by decide +kernel
theorem yc42_27 : block (columnOK true (flip 42) yv42 ws angular42) 27 1 = true := by decide +kernel
theorem yc42_28 : block (columnOK true (flip 42) yv42 ws angular42) 28 1 = true := by decide +kernel
theorem yc42_29 : block (columnOK true (flip 42) yv42 ws angular42) 29 1 = true := by decide +kernel
theorem yc42_30 : block (columnOK true (flip 42) yv42 ws angular42) 30 1 = true := by decide +kernel
theorem yc42_31 : block (columnOK true (flip 42) yv42 ws angular42) 31 1 = true := by decide +kernel
theorem yc42_32 : block (columnOK true (flip 42) yv42 ws angular42) 32 1 = true := by decide +kernel
theorem yc42_33 : block (columnOK true (flip 42) yv42 ws angular42) 33 1 = true := by decide +kernel
theorem yc42_34 : block (columnOK true (flip 42) yv42 ws angular42) 34 1 = true := by decide +kernel
theorem yc42_35 : block (columnOK true (flip 42) yv42 ws angular42) 35 1 = true := by decide +kernel
theorem yc42_36 : block (columnOK true (flip 42) yv42 ws angular42) 36 1 = true := by decide +kernel
theorem yc42_37 : block (columnOK true (flip 42) yv42 ws angular42) 37 1 = true := by decide +kernel
theorem yc42_38 : block (columnOK true (flip 42) yv42 ws angular42) 38 1 = true := by decide +kernel
theorem yc42_39 : block (columnOK true (flip 42) yv42 ws angular42) 39 1 = true := by decide +kernel
theorem yc42_40 : block (columnOK true (flip 42) yv42 ws angular42) 40 1 = true := by decide +kernel
theorem yc42_41 : block (columnOK true (flip 42) yv42 ws angular42) 41 1 = true := by decide +kernel
theorem yc42_42 : block (columnOK true (flip 42) yv42 ws angular42) 42 1 = true := by decide +kernel
theorem yc42_43 : block (columnOK true (flip 42) yv42 ws angular42) 43 1 = true := by decide +kernel
theorem yc42_44 : block (columnOK true (flip 42) yv42 ws angular42) 44 1 = true := by decide +kernel
theorem yc42_45 : block (columnOK true (flip 42) yv42 ws angular42) 45 1 = true := by decide +kernel
theorem yc42_46 : block (columnOK true (flip 42) yv42 ws angular42) 46 1 = true := by decide +kernel
theorem yc42_47 : block (columnOK true (flip 42) yv42 ws angular42) 47 1 = true := by decide +kernel
theorem yc42_48 : block (columnOK true (flip 42) yv42 ws angular42) 48 1 = true := by decide +kernel
theorem yc42_49 : block (columnOK true (flip 42) yv42 ws angular42) 49 1 = true := by decide +kernel
theorem yc42_50 : block (columnOK true (flip 42) yv42 ws angular42) 50 1 = true := by decide +kernel
theorem yc42_51 : block (columnOK true (flip 42) yv42 ws angular42) 51 1 = true := by decide +kernel
theorem yc42_52 : block (columnOK true (flip 42) yv42 ws angular42) 52 1 = true := by decide +kernel
theorem yc42_53 : block (columnOK true (flip 42) yv42 ws angular42) 53 1 = true := by decide +kernel
theorem yc42_54 : block (columnOK true (flip 42) yv42 ws angular42) 54 1 = true := by decide +kernel
theorem yc42_55 : block (columnOK true (flip 42) yv42 ws angular42) 55 1 = true := by decide +kernel
theorem yc42_56 : block (columnOK true (flip 42) yv42 ws angular42) 56 1 = true := by decide +kernel
theorem yc42_57 : block (columnOK true (flip 42) yv42 ws angular42) 57 1 = true := by decide +kernel
theorem yc42_58 : block (columnOK true (flip 42) yv42 ws angular42) 58 1 = true := by decide +kernel
theorem yc42_59 : block (columnOK true (flip 42) yv42 ws angular42) 59 1 = true := by decide +kernel
theorem yc42_60 : block (columnOK true (flip 42) yv42 ws angular42) 60 1 = true := by decide +kernel
theorem yc42 : every (columnOK true (flip 42) yv42 ws angular42) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc42_0 yc42_1 rfl rfl) yc42_2 rfl rfl) yc42_3 rfl rfl) yc42_4 rfl rfl) yc42_5 rfl rfl) yc42_6 rfl rfl) yc42_7 rfl rfl) yc42_8 rfl rfl) yc42_9 rfl rfl) yc42_10 rfl rfl) yc42_11 rfl rfl) yc42_12 rfl rfl) yc42_13 rfl rfl) yc42_14 rfl rfl) yc42_15 rfl rfl) yc42_16 rfl rfl) yc42_17 rfl rfl) yc42_18 rfl rfl) yc42_19 rfl rfl) yc42_20 rfl rfl) yc42_21 rfl rfl) yc42_22 rfl rfl) yc42_23 rfl rfl) yc42_24 rfl rfl) yc42_25 rfl rfl) yc42_26 rfl rfl) yc42_27 rfl rfl) yc42_28 rfl rfl) yc42_29 rfl rfl) yc42_30 rfl rfl) yc42_31 rfl rfl) yc42_32 rfl rfl) yc42_33 rfl rfl) yc42_34 rfl rfl) yc42_35 rfl rfl) yc42_36 rfl rfl) yc42_37 rfl rfl) yc42_38 rfl rfl) yc42_39 rfl rfl) yc42_40 rfl rfl) yc42_41 rfl rfl) yc42_42 rfl rfl) yc42_43 rfl rfl) yc42_44 rfl rfl) yc42_45 rfl rfl) yc42_46 rfl rfl) yc42_47 rfl rfl) yc42_48 rfl rfl) yc42_49 rfl rfl) yc42_50 rfl rfl) yc42_51 rfl rfl) yc42_52 rfl rfl) yc42_53 rfl rfl) yc42_54 rfl rfl) yc42_55 rfl rfl) yc42_56 rfl rfl) yc42_57 rfl rfl) yc42_58 rfl rfl) yc42_59 rfl rfl) yc42_60 rfl rfl)
theorem yl42 : link 1026 true (flip 42) (read b42) yv42 ws angular42 = true :=
  linkFull yt42 yc42 (by decide +kernel)
theorem mid42 : intermediateOK angular42 = true := by decide +kernel
theorem yc139_0 : block (columnOK true (flip 139) yv42 ws angular139) 0 1 = true := by decide +kernel
theorem yc139_1 : block (columnOK true (flip 139) yv42 ws angular139) 1 1 = true := by decide +kernel
theorem yc139_2 : block (columnOK true (flip 139) yv42 ws angular139) 2 1 = true := by decide +kernel
theorem yc139_3 : block (columnOK true (flip 139) yv42 ws angular139) 3 1 = true := by decide +kernel
theorem yc139_4 : block (columnOK true (flip 139) yv42 ws angular139) 4 1 = true := by decide +kernel
theorem yc139_5 : block (columnOK true (flip 139) yv42 ws angular139) 5 1 = true := by decide +kernel
theorem yc139_6 : block (columnOK true (flip 139) yv42 ws angular139) 6 1 = true := by decide +kernel
theorem yc139_7 : block (columnOK true (flip 139) yv42 ws angular139) 7 1 = true := by decide +kernel
theorem yc139_8 : block (columnOK true (flip 139) yv42 ws angular139) 8 1 = true := by decide +kernel
theorem yc139_9 : block (columnOK true (flip 139) yv42 ws angular139) 9 1 = true := by decide +kernel
theorem yc139_10 : block (columnOK true (flip 139) yv42 ws angular139) 10 1 = true := by decide +kernel
theorem yc139_11 : block (columnOK true (flip 139) yv42 ws angular139) 11 1 = true := by decide +kernel
theorem yc139_12 : block (columnOK true (flip 139) yv42 ws angular139) 12 1 = true := by decide +kernel
theorem yc139_13 : block (columnOK true (flip 139) yv42 ws angular139) 13 1 = true := by decide +kernel
theorem yc139_14 : block (columnOK true (flip 139) yv42 ws angular139) 14 1 = true := by decide +kernel
theorem yc139_15 : block (columnOK true (flip 139) yv42 ws angular139) 15 1 = true := by decide +kernel
theorem yc139_16 : block (columnOK true (flip 139) yv42 ws angular139) 16 1 = true := by decide +kernel
theorem yc139_17 : block (columnOK true (flip 139) yv42 ws angular139) 17 1 = true := by decide +kernel
theorem yc139_18 : block (columnOK true (flip 139) yv42 ws angular139) 18 1 = true := by decide +kernel
theorem yc139_19 : block (columnOK true (flip 139) yv42 ws angular139) 19 1 = true := by decide +kernel
theorem yc139_20 : block (columnOK true (flip 139) yv42 ws angular139) 20 1 = true := by decide +kernel
theorem yc139_21 : block (columnOK true (flip 139) yv42 ws angular139) 21 1 = true := by decide +kernel
theorem yc139_22 : block (columnOK true (flip 139) yv42 ws angular139) 22 1 = true := by decide +kernel
theorem yc139_23 : block (columnOK true (flip 139) yv42 ws angular139) 23 1 = true := by decide +kernel
theorem yc139_24 : block (columnOK true (flip 139) yv42 ws angular139) 24 1 = true := by decide +kernel
theorem yc139_25 : block (columnOK true (flip 139) yv42 ws angular139) 25 1 = true := by decide +kernel
theorem yc139_26 : block (columnOK true (flip 139) yv42 ws angular139) 26 1 = true := by decide +kernel
theorem yc139_27 : block (columnOK true (flip 139) yv42 ws angular139) 27 1 = true := by decide +kernel
theorem yc139_28 : block (columnOK true (flip 139) yv42 ws angular139) 28 1 = true := by decide +kernel
theorem yc139_29 : block (columnOK true (flip 139) yv42 ws angular139) 29 1 = true := by decide +kernel
theorem yc139_30 : block (columnOK true (flip 139) yv42 ws angular139) 30 1 = true := by decide +kernel
theorem yc139_31 : block (columnOK true (flip 139) yv42 ws angular139) 31 1 = true := by decide +kernel
theorem yc139_32 : block (columnOK true (flip 139) yv42 ws angular139) 32 1 = true := by decide +kernel
theorem yc139_33 : block (columnOK true (flip 139) yv42 ws angular139) 33 1 = true := by decide +kernel
theorem yc139_34 : block (columnOK true (flip 139) yv42 ws angular139) 34 1 = true := by decide +kernel
theorem yc139_35 : block (columnOK true (flip 139) yv42 ws angular139) 35 1 = true := by decide +kernel
theorem yc139_36 : block (columnOK true (flip 139) yv42 ws angular139) 36 1 = true := by decide +kernel
theorem yc139_37 : block (columnOK true (flip 139) yv42 ws angular139) 37 1 = true := by decide +kernel
theorem yc139_38 : block (columnOK true (flip 139) yv42 ws angular139) 38 1 = true := by decide +kernel
theorem yc139_39 : block (columnOK true (flip 139) yv42 ws angular139) 39 1 = true := by decide +kernel
theorem yc139_40 : block (columnOK true (flip 139) yv42 ws angular139) 40 1 = true := by decide +kernel
theorem yc139_41 : block (columnOK true (flip 139) yv42 ws angular139) 41 1 = true := by decide +kernel
theorem yc139_42 : block (columnOK true (flip 139) yv42 ws angular139) 42 1 = true := by decide +kernel
theorem yc139_43 : block (columnOK true (flip 139) yv42 ws angular139) 43 1 = true := by decide +kernel
theorem yc139_44 : block (columnOK true (flip 139) yv42 ws angular139) 44 1 = true := by decide +kernel
theorem yc139_45 : block (columnOK true (flip 139) yv42 ws angular139) 45 1 = true := by decide +kernel
theorem yc139_46 : block (columnOK true (flip 139) yv42 ws angular139) 46 1 = true := by decide +kernel
theorem yc139_47 : block (columnOK true (flip 139) yv42 ws angular139) 47 1 = true := by decide +kernel
theorem yc139_48 : block (columnOK true (flip 139) yv42 ws angular139) 48 1 = true := by decide +kernel
theorem yc139_49 : block (columnOK true (flip 139) yv42 ws angular139) 49 1 = true := by decide +kernel
theorem yc139_50 : block (columnOK true (flip 139) yv42 ws angular139) 50 1 = true := by decide +kernel
theorem yc139_51 : block (columnOK true (flip 139) yv42 ws angular139) 51 1 = true := by decide +kernel
theorem yc139_52 : block (columnOK true (flip 139) yv42 ws angular139) 52 1 = true := by decide +kernel
theorem yc139_53 : block (columnOK true (flip 139) yv42 ws angular139) 53 1 = true := by decide +kernel
theorem yc139_54 : block (columnOK true (flip 139) yv42 ws angular139) 54 1 = true := by decide +kernel
theorem yc139_55 : block (columnOK true (flip 139) yv42 ws angular139) 55 1 = true := by decide +kernel
theorem yc139_56 : block (columnOK true (flip 139) yv42 ws angular139) 56 1 = true := by decide +kernel
theorem yc139_57 : block (columnOK true (flip 139) yv42 ws angular139) 57 1 = true := by decide +kernel
theorem yc139_58 : block (columnOK true (flip 139) yv42 ws angular139) 58 1 = true := by decide +kernel
theorem yc139_59 : block (columnOK true (flip 139) yv42 ws angular139) 59 1 = true := by decide +kernel
theorem yc139_60 : block (columnOK true (flip 139) yv42 ws angular139) 60 1 = true := by decide +kernel
theorem yc139 : every (columnOK true (flip 139) yv42 ws angular139) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc139_0 yc139_1 rfl rfl) yc139_2 rfl rfl) yc139_3 rfl rfl) yc139_4 rfl rfl) yc139_5 rfl rfl) yc139_6 rfl rfl) yc139_7 rfl rfl) yc139_8 rfl rfl) yc139_9 rfl rfl) yc139_10 rfl rfl) yc139_11 rfl rfl) yc139_12 rfl rfl) yc139_13 rfl rfl) yc139_14 rfl rfl) yc139_15 rfl rfl) yc139_16 rfl rfl) yc139_17 rfl rfl) yc139_18 rfl rfl) yc139_19 rfl rfl) yc139_20 rfl rfl) yc139_21 rfl rfl) yc139_22 rfl rfl) yc139_23 rfl rfl) yc139_24 rfl rfl) yc139_25 rfl rfl) yc139_26 rfl rfl) yc139_27 rfl rfl) yc139_28 rfl rfl) yc139_29 rfl rfl) yc139_30 rfl rfl) yc139_31 rfl rfl) yc139_32 rfl rfl) yc139_33 rfl rfl) yc139_34 rfl rfl) yc139_35 rfl rfl) yc139_36 rfl rfl) yc139_37 rfl rfl) yc139_38 rfl rfl) yc139_39 rfl rfl) yc139_40 rfl rfl) yc139_41 rfl rfl) yc139_42 rfl rfl) yc139_43 rfl rfl) yc139_44 rfl rfl) yc139_45 rfl rfl) yc139_46 rfl rfl) yc139_47 rfl rfl) yc139_48 rfl rfl) yc139_49 rfl rfl) yc139_50 rfl rfl) yc139_51 rfl rfl) yc139_52 rfl rfl) yc139_53 rfl rfl) yc139_54 rfl rfl) yc139_55 rfl rfl) yc139_56 rfl rfl) yc139_57 rfl rfl) yc139_58 rfl rfl) yc139_59 rfl rfl) yc139_60 rfl rfl)
theorem yl139 : link 1026 true (flip 139) (read b42) yv42 ws angular139 = true :=
  linkFull yt42 yc139 (by decide +kernel)
theorem mid139 : intermediateOK angular139 = true := by decide +kernel
