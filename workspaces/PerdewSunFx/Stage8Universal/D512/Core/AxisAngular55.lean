import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a55 : Data := yReal 55
def b55 : Data := yImag 55
theorem yr55_0 : block (angChecks 55 a55 b55) 0 34 = true := angBlock_to_block 55 a55 b55 0 34 (by decide +kernel)
theorem yr55_1 : block (angChecks 55 a55 b55) 34 34 = true := angBlock_to_block 55 a55 b55 34 34 (by decide +kernel)
theorem yr55_2 : block (angChecks 55 a55 b55) 68 34 = true := angBlock_to_block 55 a55 b55 68 34 (by decide +kernel)
theorem yr55_3 : block (angChecks 55 a55 b55) 102 34 = true := angBlock_to_block 55 a55 b55 102 34 (by decide +kernel)
theorem yr55_4 : block (angChecks 55 a55 b55) 136 34 = true := angBlock_to_block 55 a55 b55 136 34 (by decide +kernel)
theorem yr55_5 : block (angChecks 55 a55 b55) 170 34 = true := angBlock_to_block 55 a55 b55 170 34 (by decide +kernel)
theorem yr55_6 : block (angChecks 55 a55 b55) 204 34 = true := angBlock_to_block 55 a55 b55 204 34 (by decide +kernel)
theorem yr55_7 : block (angChecks 55 a55 b55) 238 34 = true := angBlock_to_block 55 a55 b55 238 34 (by decide +kernel)
theorem yr55_8 : block (angChecks 55 a55 b55) 272 34 = true := angBlock_to_block 55 a55 b55 272 34 (by decide +kernel)
theorem yr55_9 : block (angChecks 55 a55 b55) 306 34 = true := angBlock_to_block 55 a55 b55 306 34 (by decide +kernel)
theorem yr55_10 : block (angChecks 55 a55 b55) 340 34 = true := angBlock_to_block 55 a55 b55 340 34 (by decide +kernel)
theorem yr55_11 : block (angChecks 55 a55 b55) 374 34 = true := angBlock_to_block 55 a55 b55 374 34 (by decide +kernel)
theorem yr55_12 : block (angChecks 55 a55 b55) 408 34 = true := angBlock_to_block 55 a55 b55 408 34 (by decide +kernel)
theorem yr55_13 : block (angChecks 55 a55 b55) 442 34 = true := angBlock_to_block 55 a55 b55 442 34 (by decide +kernel)
theorem yr55_14 : block (angChecks 55 a55 b55) 476 34 = true := angBlock_to_block 55 a55 b55 476 34 (by decide +kernel)
theorem yr55_15 : block (angChecks 55 a55 b55) 510 34 = true := angBlock_to_block 55 a55 b55 510 34 (by decide +kernel)
theorem yr55_16 : block (angChecks 55 a55 b55) 544 34 = true := angBlock_to_block 55 a55 b55 544 34 (by decide +kernel)
theorem yr55_17 : block (angChecks 55 a55 b55) 578 34 = true := angBlock_to_block 55 a55 b55 578 34 (by decide +kernel)
theorem yr55_18 : block (angChecks 55 a55 b55) 612 34 = true := angBlock_to_block 55 a55 b55 612 34 (by decide +kernel)
theorem yr55_19 : block (angChecks 55 a55 b55) 646 34 = true := angBlock_to_block 55 a55 b55 646 34 (by decide +kernel)
theorem yr55_20 : block (angChecks 55 a55 b55) 680 34 = true := angBlock_to_block 55 a55 b55 680 34 (by decide +kernel)
theorem yr55_21 : block (angChecks 55 a55 b55) 714 34 = true := angBlock_to_block 55 a55 b55 714 34 (by decide +kernel)
theorem yr55_22 : block (angChecks 55 a55 b55) 748 34 = true := angBlock_to_block 55 a55 b55 748 34 (by decide +kernel)
theorem yr55_23 : block (angChecks 55 a55 b55) 782 34 = true := angBlock_to_block 55 a55 b55 782 34 (by decide +kernel)
theorem yr55_24 : block (angChecks 55 a55 b55) 816 34 = true := angBlock_to_block 55 a55 b55 816 34 (by decide +kernel)
theorem yr55_25 : block (angChecks 55 a55 b55) 850 34 = true := angBlock_to_block 55 a55 b55 850 34 (by decide +kernel)
theorem yr55_26 : block (angChecks 55 a55 b55) 884 34 = true := angBlock_to_block 55 a55 b55 884 34 (by decide +kernel)
theorem yr55_27 : block (angChecks 55 a55 b55) 918 34 = true := angBlock_to_block 55 a55 b55 918 34 (by decide +kernel)
theorem yr55_28 : block (angChecks 55 a55 b55) 952 34 = true := angBlock_to_block 55 a55 b55 952 34 (by decide +kernel)
theorem yr55_29 : block (angChecks 55 a55 b55) 986 34 = true := angBlock_to_block 55 a55 b55 986 34 (by decide +kernel)
theorem yr55_30 : block (angChecks 55 a55 b55) 1020 6 = true := angBlock_to_block 55 a55 b55 1020 6 (by decide +kernel)
theorem yr55 : angularOK (ycell 55) (read a55) (read b55) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr55_0 yr55_1 rfl rfl) yr55_2 rfl rfl) yr55_3 rfl rfl) yr55_4 rfl rfl) yr55_5 rfl rfl) yr55_6 rfl rfl) yr55_7 rfl rfl) yr55_8 rfl rfl) yr55_9 rfl rfl) yr55_10 rfl rfl) yr55_11 rfl rfl) yr55_12 rfl rfl) yr55_13 rfl rfl) yr55_14 rfl rfl) yr55_15 rfl rfl) yr55_16 rfl rfl) yr55_17 rfl rfl) yr55_18 rfl rfl) yr55_19 rfl rfl) yr55_20 rfl rfl) yr55_21 rfl rfl) yr55_22 rfl rfl) yr55_23 rfl rfl) yr55_24 rfl rfl) yr55_25 rfl rfl) yr55_26 rfl rfl) yr55_27 rfl rfl) yr55_28 rfl rfl) yr55_29 rfl rfl) yr55_30 rfl rfl) (by decide +kernel)

def yv55 : PackedRows := yPacked 55
theorem yt55_0 : block (taylorOK (read b55) yv55) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 0 65 (by decide +kernel)
theorem yt55_1 : block (taylorOK (read b55) yv55) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 65 65 (by decide +kernel)
theorem yt55_2 : block (taylorOK (read b55) yv55) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 130 65 (by decide +kernel)
theorem yt55_3 : block (taylorOK (read b55) yv55) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 195 65 (by decide +kernel)
theorem yt55_4 : block (taylorOK (read b55) yv55) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 260 65 (by decide +kernel)
theorem yt55_5 : block (taylorOK (read b55) yv55) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 325 65 (by decide +kernel)
theorem yt55_6 : block (taylorOK (read b55) yv55) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 390 65 (by decide +kernel)
theorem yt55_7 : block (taylorOK (read b55) yv55) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 455 65 (by decide +kernel)
theorem yt55_8 : block (taylorOK (read b55) yv55) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 520 65 (by decide +kernel)
theorem yt55_9 : block (taylorOK (read b55) yv55) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 585 65 (by decide +kernel)
theorem yt55_10 : block (taylorOK (read b55) yv55) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 650 65 (by decide +kernel)
theorem yt55_11 : block (taylorOK (read b55) yv55) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 715 65 (by decide +kernel)
theorem yt55_12 : block (taylorOK (read b55) yv55) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 780 65 (by decide +kernel)
theorem yt55_13 : block (taylorOK (read b55) yv55) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 845 65 (by decide +kernel)
theorem yt55_14 : block (taylorOK (read b55) yv55) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 910 65 (by decide +kernel)
theorem yt55_15 : block (taylorOK (read b55) yv55) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b55 yv55 975 51 (by decide +kernel)
theorem yt55 : every (taylorOK (read b55) yv55) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt55_0 yt55_1 rfl rfl) yt55_2 rfl rfl) yt55_3 rfl rfl) yt55_4 rfl rfl) yt55_5 rfl rfl) yt55_6 rfl rfl) yt55_7 rfl rfl) yt55_8 rfl rfl) yt55_9 rfl rfl) yt55_10 rfl rfl) yt55_11 rfl rfl) yt55_12 rfl rfl) yt55_13 rfl rfl) yt55_14 rfl rfl) yt55_15 rfl rfl)
theorem yc55_0 : block (columnOK true (flip 55) yv55 ws angular55) 0 1 = true := by decide +kernel
theorem yc55_1 : block (columnOK true (flip 55) yv55 ws angular55) 1 1 = true := by decide +kernel
theorem yc55_2 : block (columnOK true (flip 55) yv55 ws angular55) 2 1 = true := by decide +kernel
theorem yc55_3 : block (columnOK true (flip 55) yv55 ws angular55) 3 1 = true := by decide +kernel
theorem yc55_4 : block (columnOK true (flip 55) yv55 ws angular55) 4 1 = true := by decide +kernel
theorem yc55_5 : block (columnOK true (flip 55) yv55 ws angular55) 5 1 = true := by decide +kernel
theorem yc55_6 : block (columnOK true (flip 55) yv55 ws angular55) 6 1 = true := by decide +kernel
theorem yc55_7 : block (columnOK true (flip 55) yv55 ws angular55) 7 1 = true := by decide +kernel
theorem yc55_8 : block (columnOK true (flip 55) yv55 ws angular55) 8 1 = true := by decide +kernel
theorem yc55_9 : block (columnOK true (flip 55) yv55 ws angular55) 9 1 = true := by decide +kernel
theorem yc55_10 : block (columnOK true (flip 55) yv55 ws angular55) 10 1 = true := by decide +kernel
theorem yc55_11 : block (columnOK true (flip 55) yv55 ws angular55) 11 1 = true := by decide +kernel
theorem yc55_12 : block (columnOK true (flip 55) yv55 ws angular55) 12 1 = true := by decide +kernel
theorem yc55_13 : block (columnOK true (flip 55) yv55 ws angular55) 13 1 = true := by decide +kernel
theorem yc55_14 : block (columnOK true (flip 55) yv55 ws angular55) 14 1 = true := by decide +kernel
theorem yc55_15 : block (columnOK true (flip 55) yv55 ws angular55) 15 1 = true := by decide +kernel
theorem yc55_16 : block (columnOK true (flip 55) yv55 ws angular55) 16 1 = true := by decide +kernel
theorem yc55_17 : block (columnOK true (flip 55) yv55 ws angular55) 17 1 = true := by decide +kernel
theorem yc55_18 : block (columnOK true (flip 55) yv55 ws angular55) 18 1 = true := by decide +kernel
theorem yc55_19 : block (columnOK true (flip 55) yv55 ws angular55) 19 1 = true := by decide +kernel
theorem yc55_20 : block (columnOK true (flip 55) yv55 ws angular55) 20 1 = true := by decide +kernel
theorem yc55_21 : block (columnOK true (flip 55) yv55 ws angular55) 21 1 = true := by decide +kernel
theorem yc55_22 : block (columnOK true (flip 55) yv55 ws angular55) 22 1 = true := by decide +kernel
theorem yc55_23 : block (columnOK true (flip 55) yv55 ws angular55) 23 1 = true := by decide +kernel
theorem yc55_24 : block (columnOK true (flip 55) yv55 ws angular55) 24 1 = true := by decide +kernel
theorem yc55_25 : block (columnOK true (flip 55) yv55 ws angular55) 25 1 = true := by decide +kernel
theorem yc55_26 : block (columnOK true (flip 55) yv55 ws angular55) 26 1 = true := by decide +kernel
theorem yc55_27 : block (columnOK true (flip 55) yv55 ws angular55) 27 1 = true := by decide +kernel
theorem yc55_28 : block (columnOK true (flip 55) yv55 ws angular55) 28 1 = true := by decide +kernel
theorem yc55_29 : block (columnOK true (flip 55) yv55 ws angular55) 29 1 = true := by decide +kernel
theorem yc55_30 : block (columnOK true (flip 55) yv55 ws angular55) 30 1 = true := by decide +kernel
theorem yc55_31 : block (columnOK true (flip 55) yv55 ws angular55) 31 1 = true := by decide +kernel
theorem yc55_32 : block (columnOK true (flip 55) yv55 ws angular55) 32 1 = true := by decide +kernel
theorem yc55_33 : block (columnOK true (flip 55) yv55 ws angular55) 33 1 = true := by decide +kernel
theorem yc55_34 : block (columnOK true (flip 55) yv55 ws angular55) 34 1 = true := by decide +kernel
theorem yc55_35 : block (columnOK true (flip 55) yv55 ws angular55) 35 1 = true := by decide +kernel
theorem yc55_36 : block (columnOK true (flip 55) yv55 ws angular55) 36 1 = true := by decide +kernel
theorem yc55_37 : block (columnOK true (flip 55) yv55 ws angular55) 37 1 = true := by decide +kernel
theorem yc55_38 : block (columnOK true (flip 55) yv55 ws angular55) 38 1 = true := by decide +kernel
theorem yc55_39 : block (columnOK true (flip 55) yv55 ws angular55) 39 1 = true := by decide +kernel
theorem yc55_40 : block (columnOK true (flip 55) yv55 ws angular55) 40 1 = true := by decide +kernel
theorem yc55_41 : block (columnOK true (flip 55) yv55 ws angular55) 41 1 = true := by decide +kernel
theorem yc55_42 : block (columnOK true (flip 55) yv55 ws angular55) 42 1 = true := by decide +kernel
theorem yc55_43 : block (columnOK true (flip 55) yv55 ws angular55) 43 1 = true := by decide +kernel
theorem yc55_44 : block (columnOK true (flip 55) yv55 ws angular55) 44 1 = true := by decide +kernel
theorem yc55_45 : block (columnOK true (flip 55) yv55 ws angular55) 45 1 = true := by decide +kernel
theorem yc55_46 : block (columnOK true (flip 55) yv55 ws angular55) 46 1 = true := by decide +kernel
theorem yc55_47 : block (columnOK true (flip 55) yv55 ws angular55) 47 1 = true := by decide +kernel
theorem yc55_48 : block (columnOK true (flip 55) yv55 ws angular55) 48 1 = true := by decide +kernel
theorem yc55_49 : block (columnOK true (flip 55) yv55 ws angular55) 49 1 = true := by decide +kernel
theorem yc55_50 : block (columnOK true (flip 55) yv55 ws angular55) 50 1 = true := by decide +kernel
theorem yc55_51 : block (columnOK true (flip 55) yv55 ws angular55) 51 1 = true := by decide +kernel
theorem yc55_52 : block (columnOK true (flip 55) yv55 ws angular55) 52 1 = true := by decide +kernel
theorem yc55_53 : block (columnOK true (flip 55) yv55 ws angular55) 53 1 = true := by decide +kernel
theorem yc55_54 : block (columnOK true (flip 55) yv55 ws angular55) 54 1 = true := by decide +kernel
theorem yc55_55 : block (columnOK true (flip 55) yv55 ws angular55) 55 1 = true := by decide +kernel
theorem yc55_56 : block (columnOK true (flip 55) yv55 ws angular55) 56 1 = true := by decide +kernel
theorem yc55_57 : block (columnOK true (flip 55) yv55 ws angular55) 57 1 = true := by decide +kernel
theorem yc55_58 : block (columnOK true (flip 55) yv55 ws angular55) 58 1 = true := by decide +kernel
theorem yc55_59 : block (columnOK true (flip 55) yv55 ws angular55) 59 1 = true := by decide +kernel
theorem yc55_60 : block (columnOK true (flip 55) yv55 ws angular55) 60 1 = true := by decide +kernel
theorem yc55 : every (columnOK true (flip 55) yv55 ws angular55) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc55_0 yc55_1 rfl rfl) yc55_2 rfl rfl) yc55_3 rfl rfl) yc55_4 rfl rfl) yc55_5 rfl rfl) yc55_6 rfl rfl) yc55_7 rfl rfl) yc55_8 rfl rfl) yc55_9 rfl rfl) yc55_10 rfl rfl) yc55_11 rfl rfl) yc55_12 rfl rfl) yc55_13 rfl rfl) yc55_14 rfl rfl) yc55_15 rfl rfl) yc55_16 rfl rfl) yc55_17 rfl rfl) yc55_18 rfl rfl) yc55_19 rfl rfl) yc55_20 rfl rfl) yc55_21 rfl rfl) yc55_22 rfl rfl) yc55_23 rfl rfl) yc55_24 rfl rfl) yc55_25 rfl rfl) yc55_26 rfl rfl) yc55_27 rfl rfl) yc55_28 rfl rfl) yc55_29 rfl rfl) yc55_30 rfl rfl) yc55_31 rfl rfl) yc55_32 rfl rfl) yc55_33 rfl rfl) yc55_34 rfl rfl) yc55_35 rfl rfl) yc55_36 rfl rfl) yc55_37 rfl rfl) yc55_38 rfl rfl) yc55_39 rfl rfl) yc55_40 rfl rfl) yc55_41 rfl rfl) yc55_42 rfl rfl) yc55_43 rfl rfl) yc55_44 rfl rfl) yc55_45 rfl rfl) yc55_46 rfl rfl) yc55_47 rfl rfl) yc55_48 rfl rfl) yc55_49 rfl rfl) yc55_50 rfl rfl) yc55_51 rfl rfl) yc55_52 rfl rfl) yc55_53 rfl rfl) yc55_54 rfl rfl) yc55_55 rfl rfl) yc55_56 rfl rfl) yc55_57 rfl rfl) yc55_58 rfl rfl) yc55_59 rfl rfl) yc55_60 rfl rfl)
theorem yl55 : link 1026 true (flip 55) (read b55) yv55 ws angular55 = true :=
  linkFull yt55 yc55 (by decide +kernel)
theorem mid55 : intermediateOK angular55 = true := by decide +kernel
theorem yc152_0 : block (columnOK true (flip 152) yv55 ws angular152) 0 1 = true := by decide +kernel
theorem yc152_1 : block (columnOK true (flip 152) yv55 ws angular152) 1 1 = true := by decide +kernel
theorem yc152_2 : block (columnOK true (flip 152) yv55 ws angular152) 2 1 = true := by decide +kernel
theorem yc152_3 : block (columnOK true (flip 152) yv55 ws angular152) 3 1 = true := by decide +kernel
theorem yc152_4 : block (columnOK true (flip 152) yv55 ws angular152) 4 1 = true := by decide +kernel
theorem yc152_5 : block (columnOK true (flip 152) yv55 ws angular152) 5 1 = true := by decide +kernel
theorem yc152_6 : block (columnOK true (flip 152) yv55 ws angular152) 6 1 = true := by decide +kernel
theorem yc152_7 : block (columnOK true (flip 152) yv55 ws angular152) 7 1 = true := by decide +kernel
theorem yc152_8 : block (columnOK true (flip 152) yv55 ws angular152) 8 1 = true := by decide +kernel
theorem yc152_9 : block (columnOK true (flip 152) yv55 ws angular152) 9 1 = true := by decide +kernel
theorem yc152_10 : block (columnOK true (flip 152) yv55 ws angular152) 10 1 = true := by decide +kernel
theorem yc152_11 : block (columnOK true (flip 152) yv55 ws angular152) 11 1 = true := by decide +kernel
theorem yc152_12 : block (columnOK true (flip 152) yv55 ws angular152) 12 1 = true := by decide +kernel
theorem yc152_13 : block (columnOK true (flip 152) yv55 ws angular152) 13 1 = true := by decide +kernel
theorem yc152_14 : block (columnOK true (flip 152) yv55 ws angular152) 14 1 = true := by decide +kernel
theorem yc152_15 : block (columnOK true (flip 152) yv55 ws angular152) 15 1 = true := by decide +kernel
theorem yc152_16 : block (columnOK true (flip 152) yv55 ws angular152) 16 1 = true := by decide +kernel
theorem yc152_17 : block (columnOK true (flip 152) yv55 ws angular152) 17 1 = true := by decide +kernel
theorem yc152_18 : block (columnOK true (flip 152) yv55 ws angular152) 18 1 = true := by decide +kernel
theorem yc152_19 : block (columnOK true (flip 152) yv55 ws angular152) 19 1 = true := by decide +kernel
theorem yc152_20 : block (columnOK true (flip 152) yv55 ws angular152) 20 1 = true := by decide +kernel
theorem yc152_21 : block (columnOK true (flip 152) yv55 ws angular152) 21 1 = true := by decide +kernel
theorem yc152_22 : block (columnOK true (flip 152) yv55 ws angular152) 22 1 = true := by decide +kernel
theorem yc152_23 : block (columnOK true (flip 152) yv55 ws angular152) 23 1 = true := by decide +kernel
theorem yc152_24 : block (columnOK true (flip 152) yv55 ws angular152) 24 1 = true := by decide +kernel
theorem yc152_25 : block (columnOK true (flip 152) yv55 ws angular152) 25 1 = true := by decide +kernel
theorem yc152_26 : block (columnOK true (flip 152) yv55 ws angular152) 26 1 = true := by decide +kernel
theorem yc152_27 : block (columnOK true (flip 152) yv55 ws angular152) 27 1 = true := by decide +kernel
theorem yc152_28 : block (columnOK true (flip 152) yv55 ws angular152) 28 1 = true := by decide +kernel
theorem yc152_29 : block (columnOK true (flip 152) yv55 ws angular152) 29 1 = true := by decide +kernel
theorem yc152_30 : block (columnOK true (flip 152) yv55 ws angular152) 30 1 = true := by decide +kernel
theorem yc152_31 : block (columnOK true (flip 152) yv55 ws angular152) 31 1 = true := by decide +kernel
theorem yc152_32 : block (columnOK true (flip 152) yv55 ws angular152) 32 1 = true := by decide +kernel
theorem yc152_33 : block (columnOK true (flip 152) yv55 ws angular152) 33 1 = true := by decide +kernel
theorem yc152_34 : block (columnOK true (flip 152) yv55 ws angular152) 34 1 = true := by decide +kernel
theorem yc152_35 : block (columnOK true (flip 152) yv55 ws angular152) 35 1 = true := by decide +kernel
theorem yc152_36 : block (columnOK true (flip 152) yv55 ws angular152) 36 1 = true := by decide +kernel
theorem yc152_37 : block (columnOK true (flip 152) yv55 ws angular152) 37 1 = true := by decide +kernel
theorem yc152_38 : block (columnOK true (flip 152) yv55 ws angular152) 38 1 = true := by decide +kernel
theorem yc152_39 : block (columnOK true (flip 152) yv55 ws angular152) 39 1 = true := by decide +kernel
theorem yc152_40 : block (columnOK true (flip 152) yv55 ws angular152) 40 1 = true := by decide +kernel
theorem yc152_41 : block (columnOK true (flip 152) yv55 ws angular152) 41 1 = true := by decide +kernel
theorem yc152_42 : block (columnOK true (flip 152) yv55 ws angular152) 42 1 = true := by decide +kernel
theorem yc152_43 : block (columnOK true (flip 152) yv55 ws angular152) 43 1 = true := by decide +kernel
theorem yc152_44 : block (columnOK true (flip 152) yv55 ws angular152) 44 1 = true := by decide +kernel
theorem yc152_45 : block (columnOK true (flip 152) yv55 ws angular152) 45 1 = true := by decide +kernel
theorem yc152_46 : block (columnOK true (flip 152) yv55 ws angular152) 46 1 = true := by decide +kernel
theorem yc152_47 : block (columnOK true (flip 152) yv55 ws angular152) 47 1 = true := by decide +kernel
theorem yc152_48 : block (columnOK true (flip 152) yv55 ws angular152) 48 1 = true := by decide +kernel
theorem yc152_49 : block (columnOK true (flip 152) yv55 ws angular152) 49 1 = true := by decide +kernel
theorem yc152_50 : block (columnOK true (flip 152) yv55 ws angular152) 50 1 = true := by decide +kernel
theorem yc152_51 : block (columnOK true (flip 152) yv55 ws angular152) 51 1 = true := by decide +kernel
theorem yc152_52 : block (columnOK true (flip 152) yv55 ws angular152) 52 1 = true := by decide +kernel
theorem yc152_53 : block (columnOK true (flip 152) yv55 ws angular152) 53 1 = true := by decide +kernel
theorem yc152_54 : block (columnOK true (flip 152) yv55 ws angular152) 54 1 = true := by decide +kernel
theorem yc152_55 : block (columnOK true (flip 152) yv55 ws angular152) 55 1 = true := by decide +kernel
theorem yc152_56 : block (columnOK true (flip 152) yv55 ws angular152) 56 1 = true := by decide +kernel
theorem yc152_57 : block (columnOK true (flip 152) yv55 ws angular152) 57 1 = true := by decide +kernel
theorem yc152_58 : block (columnOK true (flip 152) yv55 ws angular152) 58 1 = true := by decide +kernel
theorem yc152_59 : block (columnOK true (flip 152) yv55 ws angular152) 59 1 = true := by decide +kernel
theorem yc152_60 : block (columnOK true (flip 152) yv55 ws angular152) 60 1 = true := by decide +kernel
theorem yc152 : every (columnOK true (flip 152) yv55 ws angular152) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc152_0 yc152_1 rfl rfl) yc152_2 rfl rfl) yc152_3 rfl rfl) yc152_4 rfl rfl) yc152_5 rfl rfl) yc152_6 rfl rfl) yc152_7 rfl rfl) yc152_8 rfl rfl) yc152_9 rfl rfl) yc152_10 rfl rfl) yc152_11 rfl rfl) yc152_12 rfl rfl) yc152_13 rfl rfl) yc152_14 rfl rfl) yc152_15 rfl rfl) yc152_16 rfl rfl) yc152_17 rfl rfl) yc152_18 rfl rfl) yc152_19 rfl rfl) yc152_20 rfl rfl) yc152_21 rfl rfl) yc152_22 rfl rfl) yc152_23 rfl rfl) yc152_24 rfl rfl) yc152_25 rfl rfl) yc152_26 rfl rfl) yc152_27 rfl rfl) yc152_28 rfl rfl) yc152_29 rfl rfl) yc152_30 rfl rfl) yc152_31 rfl rfl) yc152_32 rfl rfl) yc152_33 rfl rfl) yc152_34 rfl rfl) yc152_35 rfl rfl) yc152_36 rfl rfl) yc152_37 rfl rfl) yc152_38 rfl rfl) yc152_39 rfl rfl) yc152_40 rfl rfl) yc152_41 rfl rfl) yc152_42 rfl rfl) yc152_43 rfl rfl) yc152_44 rfl rfl) yc152_45 rfl rfl) yc152_46 rfl rfl) yc152_47 rfl rfl) yc152_48 rfl rfl) yc152_49 rfl rfl) yc152_50 rfl rfl) yc152_51 rfl rfl) yc152_52 rfl rfl) yc152_53 rfl rfl) yc152_54 rfl rfl) yc152_55 rfl rfl) yc152_56 rfl rfl) yc152_57 rfl rfl) yc152_58 rfl rfl) yc152_59 rfl rfl) yc152_60 rfl rfl)
theorem yl152 : link 1026 true (flip 152) (read b55) yv55 ws angular152 = true :=
  linkFull yt55 yc152 (by decide +kernel)
theorem mid152 : intermediateOK angular152 = true := by decide +kernel
