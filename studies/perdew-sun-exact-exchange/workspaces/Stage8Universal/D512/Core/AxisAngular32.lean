import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a32 : Data := yReal 32
def b32 : Data := yImag 32
theorem yr32_0 : block (angChecks 32 a32 b32) 0 34 = true := angBlock_to_block 32 a32 b32 0 34 (by decide +kernel)
theorem yr32_1 : block (angChecks 32 a32 b32) 34 34 = true := angBlock_to_block 32 a32 b32 34 34 (by decide +kernel)
theorem yr32_2 : block (angChecks 32 a32 b32) 68 34 = true := angBlock_to_block 32 a32 b32 68 34 (by decide +kernel)
theorem yr32_3 : block (angChecks 32 a32 b32) 102 34 = true := angBlock_to_block 32 a32 b32 102 34 (by decide +kernel)
theorem yr32_4 : block (angChecks 32 a32 b32) 136 34 = true := angBlock_to_block 32 a32 b32 136 34 (by decide +kernel)
theorem yr32_5 : block (angChecks 32 a32 b32) 170 34 = true := angBlock_to_block 32 a32 b32 170 34 (by decide +kernel)
theorem yr32_6 : block (angChecks 32 a32 b32) 204 34 = true := angBlock_to_block 32 a32 b32 204 34 (by decide +kernel)
theorem yr32_7 : block (angChecks 32 a32 b32) 238 34 = true := angBlock_to_block 32 a32 b32 238 34 (by decide +kernel)
theorem yr32_8 : block (angChecks 32 a32 b32) 272 34 = true := angBlock_to_block 32 a32 b32 272 34 (by decide +kernel)
theorem yr32_9 : block (angChecks 32 a32 b32) 306 34 = true := angBlock_to_block 32 a32 b32 306 34 (by decide +kernel)
theorem yr32_10 : block (angChecks 32 a32 b32) 340 34 = true := angBlock_to_block 32 a32 b32 340 34 (by decide +kernel)
theorem yr32_11 : block (angChecks 32 a32 b32) 374 34 = true := angBlock_to_block 32 a32 b32 374 34 (by decide +kernel)
theorem yr32_12 : block (angChecks 32 a32 b32) 408 34 = true := angBlock_to_block 32 a32 b32 408 34 (by decide +kernel)
theorem yr32_13 : block (angChecks 32 a32 b32) 442 34 = true := angBlock_to_block 32 a32 b32 442 34 (by decide +kernel)
theorem yr32_14 : block (angChecks 32 a32 b32) 476 34 = true := angBlock_to_block 32 a32 b32 476 34 (by decide +kernel)
theorem yr32_15 : block (angChecks 32 a32 b32) 510 34 = true := angBlock_to_block 32 a32 b32 510 34 (by decide +kernel)
theorem yr32_16 : block (angChecks 32 a32 b32) 544 34 = true := angBlock_to_block 32 a32 b32 544 34 (by decide +kernel)
theorem yr32_17 : block (angChecks 32 a32 b32) 578 34 = true := angBlock_to_block 32 a32 b32 578 34 (by decide +kernel)
theorem yr32_18 : block (angChecks 32 a32 b32) 612 34 = true := angBlock_to_block 32 a32 b32 612 34 (by decide +kernel)
theorem yr32_19 : block (angChecks 32 a32 b32) 646 34 = true := angBlock_to_block 32 a32 b32 646 34 (by decide +kernel)
theorem yr32_20 : block (angChecks 32 a32 b32) 680 34 = true := angBlock_to_block 32 a32 b32 680 34 (by decide +kernel)
theorem yr32_21 : block (angChecks 32 a32 b32) 714 34 = true := angBlock_to_block 32 a32 b32 714 34 (by decide +kernel)
theorem yr32_22 : block (angChecks 32 a32 b32) 748 34 = true := angBlock_to_block 32 a32 b32 748 34 (by decide +kernel)
theorem yr32_23 : block (angChecks 32 a32 b32) 782 34 = true := angBlock_to_block 32 a32 b32 782 34 (by decide +kernel)
theorem yr32_24 : block (angChecks 32 a32 b32) 816 34 = true := angBlock_to_block 32 a32 b32 816 34 (by decide +kernel)
theorem yr32_25 : block (angChecks 32 a32 b32) 850 34 = true := angBlock_to_block 32 a32 b32 850 34 (by decide +kernel)
theorem yr32_26 : block (angChecks 32 a32 b32) 884 34 = true := angBlock_to_block 32 a32 b32 884 34 (by decide +kernel)
theorem yr32_27 : block (angChecks 32 a32 b32) 918 34 = true := angBlock_to_block 32 a32 b32 918 34 (by decide +kernel)
theorem yr32_28 : block (angChecks 32 a32 b32) 952 34 = true := angBlock_to_block 32 a32 b32 952 34 (by decide +kernel)
theorem yr32_29 : block (angChecks 32 a32 b32) 986 34 = true := angBlock_to_block 32 a32 b32 986 34 (by decide +kernel)
theorem yr32_30 : block (angChecks 32 a32 b32) 1020 6 = true := angBlock_to_block 32 a32 b32 1020 6 (by decide +kernel)
theorem yr32 : angularOK (ycell 32) (read a32) (read b32) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr32_0 yr32_1 rfl rfl) yr32_2 rfl rfl) yr32_3 rfl rfl) yr32_4 rfl rfl) yr32_5 rfl rfl) yr32_6 rfl rfl) yr32_7 rfl rfl) yr32_8 rfl rfl) yr32_9 rfl rfl) yr32_10 rfl rfl) yr32_11 rfl rfl) yr32_12 rfl rfl) yr32_13 rfl rfl) yr32_14 rfl rfl) yr32_15 rfl rfl) yr32_16 rfl rfl) yr32_17 rfl rfl) yr32_18 rfl rfl) yr32_19 rfl rfl) yr32_20 rfl rfl) yr32_21 rfl rfl) yr32_22 rfl rfl) yr32_23 rfl rfl) yr32_24 rfl rfl) yr32_25 rfl rfl) yr32_26 rfl rfl) yr32_27 rfl rfl) yr32_28 rfl rfl) yr32_29 rfl rfl) yr32_30 rfl rfl) (by decide +kernel)

def yv32 : PackedRows := yPacked 32
theorem yt32_0 : block (taylorOK (read b32) yv32) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 0 65 (by decide +kernel)
theorem yt32_1 : block (taylorOK (read b32) yv32) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 65 65 (by decide +kernel)
theorem yt32_2 : block (taylorOK (read b32) yv32) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 130 65 (by decide +kernel)
theorem yt32_3 : block (taylorOK (read b32) yv32) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 195 65 (by decide +kernel)
theorem yt32_4 : block (taylorOK (read b32) yv32) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 260 65 (by decide +kernel)
theorem yt32_5 : block (taylorOK (read b32) yv32) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 325 65 (by decide +kernel)
theorem yt32_6 : block (taylorOK (read b32) yv32) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 390 65 (by decide +kernel)
theorem yt32_7 : block (taylorOK (read b32) yv32) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 455 65 (by decide +kernel)
theorem yt32_8 : block (taylorOK (read b32) yv32) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 520 65 (by decide +kernel)
theorem yt32_9 : block (taylorOK (read b32) yv32) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 585 65 (by decide +kernel)
theorem yt32_10 : block (taylorOK (read b32) yv32) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 650 65 (by decide +kernel)
theorem yt32_11 : block (taylorOK (read b32) yv32) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 715 65 (by decide +kernel)
theorem yt32_12 : block (taylorOK (read b32) yv32) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 780 65 (by decide +kernel)
theorem yt32_13 : block (taylorOK (read b32) yv32) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 845 65 (by decide +kernel)
theorem yt32_14 : block (taylorOK (read b32) yv32) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 910 65 (by decide +kernel)
theorem yt32_15 : block (taylorOK (read b32) yv32) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b32 yv32 975 51 (by decide +kernel)
theorem yt32 : every (taylorOK (read b32) yv32) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt32_0 yt32_1 rfl rfl) yt32_2 rfl rfl) yt32_3 rfl rfl) yt32_4 rfl rfl) yt32_5 rfl rfl) yt32_6 rfl rfl) yt32_7 rfl rfl) yt32_8 rfl rfl) yt32_9 rfl rfl) yt32_10 rfl rfl) yt32_11 rfl rfl) yt32_12 rfl rfl) yt32_13 rfl rfl) yt32_14 rfl rfl) yt32_15 rfl rfl)
theorem yc32_0 : block (columnOK true (flip 32) yv32 ws angular32) 0 1 = true := by decide +kernel
theorem yc32_1 : block (columnOK true (flip 32) yv32 ws angular32) 1 1 = true := by decide +kernel
theorem yc32_2 : block (columnOK true (flip 32) yv32 ws angular32) 2 1 = true := by decide +kernel
theorem yc32_3 : block (columnOK true (flip 32) yv32 ws angular32) 3 1 = true := by decide +kernel
theorem yc32_4 : block (columnOK true (flip 32) yv32 ws angular32) 4 1 = true := by decide +kernel
theorem yc32_5 : block (columnOK true (flip 32) yv32 ws angular32) 5 1 = true := by decide +kernel
theorem yc32_6 : block (columnOK true (flip 32) yv32 ws angular32) 6 1 = true := by decide +kernel
theorem yc32_7 : block (columnOK true (flip 32) yv32 ws angular32) 7 1 = true := by decide +kernel
theorem yc32_8 : block (columnOK true (flip 32) yv32 ws angular32) 8 1 = true := by decide +kernel
theorem yc32_9 : block (columnOK true (flip 32) yv32 ws angular32) 9 1 = true := by decide +kernel
theorem yc32_10 : block (columnOK true (flip 32) yv32 ws angular32) 10 1 = true := by decide +kernel
theorem yc32_11 : block (columnOK true (flip 32) yv32 ws angular32) 11 1 = true := by decide +kernel
theorem yc32_12 : block (columnOK true (flip 32) yv32 ws angular32) 12 1 = true := by decide +kernel
theorem yc32_13 : block (columnOK true (flip 32) yv32 ws angular32) 13 1 = true := by decide +kernel
theorem yc32_14 : block (columnOK true (flip 32) yv32 ws angular32) 14 1 = true := by decide +kernel
theorem yc32_15 : block (columnOK true (flip 32) yv32 ws angular32) 15 1 = true := by decide +kernel
theorem yc32_16 : block (columnOK true (flip 32) yv32 ws angular32) 16 1 = true := by decide +kernel
theorem yc32_17 : block (columnOK true (flip 32) yv32 ws angular32) 17 1 = true := by decide +kernel
theorem yc32_18 : block (columnOK true (flip 32) yv32 ws angular32) 18 1 = true := by decide +kernel
theorem yc32_19 : block (columnOK true (flip 32) yv32 ws angular32) 19 1 = true := by decide +kernel
theorem yc32_20 : block (columnOK true (flip 32) yv32 ws angular32) 20 1 = true := by decide +kernel
theorem yc32_21 : block (columnOK true (flip 32) yv32 ws angular32) 21 1 = true := by decide +kernel
theorem yc32_22 : block (columnOK true (flip 32) yv32 ws angular32) 22 1 = true := by decide +kernel
theorem yc32_23 : block (columnOK true (flip 32) yv32 ws angular32) 23 1 = true := by decide +kernel
theorem yc32_24 : block (columnOK true (flip 32) yv32 ws angular32) 24 1 = true := by decide +kernel
theorem yc32_25 : block (columnOK true (flip 32) yv32 ws angular32) 25 1 = true := by decide +kernel
theorem yc32_26 : block (columnOK true (flip 32) yv32 ws angular32) 26 1 = true := by decide +kernel
theorem yc32_27 : block (columnOK true (flip 32) yv32 ws angular32) 27 1 = true := by decide +kernel
theorem yc32_28 : block (columnOK true (flip 32) yv32 ws angular32) 28 1 = true := by decide +kernel
theorem yc32_29 : block (columnOK true (flip 32) yv32 ws angular32) 29 1 = true := by decide +kernel
theorem yc32_30 : block (columnOK true (flip 32) yv32 ws angular32) 30 1 = true := by decide +kernel
theorem yc32_31 : block (columnOK true (flip 32) yv32 ws angular32) 31 1 = true := by decide +kernel
theorem yc32_32 : block (columnOK true (flip 32) yv32 ws angular32) 32 1 = true := by decide +kernel
theorem yc32_33 : block (columnOK true (flip 32) yv32 ws angular32) 33 1 = true := by decide +kernel
theorem yc32_34 : block (columnOK true (flip 32) yv32 ws angular32) 34 1 = true := by decide +kernel
theorem yc32_35 : block (columnOK true (flip 32) yv32 ws angular32) 35 1 = true := by decide +kernel
theorem yc32_36 : block (columnOK true (flip 32) yv32 ws angular32) 36 1 = true := by decide +kernel
theorem yc32_37 : block (columnOK true (flip 32) yv32 ws angular32) 37 1 = true := by decide +kernel
theorem yc32_38 : block (columnOK true (flip 32) yv32 ws angular32) 38 1 = true := by decide +kernel
theorem yc32_39 : block (columnOK true (flip 32) yv32 ws angular32) 39 1 = true := by decide +kernel
theorem yc32_40 : block (columnOK true (flip 32) yv32 ws angular32) 40 1 = true := by decide +kernel
theorem yc32_41 : block (columnOK true (flip 32) yv32 ws angular32) 41 1 = true := by decide +kernel
theorem yc32_42 : block (columnOK true (flip 32) yv32 ws angular32) 42 1 = true := by decide +kernel
theorem yc32_43 : block (columnOK true (flip 32) yv32 ws angular32) 43 1 = true := by decide +kernel
theorem yc32_44 : block (columnOK true (flip 32) yv32 ws angular32) 44 1 = true := by decide +kernel
theorem yc32_45 : block (columnOK true (flip 32) yv32 ws angular32) 45 1 = true := by decide +kernel
theorem yc32_46 : block (columnOK true (flip 32) yv32 ws angular32) 46 1 = true := by decide +kernel
theorem yc32_47 : block (columnOK true (flip 32) yv32 ws angular32) 47 1 = true := by decide +kernel
theorem yc32_48 : block (columnOK true (flip 32) yv32 ws angular32) 48 1 = true := by decide +kernel
theorem yc32_49 : block (columnOK true (flip 32) yv32 ws angular32) 49 1 = true := by decide +kernel
theorem yc32_50 : block (columnOK true (flip 32) yv32 ws angular32) 50 1 = true := by decide +kernel
theorem yc32_51 : block (columnOK true (flip 32) yv32 ws angular32) 51 1 = true := by decide +kernel
theorem yc32_52 : block (columnOK true (flip 32) yv32 ws angular32) 52 1 = true := by decide +kernel
theorem yc32_53 : block (columnOK true (flip 32) yv32 ws angular32) 53 1 = true := by decide +kernel
theorem yc32_54 : block (columnOK true (flip 32) yv32 ws angular32) 54 1 = true := by decide +kernel
theorem yc32_55 : block (columnOK true (flip 32) yv32 ws angular32) 55 1 = true := by decide +kernel
theorem yc32_56 : block (columnOK true (flip 32) yv32 ws angular32) 56 1 = true := by decide +kernel
theorem yc32_57 : block (columnOK true (flip 32) yv32 ws angular32) 57 1 = true := by decide +kernel
theorem yc32_58 : block (columnOK true (flip 32) yv32 ws angular32) 58 1 = true := by decide +kernel
theorem yc32_59 : block (columnOK true (flip 32) yv32 ws angular32) 59 1 = true := by decide +kernel
theorem yc32_60 : block (columnOK true (flip 32) yv32 ws angular32) 60 1 = true := by decide +kernel
theorem yc32 : every (columnOK true (flip 32) yv32 ws angular32) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc32_0 yc32_1 rfl rfl) yc32_2 rfl rfl) yc32_3 rfl rfl) yc32_4 rfl rfl) yc32_5 rfl rfl) yc32_6 rfl rfl) yc32_7 rfl rfl) yc32_8 rfl rfl) yc32_9 rfl rfl) yc32_10 rfl rfl) yc32_11 rfl rfl) yc32_12 rfl rfl) yc32_13 rfl rfl) yc32_14 rfl rfl) yc32_15 rfl rfl) yc32_16 rfl rfl) yc32_17 rfl rfl) yc32_18 rfl rfl) yc32_19 rfl rfl) yc32_20 rfl rfl) yc32_21 rfl rfl) yc32_22 rfl rfl) yc32_23 rfl rfl) yc32_24 rfl rfl) yc32_25 rfl rfl) yc32_26 rfl rfl) yc32_27 rfl rfl) yc32_28 rfl rfl) yc32_29 rfl rfl) yc32_30 rfl rfl) yc32_31 rfl rfl) yc32_32 rfl rfl) yc32_33 rfl rfl) yc32_34 rfl rfl) yc32_35 rfl rfl) yc32_36 rfl rfl) yc32_37 rfl rfl) yc32_38 rfl rfl) yc32_39 rfl rfl) yc32_40 rfl rfl) yc32_41 rfl rfl) yc32_42 rfl rfl) yc32_43 rfl rfl) yc32_44 rfl rfl) yc32_45 rfl rfl) yc32_46 rfl rfl) yc32_47 rfl rfl) yc32_48 rfl rfl) yc32_49 rfl rfl) yc32_50 rfl rfl) yc32_51 rfl rfl) yc32_52 rfl rfl) yc32_53 rfl rfl) yc32_54 rfl rfl) yc32_55 rfl rfl) yc32_56 rfl rfl) yc32_57 rfl rfl) yc32_58 rfl rfl) yc32_59 rfl rfl) yc32_60 rfl rfl)
theorem yl32 : link 1026 true (flip 32) (read b32) yv32 ws angular32 = true :=
  linkFull yt32 yc32 (by decide +kernel)
theorem mid32 : intermediateOK angular32 = true := by decide +kernel
theorem yc129_0 : block (columnOK true (flip 129) yv32 ws angular129) 0 1 = true := by decide +kernel
theorem yc129_1 : block (columnOK true (flip 129) yv32 ws angular129) 1 1 = true := by decide +kernel
theorem yc129_2 : block (columnOK true (flip 129) yv32 ws angular129) 2 1 = true := by decide +kernel
theorem yc129_3 : block (columnOK true (flip 129) yv32 ws angular129) 3 1 = true := by decide +kernel
theorem yc129_4 : block (columnOK true (flip 129) yv32 ws angular129) 4 1 = true := by decide +kernel
theorem yc129_5 : block (columnOK true (flip 129) yv32 ws angular129) 5 1 = true := by decide +kernel
theorem yc129_6 : block (columnOK true (flip 129) yv32 ws angular129) 6 1 = true := by decide +kernel
theorem yc129_7 : block (columnOK true (flip 129) yv32 ws angular129) 7 1 = true := by decide +kernel
theorem yc129_8 : block (columnOK true (flip 129) yv32 ws angular129) 8 1 = true := by decide +kernel
theorem yc129_9 : block (columnOK true (flip 129) yv32 ws angular129) 9 1 = true := by decide +kernel
theorem yc129_10 : block (columnOK true (flip 129) yv32 ws angular129) 10 1 = true := by decide +kernel
theorem yc129_11 : block (columnOK true (flip 129) yv32 ws angular129) 11 1 = true := by decide +kernel
theorem yc129_12 : block (columnOK true (flip 129) yv32 ws angular129) 12 1 = true := by decide +kernel
theorem yc129_13 : block (columnOK true (flip 129) yv32 ws angular129) 13 1 = true := by decide +kernel
theorem yc129_14 : block (columnOK true (flip 129) yv32 ws angular129) 14 1 = true := by decide +kernel
theorem yc129_15 : block (columnOK true (flip 129) yv32 ws angular129) 15 1 = true := by decide +kernel
theorem yc129_16 : block (columnOK true (flip 129) yv32 ws angular129) 16 1 = true := by decide +kernel
theorem yc129_17 : block (columnOK true (flip 129) yv32 ws angular129) 17 1 = true := by decide +kernel
theorem yc129_18 : block (columnOK true (flip 129) yv32 ws angular129) 18 1 = true := by decide +kernel
theorem yc129_19 : block (columnOK true (flip 129) yv32 ws angular129) 19 1 = true := by decide +kernel
theorem yc129_20 : block (columnOK true (flip 129) yv32 ws angular129) 20 1 = true := by decide +kernel
theorem yc129_21 : block (columnOK true (flip 129) yv32 ws angular129) 21 1 = true := by decide +kernel
theorem yc129_22 : block (columnOK true (flip 129) yv32 ws angular129) 22 1 = true := by decide +kernel
theorem yc129_23 : block (columnOK true (flip 129) yv32 ws angular129) 23 1 = true := by decide +kernel
theorem yc129_24 : block (columnOK true (flip 129) yv32 ws angular129) 24 1 = true := by decide +kernel
theorem yc129_25 : block (columnOK true (flip 129) yv32 ws angular129) 25 1 = true := by decide +kernel
theorem yc129_26 : block (columnOK true (flip 129) yv32 ws angular129) 26 1 = true := by decide +kernel
theorem yc129_27 : block (columnOK true (flip 129) yv32 ws angular129) 27 1 = true := by decide +kernel
theorem yc129_28 : block (columnOK true (flip 129) yv32 ws angular129) 28 1 = true := by decide +kernel
theorem yc129_29 : block (columnOK true (flip 129) yv32 ws angular129) 29 1 = true := by decide +kernel
theorem yc129_30 : block (columnOK true (flip 129) yv32 ws angular129) 30 1 = true := by decide +kernel
theorem yc129_31 : block (columnOK true (flip 129) yv32 ws angular129) 31 1 = true := by decide +kernel
theorem yc129_32 : block (columnOK true (flip 129) yv32 ws angular129) 32 1 = true := by decide +kernel
theorem yc129_33 : block (columnOK true (flip 129) yv32 ws angular129) 33 1 = true := by decide +kernel
theorem yc129_34 : block (columnOK true (flip 129) yv32 ws angular129) 34 1 = true := by decide +kernel
theorem yc129_35 : block (columnOK true (flip 129) yv32 ws angular129) 35 1 = true := by decide +kernel
theorem yc129_36 : block (columnOK true (flip 129) yv32 ws angular129) 36 1 = true := by decide +kernel
theorem yc129_37 : block (columnOK true (flip 129) yv32 ws angular129) 37 1 = true := by decide +kernel
theorem yc129_38 : block (columnOK true (flip 129) yv32 ws angular129) 38 1 = true := by decide +kernel
theorem yc129_39 : block (columnOK true (flip 129) yv32 ws angular129) 39 1 = true := by decide +kernel
theorem yc129_40 : block (columnOK true (flip 129) yv32 ws angular129) 40 1 = true := by decide +kernel
theorem yc129_41 : block (columnOK true (flip 129) yv32 ws angular129) 41 1 = true := by decide +kernel
theorem yc129_42 : block (columnOK true (flip 129) yv32 ws angular129) 42 1 = true := by decide +kernel
theorem yc129_43 : block (columnOK true (flip 129) yv32 ws angular129) 43 1 = true := by decide +kernel
theorem yc129_44 : block (columnOK true (flip 129) yv32 ws angular129) 44 1 = true := by decide +kernel
theorem yc129_45 : block (columnOK true (flip 129) yv32 ws angular129) 45 1 = true := by decide +kernel
theorem yc129_46 : block (columnOK true (flip 129) yv32 ws angular129) 46 1 = true := by decide +kernel
theorem yc129_47 : block (columnOK true (flip 129) yv32 ws angular129) 47 1 = true := by decide +kernel
theorem yc129_48 : block (columnOK true (flip 129) yv32 ws angular129) 48 1 = true := by decide +kernel
theorem yc129_49 : block (columnOK true (flip 129) yv32 ws angular129) 49 1 = true := by decide +kernel
theorem yc129_50 : block (columnOK true (flip 129) yv32 ws angular129) 50 1 = true := by decide +kernel
theorem yc129_51 : block (columnOK true (flip 129) yv32 ws angular129) 51 1 = true := by decide +kernel
theorem yc129_52 : block (columnOK true (flip 129) yv32 ws angular129) 52 1 = true := by decide +kernel
theorem yc129_53 : block (columnOK true (flip 129) yv32 ws angular129) 53 1 = true := by decide +kernel
theorem yc129_54 : block (columnOK true (flip 129) yv32 ws angular129) 54 1 = true := by decide +kernel
theorem yc129_55 : block (columnOK true (flip 129) yv32 ws angular129) 55 1 = true := by decide +kernel
theorem yc129_56 : block (columnOK true (flip 129) yv32 ws angular129) 56 1 = true := by decide +kernel
theorem yc129_57 : block (columnOK true (flip 129) yv32 ws angular129) 57 1 = true := by decide +kernel
theorem yc129_58 : block (columnOK true (flip 129) yv32 ws angular129) 58 1 = true := by decide +kernel
theorem yc129_59 : block (columnOK true (flip 129) yv32 ws angular129) 59 1 = true := by decide +kernel
theorem yc129_60 : block (columnOK true (flip 129) yv32 ws angular129) 60 1 = true := by decide +kernel
theorem yc129 : every (columnOK true (flip 129) yv32 ws angular129) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc129_0 yc129_1 rfl rfl) yc129_2 rfl rfl) yc129_3 rfl rfl) yc129_4 rfl rfl) yc129_5 rfl rfl) yc129_6 rfl rfl) yc129_7 rfl rfl) yc129_8 rfl rfl) yc129_9 rfl rfl) yc129_10 rfl rfl) yc129_11 rfl rfl) yc129_12 rfl rfl) yc129_13 rfl rfl) yc129_14 rfl rfl) yc129_15 rfl rfl) yc129_16 rfl rfl) yc129_17 rfl rfl) yc129_18 rfl rfl) yc129_19 rfl rfl) yc129_20 rfl rfl) yc129_21 rfl rfl) yc129_22 rfl rfl) yc129_23 rfl rfl) yc129_24 rfl rfl) yc129_25 rfl rfl) yc129_26 rfl rfl) yc129_27 rfl rfl) yc129_28 rfl rfl) yc129_29 rfl rfl) yc129_30 rfl rfl) yc129_31 rfl rfl) yc129_32 rfl rfl) yc129_33 rfl rfl) yc129_34 rfl rfl) yc129_35 rfl rfl) yc129_36 rfl rfl) yc129_37 rfl rfl) yc129_38 rfl rfl) yc129_39 rfl rfl) yc129_40 rfl rfl) yc129_41 rfl rfl) yc129_42 rfl rfl) yc129_43 rfl rfl) yc129_44 rfl rfl) yc129_45 rfl rfl) yc129_46 rfl rfl) yc129_47 rfl rfl) yc129_48 rfl rfl) yc129_49 rfl rfl) yc129_50 rfl rfl) yc129_51 rfl rfl) yc129_52 rfl rfl) yc129_53 rfl rfl) yc129_54 rfl rfl) yc129_55 rfl rfl) yc129_56 rfl rfl) yc129_57 rfl rfl) yc129_58 rfl rfl) yc129_59 rfl rfl) yc129_60 rfl rfl)
theorem yl129 : link 1026 true (flip 129) (read b32) yv32 ws angular129 = true :=
  linkFull yt32 yc129 (by decide +kernel)
theorem mid129 : intermediateOK angular129 = true := by decide +kernel
