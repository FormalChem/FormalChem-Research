import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a91 : Data := yReal 91
def b91 : Data := yImag 91
theorem yr91_0 : block (angChecks 91 a91 b91) 0 34 = true := angBlock_to_block 91 a91 b91 0 34 (by decide +kernel)
theorem yr91_1 : block (angChecks 91 a91 b91) 34 34 = true := angBlock_to_block 91 a91 b91 34 34 (by decide +kernel)
theorem yr91_2 : block (angChecks 91 a91 b91) 68 34 = true := angBlock_to_block 91 a91 b91 68 34 (by decide +kernel)
theorem yr91_3 : block (angChecks 91 a91 b91) 102 34 = true := angBlock_to_block 91 a91 b91 102 34 (by decide +kernel)
theorem yr91_4 : block (angChecks 91 a91 b91) 136 34 = true := angBlock_to_block 91 a91 b91 136 34 (by decide +kernel)
theorem yr91_5 : block (angChecks 91 a91 b91) 170 34 = true := angBlock_to_block 91 a91 b91 170 34 (by decide +kernel)
theorem yr91_6 : block (angChecks 91 a91 b91) 204 34 = true := angBlock_to_block 91 a91 b91 204 34 (by decide +kernel)
theorem yr91_7 : block (angChecks 91 a91 b91) 238 34 = true := angBlock_to_block 91 a91 b91 238 34 (by decide +kernel)
theorem yr91_8 : block (angChecks 91 a91 b91) 272 34 = true := angBlock_to_block 91 a91 b91 272 34 (by decide +kernel)
theorem yr91_9 : block (angChecks 91 a91 b91) 306 34 = true := angBlock_to_block 91 a91 b91 306 34 (by decide +kernel)
theorem yr91_10 : block (angChecks 91 a91 b91) 340 34 = true := angBlock_to_block 91 a91 b91 340 34 (by decide +kernel)
theorem yr91_11 : block (angChecks 91 a91 b91) 374 34 = true := angBlock_to_block 91 a91 b91 374 34 (by decide +kernel)
theorem yr91_12 : block (angChecks 91 a91 b91) 408 34 = true := angBlock_to_block 91 a91 b91 408 34 (by decide +kernel)
theorem yr91_13 : block (angChecks 91 a91 b91) 442 34 = true := angBlock_to_block 91 a91 b91 442 34 (by decide +kernel)
theorem yr91_14 : block (angChecks 91 a91 b91) 476 34 = true := angBlock_to_block 91 a91 b91 476 34 (by decide +kernel)
theorem yr91_15 : block (angChecks 91 a91 b91) 510 34 = true := angBlock_to_block 91 a91 b91 510 34 (by decide +kernel)
theorem yr91_16 : block (angChecks 91 a91 b91) 544 34 = true := angBlock_to_block 91 a91 b91 544 34 (by decide +kernel)
theorem yr91_17 : block (angChecks 91 a91 b91) 578 34 = true := angBlock_to_block 91 a91 b91 578 34 (by decide +kernel)
theorem yr91_18 : block (angChecks 91 a91 b91) 612 34 = true := angBlock_to_block 91 a91 b91 612 34 (by decide +kernel)
theorem yr91_19 : block (angChecks 91 a91 b91) 646 34 = true := angBlock_to_block 91 a91 b91 646 34 (by decide +kernel)
theorem yr91_20 : block (angChecks 91 a91 b91) 680 34 = true := angBlock_to_block 91 a91 b91 680 34 (by decide +kernel)
theorem yr91_21 : block (angChecks 91 a91 b91) 714 34 = true := angBlock_to_block 91 a91 b91 714 34 (by decide +kernel)
theorem yr91_22 : block (angChecks 91 a91 b91) 748 34 = true := angBlock_to_block 91 a91 b91 748 34 (by decide +kernel)
theorem yr91_23 : block (angChecks 91 a91 b91) 782 34 = true := angBlock_to_block 91 a91 b91 782 34 (by decide +kernel)
theorem yr91_24 : block (angChecks 91 a91 b91) 816 34 = true := angBlock_to_block 91 a91 b91 816 34 (by decide +kernel)
theorem yr91_25 : block (angChecks 91 a91 b91) 850 34 = true := angBlock_to_block 91 a91 b91 850 34 (by decide +kernel)
theorem yr91_26 : block (angChecks 91 a91 b91) 884 34 = true := angBlock_to_block 91 a91 b91 884 34 (by decide +kernel)
theorem yr91_27 : block (angChecks 91 a91 b91) 918 34 = true := angBlock_to_block 91 a91 b91 918 34 (by decide +kernel)
theorem yr91_28 : block (angChecks 91 a91 b91) 952 34 = true := angBlock_to_block 91 a91 b91 952 34 (by decide +kernel)
theorem yr91_29 : block (angChecks 91 a91 b91) 986 34 = true := angBlock_to_block 91 a91 b91 986 34 (by decide +kernel)
theorem yr91_30 : block (angChecks 91 a91 b91) 1020 6 = true := angBlock_to_block 91 a91 b91 1020 6 (by decide +kernel)
theorem yr91 : angularOK (ycell 91) (read a91) (read b91) = true :=
  angFull (merge (n := 1026) (merge (n := 1020) (merge (n := 986) (merge (n := 952) (merge (n := 918) (merge (n := 884) (merge (n := 850) (merge (n := 816) (merge (n := 782) (merge (n := 748) (merge (n := 714) (merge (n := 680) (merge (n := 646) (merge (n := 612) (merge (n := 578) (merge (n := 544) (merge (n := 510) (merge (n := 476) (merge (n := 442) (merge (n := 408) (merge (n := 374) (merge (n := 340) (merge (n := 306) (merge (n := 272) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr91_0 yr91_1 rfl rfl) yr91_2 rfl rfl) yr91_3 rfl rfl) yr91_4 rfl rfl) yr91_5 rfl rfl) yr91_6 rfl rfl) yr91_7 rfl rfl) yr91_8 rfl rfl) yr91_9 rfl rfl) yr91_10 rfl rfl) yr91_11 rfl rfl) yr91_12 rfl rfl) yr91_13 rfl rfl) yr91_14 rfl rfl) yr91_15 rfl rfl) yr91_16 rfl rfl) yr91_17 rfl rfl) yr91_18 rfl rfl) yr91_19 rfl rfl) yr91_20 rfl rfl) yr91_21 rfl rfl) yr91_22 rfl rfl) yr91_23 rfl rfl) yr91_24 rfl rfl) yr91_25 rfl rfl) yr91_26 rfl rfl) yr91_27 rfl rfl) yr91_28 rfl rfl) yr91_29 rfl rfl) yr91_30 rfl rfl) (by decide +kernel)

def yv91 : PackedRows := yPacked 91
theorem yt91_0 : block (taylorOK (read b91) yv91) 0 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 0 65 (by decide +kernel)
theorem yt91_1 : block (taylorOK (read b91) yv91) 65 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 65 65 (by decide +kernel)
theorem yt91_2 : block (taylorOK (read b91) yv91) 130 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 130 65 (by decide +kernel)
theorem yt91_3 : block (taylorOK (read b91) yv91) 195 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 195 65 (by decide +kernel)
theorem yt91_4 : block (taylorOK (read b91) yv91) 260 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 260 65 (by decide +kernel)
theorem yt91_5 : block (taylorOK (read b91) yv91) 325 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 325 65 (by decide +kernel)
theorem yt91_6 : block (taylorOK (read b91) yv91) 390 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 390 65 (by decide +kernel)
theorem yt91_7 : block (taylorOK (read b91) yv91) 455 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 455 65 (by decide +kernel)
theorem yt91_8 : block (taylorOK (read b91) yv91) 520 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 520 65 (by decide +kernel)
theorem yt91_9 : block (taylorOK (read b91) yv91) 585 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 585 65 (by decide +kernel)
theorem yt91_10 : block (taylorOK (read b91) yv91) 650 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 650 65 (by decide +kernel)
theorem yt91_11 : block (taylorOK (read b91) yv91) 715 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 715 65 (by decide +kernel)
theorem yt91_12 : block (taylorOK (read b91) yv91) 780 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 780 65 (by decide +kernel)
theorem yt91_13 : block (taylorOK (read b91) yv91) 845 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 845 65 (by decide +kernel)
theorem yt91_14 : block (taylorOK (read b91) yv91) 910 65 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 910 65 (by decide +kernel)
theorem yt91_15 : block (taylorOK (read b91) yv91) 975 51 = true := by simpa only [Nat.one_mul] using taylorBlock_sound 1 (by decide +kernel) b91 yv91 975 51 (by decide +kernel)
theorem yt91 : every (taylorOK (read b91) yv91) 1026 = true := full (merge (n := 1026) (merge (n := 975) (merge (n := 910) (merge (n := 845) (merge (n := 780) (merge (n := 715) (merge (n := 650) (merge (n := 585) (merge (n := 520) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) yt91_0 yt91_1 rfl rfl) yt91_2 rfl rfl) yt91_3 rfl rfl) yt91_4 rfl rfl) yt91_5 rfl rfl) yt91_6 rfl rfl) yt91_7 rfl rfl) yt91_8 rfl rfl) yt91_9 rfl rfl) yt91_10 rfl rfl) yt91_11 rfl rfl) yt91_12 rfl rfl) yt91_13 rfl rfl) yt91_14 rfl rfl) yt91_15 rfl rfl)
theorem yc91_0 : block (columnOK true (flip 91) yv91 ws angular91) 0 1 = true := by decide +kernel
theorem yc91_1 : block (columnOK true (flip 91) yv91 ws angular91) 1 1 = true := by decide +kernel
theorem yc91_2 : block (columnOK true (flip 91) yv91 ws angular91) 2 1 = true := by decide +kernel
theorem yc91_3 : block (columnOK true (flip 91) yv91 ws angular91) 3 1 = true := by decide +kernel
theorem yc91_4 : block (columnOK true (flip 91) yv91 ws angular91) 4 1 = true := by decide +kernel
theorem yc91_5 : block (columnOK true (flip 91) yv91 ws angular91) 5 1 = true := by decide +kernel
theorem yc91_6 : block (columnOK true (flip 91) yv91 ws angular91) 6 1 = true := by decide +kernel
theorem yc91_7 : block (columnOK true (flip 91) yv91 ws angular91) 7 1 = true := by decide +kernel
theorem yc91_8 : block (columnOK true (flip 91) yv91 ws angular91) 8 1 = true := by decide +kernel
theorem yc91_9 : block (columnOK true (flip 91) yv91 ws angular91) 9 1 = true := by decide +kernel
theorem yc91_10 : block (columnOK true (flip 91) yv91 ws angular91) 10 1 = true := by decide +kernel
theorem yc91_11 : block (columnOK true (flip 91) yv91 ws angular91) 11 1 = true := by decide +kernel
theorem yc91_12 : block (columnOK true (flip 91) yv91 ws angular91) 12 1 = true := by decide +kernel
theorem yc91_13 : block (columnOK true (flip 91) yv91 ws angular91) 13 1 = true := by decide +kernel
theorem yc91_14 : block (columnOK true (flip 91) yv91 ws angular91) 14 1 = true := by decide +kernel
theorem yc91_15 : block (columnOK true (flip 91) yv91 ws angular91) 15 1 = true := by decide +kernel
theorem yc91_16 : block (columnOK true (flip 91) yv91 ws angular91) 16 1 = true := by decide +kernel
theorem yc91_17 : block (columnOK true (flip 91) yv91 ws angular91) 17 1 = true := by decide +kernel
theorem yc91_18 : block (columnOK true (flip 91) yv91 ws angular91) 18 1 = true := by decide +kernel
theorem yc91_19 : block (columnOK true (flip 91) yv91 ws angular91) 19 1 = true := by decide +kernel
theorem yc91_20 : block (columnOK true (flip 91) yv91 ws angular91) 20 1 = true := by decide +kernel
theorem yc91_21 : block (columnOK true (flip 91) yv91 ws angular91) 21 1 = true := by decide +kernel
theorem yc91_22 : block (columnOK true (flip 91) yv91 ws angular91) 22 1 = true := by decide +kernel
theorem yc91_23 : block (columnOK true (flip 91) yv91 ws angular91) 23 1 = true := by decide +kernel
theorem yc91_24 : block (columnOK true (flip 91) yv91 ws angular91) 24 1 = true := by decide +kernel
theorem yc91_25 : block (columnOK true (flip 91) yv91 ws angular91) 25 1 = true := by decide +kernel
theorem yc91_26 : block (columnOK true (flip 91) yv91 ws angular91) 26 1 = true := by decide +kernel
theorem yc91_27 : block (columnOK true (flip 91) yv91 ws angular91) 27 1 = true := by decide +kernel
theorem yc91_28 : block (columnOK true (flip 91) yv91 ws angular91) 28 1 = true := by decide +kernel
theorem yc91_29 : block (columnOK true (flip 91) yv91 ws angular91) 29 1 = true := by decide +kernel
theorem yc91_30 : block (columnOK true (flip 91) yv91 ws angular91) 30 1 = true := by decide +kernel
theorem yc91_31 : block (columnOK true (flip 91) yv91 ws angular91) 31 1 = true := by decide +kernel
theorem yc91_32 : block (columnOK true (flip 91) yv91 ws angular91) 32 1 = true := by decide +kernel
theorem yc91_33 : block (columnOK true (flip 91) yv91 ws angular91) 33 1 = true := by decide +kernel
theorem yc91_34 : block (columnOK true (flip 91) yv91 ws angular91) 34 1 = true := by decide +kernel
theorem yc91_35 : block (columnOK true (flip 91) yv91 ws angular91) 35 1 = true := by decide +kernel
theorem yc91_36 : block (columnOK true (flip 91) yv91 ws angular91) 36 1 = true := by decide +kernel
theorem yc91_37 : block (columnOK true (flip 91) yv91 ws angular91) 37 1 = true := by decide +kernel
theorem yc91_38 : block (columnOK true (flip 91) yv91 ws angular91) 38 1 = true := by decide +kernel
theorem yc91_39 : block (columnOK true (flip 91) yv91 ws angular91) 39 1 = true := by decide +kernel
theorem yc91_40 : block (columnOK true (flip 91) yv91 ws angular91) 40 1 = true := by decide +kernel
theorem yc91_41 : block (columnOK true (flip 91) yv91 ws angular91) 41 1 = true := by decide +kernel
theorem yc91_42 : block (columnOK true (flip 91) yv91 ws angular91) 42 1 = true := by decide +kernel
theorem yc91_43 : block (columnOK true (flip 91) yv91 ws angular91) 43 1 = true := by decide +kernel
theorem yc91_44 : block (columnOK true (flip 91) yv91 ws angular91) 44 1 = true := by decide +kernel
theorem yc91_45 : block (columnOK true (flip 91) yv91 ws angular91) 45 1 = true := by decide +kernel
theorem yc91_46 : block (columnOK true (flip 91) yv91 ws angular91) 46 1 = true := by decide +kernel
theorem yc91_47 : block (columnOK true (flip 91) yv91 ws angular91) 47 1 = true := by decide +kernel
theorem yc91_48 : block (columnOK true (flip 91) yv91 ws angular91) 48 1 = true := by decide +kernel
theorem yc91_49 : block (columnOK true (flip 91) yv91 ws angular91) 49 1 = true := by decide +kernel
theorem yc91_50 : block (columnOK true (flip 91) yv91 ws angular91) 50 1 = true := by decide +kernel
theorem yc91_51 : block (columnOK true (flip 91) yv91 ws angular91) 51 1 = true := by decide +kernel
theorem yc91_52 : block (columnOK true (flip 91) yv91 ws angular91) 52 1 = true := by decide +kernel
theorem yc91_53 : block (columnOK true (flip 91) yv91 ws angular91) 53 1 = true := by decide +kernel
theorem yc91_54 : block (columnOK true (flip 91) yv91 ws angular91) 54 1 = true := by decide +kernel
theorem yc91_55 : block (columnOK true (flip 91) yv91 ws angular91) 55 1 = true := by decide +kernel
theorem yc91_56 : block (columnOK true (flip 91) yv91 ws angular91) 56 1 = true := by decide +kernel
theorem yc91_57 : block (columnOK true (flip 91) yv91 ws angular91) 57 1 = true := by decide +kernel
theorem yc91_58 : block (columnOK true (flip 91) yv91 ws angular91) 58 1 = true := by decide +kernel
theorem yc91_59 : block (columnOK true (flip 91) yv91 ws angular91) 59 1 = true := by decide +kernel
theorem yc91_60 : block (columnOK true (flip 91) yv91 ws angular91) 60 1 = true := by decide +kernel
theorem yc91 : every (columnOK true (flip 91) yv91 ws angular91) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc91_0 yc91_1 rfl rfl) yc91_2 rfl rfl) yc91_3 rfl rfl) yc91_4 rfl rfl) yc91_5 rfl rfl) yc91_6 rfl rfl) yc91_7 rfl rfl) yc91_8 rfl rfl) yc91_9 rfl rfl) yc91_10 rfl rfl) yc91_11 rfl rfl) yc91_12 rfl rfl) yc91_13 rfl rfl) yc91_14 rfl rfl) yc91_15 rfl rfl) yc91_16 rfl rfl) yc91_17 rfl rfl) yc91_18 rfl rfl) yc91_19 rfl rfl) yc91_20 rfl rfl) yc91_21 rfl rfl) yc91_22 rfl rfl) yc91_23 rfl rfl) yc91_24 rfl rfl) yc91_25 rfl rfl) yc91_26 rfl rfl) yc91_27 rfl rfl) yc91_28 rfl rfl) yc91_29 rfl rfl) yc91_30 rfl rfl) yc91_31 rfl rfl) yc91_32 rfl rfl) yc91_33 rfl rfl) yc91_34 rfl rfl) yc91_35 rfl rfl) yc91_36 rfl rfl) yc91_37 rfl rfl) yc91_38 rfl rfl) yc91_39 rfl rfl) yc91_40 rfl rfl) yc91_41 rfl rfl) yc91_42 rfl rfl) yc91_43 rfl rfl) yc91_44 rfl rfl) yc91_45 rfl rfl) yc91_46 rfl rfl) yc91_47 rfl rfl) yc91_48 rfl rfl) yc91_49 rfl rfl) yc91_50 rfl rfl) yc91_51 rfl rfl) yc91_52 rfl rfl) yc91_53 rfl rfl) yc91_54 rfl rfl) yc91_55 rfl rfl) yc91_56 rfl rfl) yc91_57 rfl rfl) yc91_58 rfl rfl) yc91_59 rfl rfl) yc91_60 rfl rfl)
theorem yl91 : link 1026 true (flip 91) (read b91) yv91 ws angular91 = true :=
  linkFull yt91 yc91 (by decide +kernel)
theorem mid91 : intermediateOK angular91 = true := by decide +kernel
theorem yc188_0 : block (columnOK true (flip 188) yv91 ws angular188) 0 1 = true := by decide +kernel
theorem yc188_1 : block (columnOK true (flip 188) yv91 ws angular188) 1 1 = true := by decide +kernel
theorem yc188_2 : block (columnOK true (flip 188) yv91 ws angular188) 2 1 = true := by decide +kernel
theorem yc188_3 : block (columnOK true (flip 188) yv91 ws angular188) 3 1 = true := by decide +kernel
theorem yc188_4 : block (columnOK true (flip 188) yv91 ws angular188) 4 1 = true := by decide +kernel
theorem yc188_5 : block (columnOK true (flip 188) yv91 ws angular188) 5 1 = true := by decide +kernel
theorem yc188_6 : block (columnOK true (flip 188) yv91 ws angular188) 6 1 = true := by decide +kernel
theorem yc188_7 : block (columnOK true (flip 188) yv91 ws angular188) 7 1 = true := by decide +kernel
theorem yc188_8 : block (columnOK true (flip 188) yv91 ws angular188) 8 1 = true := by decide +kernel
theorem yc188_9 : block (columnOK true (flip 188) yv91 ws angular188) 9 1 = true := by decide +kernel
theorem yc188_10 : block (columnOK true (flip 188) yv91 ws angular188) 10 1 = true := by decide +kernel
theorem yc188_11 : block (columnOK true (flip 188) yv91 ws angular188) 11 1 = true := by decide +kernel
theorem yc188_12 : block (columnOK true (flip 188) yv91 ws angular188) 12 1 = true := by decide +kernel
theorem yc188_13 : block (columnOK true (flip 188) yv91 ws angular188) 13 1 = true := by decide +kernel
theorem yc188_14 : block (columnOK true (flip 188) yv91 ws angular188) 14 1 = true := by decide +kernel
theorem yc188_15 : block (columnOK true (flip 188) yv91 ws angular188) 15 1 = true := by decide +kernel
theorem yc188_16 : block (columnOK true (flip 188) yv91 ws angular188) 16 1 = true := by decide +kernel
theorem yc188_17 : block (columnOK true (flip 188) yv91 ws angular188) 17 1 = true := by decide +kernel
theorem yc188_18 : block (columnOK true (flip 188) yv91 ws angular188) 18 1 = true := by decide +kernel
theorem yc188_19 : block (columnOK true (flip 188) yv91 ws angular188) 19 1 = true := by decide +kernel
theorem yc188_20 : block (columnOK true (flip 188) yv91 ws angular188) 20 1 = true := by decide +kernel
theorem yc188_21 : block (columnOK true (flip 188) yv91 ws angular188) 21 1 = true := by decide +kernel
theorem yc188_22 : block (columnOK true (flip 188) yv91 ws angular188) 22 1 = true := by decide +kernel
theorem yc188_23 : block (columnOK true (flip 188) yv91 ws angular188) 23 1 = true := by decide +kernel
theorem yc188_24 : block (columnOK true (flip 188) yv91 ws angular188) 24 1 = true := by decide +kernel
theorem yc188_25 : block (columnOK true (flip 188) yv91 ws angular188) 25 1 = true := by decide +kernel
theorem yc188_26 : block (columnOK true (flip 188) yv91 ws angular188) 26 1 = true := by decide +kernel
theorem yc188_27 : block (columnOK true (flip 188) yv91 ws angular188) 27 1 = true := by decide +kernel
theorem yc188_28 : block (columnOK true (flip 188) yv91 ws angular188) 28 1 = true := by decide +kernel
theorem yc188_29 : block (columnOK true (flip 188) yv91 ws angular188) 29 1 = true := by decide +kernel
theorem yc188_30 : block (columnOK true (flip 188) yv91 ws angular188) 30 1 = true := by decide +kernel
theorem yc188_31 : block (columnOK true (flip 188) yv91 ws angular188) 31 1 = true := by decide +kernel
theorem yc188_32 : block (columnOK true (flip 188) yv91 ws angular188) 32 1 = true := by decide +kernel
theorem yc188_33 : block (columnOK true (flip 188) yv91 ws angular188) 33 1 = true := by decide +kernel
theorem yc188_34 : block (columnOK true (flip 188) yv91 ws angular188) 34 1 = true := by decide +kernel
theorem yc188_35 : block (columnOK true (flip 188) yv91 ws angular188) 35 1 = true := by decide +kernel
theorem yc188_36 : block (columnOK true (flip 188) yv91 ws angular188) 36 1 = true := by decide +kernel
theorem yc188_37 : block (columnOK true (flip 188) yv91 ws angular188) 37 1 = true := by decide +kernel
theorem yc188_38 : block (columnOK true (flip 188) yv91 ws angular188) 38 1 = true := by decide +kernel
theorem yc188_39 : block (columnOK true (flip 188) yv91 ws angular188) 39 1 = true := by decide +kernel
theorem yc188_40 : block (columnOK true (flip 188) yv91 ws angular188) 40 1 = true := by decide +kernel
theorem yc188_41 : block (columnOK true (flip 188) yv91 ws angular188) 41 1 = true := by decide +kernel
theorem yc188_42 : block (columnOK true (flip 188) yv91 ws angular188) 42 1 = true := by decide +kernel
theorem yc188_43 : block (columnOK true (flip 188) yv91 ws angular188) 43 1 = true := by decide +kernel
theorem yc188_44 : block (columnOK true (flip 188) yv91 ws angular188) 44 1 = true := by decide +kernel
theorem yc188_45 : block (columnOK true (flip 188) yv91 ws angular188) 45 1 = true := by decide +kernel
theorem yc188_46 : block (columnOK true (flip 188) yv91 ws angular188) 46 1 = true := by decide +kernel
theorem yc188_47 : block (columnOK true (flip 188) yv91 ws angular188) 47 1 = true := by decide +kernel
theorem yc188_48 : block (columnOK true (flip 188) yv91 ws angular188) 48 1 = true := by decide +kernel
theorem yc188_49 : block (columnOK true (flip 188) yv91 ws angular188) 49 1 = true := by decide +kernel
theorem yc188_50 : block (columnOK true (flip 188) yv91 ws angular188) 50 1 = true := by decide +kernel
theorem yc188_51 : block (columnOK true (flip 188) yv91 ws angular188) 51 1 = true := by decide +kernel
theorem yc188_52 : block (columnOK true (flip 188) yv91 ws angular188) 52 1 = true := by decide +kernel
theorem yc188_53 : block (columnOK true (flip 188) yv91 ws angular188) 53 1 = true := by decide +kernel
theorem yc188_54 : block (columnOK true (flip 188) yv91 ws angular188) 54 1 = true := by decide +kernel
theorem yc188_55 : block (columnOK true (flip 188) yv91 ws angular188) 55 1 = true := by decide +kernel
theorem yc188_56 : block (columnOK true (flip 188) yv91 ws angular188) 56 1 = true := by decide +kernel
theorem yc188_57 : block (columnOK true (flip 188) yv91 ws angular188) 57 1 = true := by decide +kernel
theorem yc188_58 : block (columnOK true (flip 188) yv91 ws angular188) 58 1 = true := by decide +kernel
theorem yc188_59 : block (columnOK true (flip 188) yv91 ws angular188) 59 1 = true := by decide +kernel
theorem yc188_60 : block (columnOK true (flip 188) yv91 ws angular188) 60 1 = true := by decide +kernel
theorem yc188 : every (columnOK true (flip 188) yv91 ws angular188) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) yc188_0 yc188_1 rfl rfl) yc188_2 rfl rfl) yc188_3 rfl rfl) yc188_4 rfl rfl) yc188_5 rfl rfl) yc188_6 rfl rfl) yc188_7 rfl rfl) yc188_8 rfl rfl) yc188_9 rfl rfl) yc188_10 rfl rfl) yc188_11 rfl rfl) yc188_12 rfl rfl) yc188_13 rfl rfl) yc188_14 rfl rfl) yc188_15 rfl rfl) yc188_16 rfl rfl) yc188_17 rfl rfl) yc188_18 rfl rfl) yc188_19 rfl rfl) yc188_20 rfl rfl) yc188_21 rfl rfl) yc188_22 rfl rfl) yc188_23 rfl rfl) yc188_24 rfl rfl) yc188_25 rfl rfl) yc188_26 rfl rfl) yc188_27 rfl rfl) yc188_28 rfl rfl) yc188_29 rfl rfl) yc188_30 rfl rfl) yc188_31 rfl rfl) yc188_32 rfl rfl) yc188_33 rfl rfl) yc188_34 rfl rfl) yc188_35 rfl rfl) yc188_36 rfl rfl) yc188_37 rfl rfl) yc188_38 rfl rfl) yc188_39 rfl rfl) yc188_40 rfl rfl) yc188_41 rfl rfl) yc188_42 rfl rfl) yc188_43 rfl rfl) yc188_44 rfl rfl) yc188_45 rfl rfl) yc188_46 rfl rfl) yc188_47 rfl rfl) yc188_48 rfl rfl) yc188_49 rfl rfl) yc188_50 rfl rfl) yc188_51 rfl rfl) yc188_52 rfl rfl) yc188_53 rfl rfl) yc188_54 rfl rfl) yc188_55 rfl rfl) yc188_56 rfl rfl) yc188_57 rfl rfl) yc188_58 rfl rfl) yc188_59 rfl rfl) yc188_60 rfl rfl)
theorem yl188 : link 1026 true (flip 188) (read b91) yv91 ws angular188 = true :=
  linkFull yt91 yc188 (by decide +kernel)
theorem mid188 : intermediateOK angular188 = true := by decide +kernel
