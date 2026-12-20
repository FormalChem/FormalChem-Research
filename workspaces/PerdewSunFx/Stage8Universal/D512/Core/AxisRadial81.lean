import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x81 : Data := xTaylor 81
theorem xr81_0 : block (radChecks 81 x81) 0 80 = true := radBlock_to_block 81 x81 0 80 (by decide +kernel)
theorem xr81_1 : block (radChecks 81 x81) 80 80 = true := radBlock_to_block 81 x81 80 80 (by decide +kernel)
theorem xr81_2 : block (radChecks 81 x81) 160 80 = true := radBlock_to_block 81 x81 160 80 (by decide +kernel)
theorem xr81_3 : block (radChecks 81 x81) 240 80 = true := radBlock_to_block 81 x81 240 80 (by decide +kernel)
theorem xr81_4 : block (radChecks 81 x81) 320 80 = true := radBlock_to_block 81 x81 320 80 (by decide +kernel)
theorem xr81_5 : block (radChecks 81 x81) 400 80 = true := radBlock_to_block 81 x81 400 80 (by decide +kernel)
theorem xr81_6 : block (radChecks 81 x81) 480 80 = true := radBlock_to_block 81 x81 480 80 (by decide +kernel)
theorem xr81_7 : block (radChecks 81 x81) 560 80 = true := radBlock_to_block 81 x81 560 80 (by decide +kernel)
theorem xr81_8 : block (radChecks 81 x81) 640 80 = true := radBlock_to_block 81 x81 640 80 (by decide +kernel)
theorem xr81_9 : block (radChecks 81 x81) 720 80 = true := radBlock_to_block 81 x81 720 80 (by decide +kernel)
theorem xr81_10 : block (radChecks 81 x81) 800 80 = true := radBlock_to_block 81 x81 800 80 (by decide +kernel)
theorem xr81_11 : block (radChecks 81 x81) 880 80 = true := radBlock_to_block 81 x81 880 80 (by decide +kernel)
theorem xr81_12 : block (radChecks 81 x81) 960 65 = true := radBlock_to_block 81 x81 960 65 (by decide +kernel)
theorem xr81 : radialOK (xcell 81) (read x81) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr81_0 xr81_1 rfl rfl) xr81_2 rfl rfl) xr81_3 rfl rfl) xr81_4 rfl rfl) xr81_5 rfl rfl) xr81_6 rfl rfl) xr81_7 rfl rfl) xr81_8 rfl rfl) xr81_9 rfl rfl) xr81_10 rfl rfl) xr81_11 rfl rfl) xr81_12 rfl rfl) (by decide +kernel)

def xv81 : PackedRows := xPacked 81
theorem xt81_0 : block (taylorOK (evenRows (read x81)) xv81) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 0 65 (by decide +kernel)
theorem xt81_1 : block (taylorOK (evenRows (read x81)) xv81) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 65 65 (by decide +kernel)
theorem xt81_2 : block (taylorOK (evenRows (read x81)) xv81) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 130 65 (by decide +kernel)
theorem xt81_3 : block (taylorOK (evenRows (read x81)) xv81) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 195 65 (by decide +kernel)
theorem xt81_4 : block (taylorOK (evenRows (read x81)) xv81) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 260 65 (by decide +kernel)
theorem xt81_5 : block (taylorOK (evenRows (read x81)) xv81) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 325 65 (by decide +kernel)
theorem xt81_6 : block (taylorOK (evenRows (read x81)) xv81) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 390 65 (by decide +kernel)
theorem xt81_7 : block (taylorOK (evenRows (read x81)) xv81) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x81 xv81 455 59 (by decide +kernel)
theorem xt81 : every (taylorOK (evenRows (read x81)) xv81) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt81_0 xt81_1 rfl rfl) xt81_2 rfl rfl) xt81_3 rfl rfl) xt81_4 rfl rfl) xt81_5 rfl rfl) xt81_6 rfl rfl) xt81_7 rfl rfl)
theorem xc81_0 : block (columnOK false false xv81 ws radial81) 0 1 = true := by decide +kernel
theorem xc81_1 : block (columnOK false false xv81 ws radial81) 1 1 = true := by decide +kernel
theorem xc81_2 : block (columnOK false false xv81 ws radial81) 2 1 = true := by decide +kernel
theorem xc81_3 : block (columnOK false false xv81 ws radial81) 3 1 = true := by decide +kernel
theorem xc81_4 : block (columnOK false false xv81 ws radial81) 4 1 = true := by decide +kernel
theorem xc81_5 : block (columnOK false false xv81 ws radial81) 5 1 = true := by decide +kernel
theorem xc81_6 : block (columnOK false false xv81 ws radial81) 6 1 = true := by decide +kernel
theorem xc81_7 : block (columnOK false false xv81 ws radial81) 7 1 = true := by decide +kernel
theorem xc81_8 : block (columnOK false false xv81 ws radial81) 8 1 = true := by decide +kernel
theorem xc81_9 : block (columnOK false false xv81 ws radial81) 9 1 = true := by decide +kernel
theorem xc81_10 : block (columnOK false false xv81 ws radial81) 10 1 = true := by decide +kernel
theorem xc81_11 : block (columnOK false false xv81 ws radial81) 11 1 = true := by decide +kernel
theorem xc81_12 : block (columnOK false false xv81 ws radial81) 12 1 = true := by decide +kernel
theorem xc81_13 : block (columnOK false false xv81 ws radial81) 13 1 = true := by decide +kernel
theorem xc81_14 : block (columnOK false false xv81 ws radial81) 14 1 = true := by decide +kernel
theorem xc81_15 : block (columnOK false false xv81 ws radial81) 15 1 = true := by decide +kernel
theorem xc81_16 : block (columnOK false false xv81 ws radial81) 16 1 = true := by decide +kernel
theorem xc81_17 : block (columnOK false false xv81 ws radial81) 17 1 = true := by decide +kernel
theorem xc81_18 : block (columnOK false false xv81 ws radial81) 18 1 = true := by decide +kernel
theorem xc81_19 : block (columnOK false false xv81 ws radial81) 19 1 = true := by decide +kernel
theorem xc81_20 : block (columnOK false false xv81 ws radial81) 20 1 = true := by decide +kernel
theorem xc81_21 : block (columnOK false false xv81 ws radial81) 21 1 = true := by decide +kernel
theorem xc81_22 : block (columnOK false false xv81 ws radial81) 22 1 = true := by decide +kernel
theorem xc81_23 : block (columnOK false false xv81 ws radial81) 23 1 = true := by decide +kernel
theorem xc81_24 : block (columnOK false false xv81 ws radial81) 24 1 = true := by decide +kernel
theorem xc81_25 : block (columnOK false false xv81 ws radial81) 25 1 = true := by decide +kernel
theorem xc81_26 : block (columnOK false false xv81 ws radial81) 26 1 = true := by decide +kernel
theorem xc81_27 : block (columnOK false false xv81 ws radial81) 27 1 = true := by decide +kernel
theorem xc81_28 : block (columnOK false false xv81 ws radial81) 28 1 = true := by decide +kernel
theorem xc81_29 : block (columnOK false false xv81 ws radial81) 29 1 = true := by decide +kernel
theorem xc81_30 : block (columnOK false false xv81 ws radial81) 30 1 = true := by decide +kernel
theorem xc81_31 : block (columnOK false false xv81 ws radial81) 31 1 = true := by decide +kernel
theorem xc81_32 : block (columnOK false false xv81 ws radial81) 32 1 = true := by decide +kernel
theorem xc81_33 : block (columnOK false false xv81 ws radial81) 33 1 = true := by decide +kernel
theorem xc81_34 : block (columnOK false false xv81 ws radial81) 34 1 = true := by decide +kernel
theorem xc81_35 : block (columnOK false false xv81 ws radial81) 35 1 = true := by decide +kernel
theorem xc81_36 : block (columnOK false false xv81 ws radial81) 36 1 = true := by decide +kernel
theorem xc81_37 : block (columnOK false false xv81 ws radial81) 37 1 = true := by decide +kernel
theorem xc81_38 : block (columnOK false false xv81 ws radial81) 38 1 = true := by decide +kernel
theorem xc81_39 : block (columnOK false false xv81 ws radial81) 39 1 = true := by decide +kernel
theorem xc81_40 : block (columnOK false false xv81 ws radial81) 40 1 = true := by decide +kernel
theorem xc81_41 : block (columnOK false false xv81 ws radial81) 41 1 = true := by decide +kernel
theorem xc81_42 : block (columnOK false false xv81 ws radial81) 42 1 = true := by decide +kernel
theorem xc81_43 : block (columnOK false false xv81 ws radial81) 43 1 = true := by decide +kernel
theorem xc81_44 : block (columnOK false false xv81 ws radial81) 44 1 = true := by decide +kernel
theorem xc81_45 : block (columnOK false false xv81 ws radial81) 45 1 = true := by decide +kernel
theorem xc81_46 : block (columnOK false false xv81 ws radial81) 46 1 = true := by decide +kernel
theorem xc81_47 : block (columnOK false false xv81 ws radial81) 47 1 = true := by decide +kernel
theorem xc81_48 : block (columnOK false false xv81 ws radial81) 48 1 = true := by decide +kernel
theorem xc81_49 : block (columnOK false false xv81 ws radial81) 49 1 = true := by decide +kernel
theorem xc81_50 : block (columnOK false false xv81 ws radial81) 50 1 = true := by decide +kernel
theorem xc81_51 : block (columnOK false false xv81 ws radial81) 51 1 = true := by decide +kernel
theorem xc81_52 : block (columnOK false false xv81 ws radial81) 52 1 = true := by decide +kernel
theorem xc81_53 : block (columnOK false false xv81 ws radial81) 53 1 = true := by decide +kernel
theorem xc81_54 : block (columnOK false false xv81 ws radial81) 54 1 = true := by decide +kernel
theorem xc81_55 : block (columnOK false false xv81 ws radial81) 55 1 = true := by decide +kernel
theorem xc81_56 : block (columnOK false false xv81 ws radial81) 56 1 = true := by decide +kernel
theorem xc81_57 : block (columnOK false false xv81 ws radial81) 57 1 = true := by decide +kernel
theorem xc81_58 : block (columnOK false false xv81 ws radial81) 58 1 = true := by decide +kernel
theorem xc81_59 : block (columnOK false false xv81 ws radial81) 59 1 = true := by decide +kernel
theorem xc81_60 : block (columnOK false false xv81 ws radial81) 60 1 = true := by decide +kernel
theorem xc81 : every (columnOK false false xv81 ws radial81) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc81_0 xc81_1 rfl rfl) xc81_2 rfl rfl) xc81_3 rfl rfl) xc81_4 rfl rfl) xc81_5 rfl rfl) xc81_6 rfl rfl) xc81_7 rfl rfl) xc81_8 rfl rfl) xc81_9 rfl rfl) xc81_10 rfl rfl) xc81_11 rfl rfl) xc81_12 rfl rfl) xc81_13 rfl rfl) xc81_14 rfl rfl) xc81_15 rfl rfl) xc81_16 rfl rfl) xc81_17 rfl rfl) xc81_18 rfl rfl) xc81_19 rfl rfl) xc81_20 rfl rfl) xc81_21 rfl rfl) xc81_22 rfl rfl) xc81_23 rfl rfl) xc81_24 rfl rfl) xc81_25 rfl rfl) xc81_26 rfl rfl) xc81_27 rfl rfl) xc81_28 rfl rfl) xc81_29 rfl rfl) xc81_30 rfl rfl) xc81_31 rfl rfl) xc81_32 rfl rfl) xc81_33 rfl rfl) xc81_34 rfl rfl) xc81_35 rfl rfl) xc81_36 rfl rfl) xc81_37 rfl rfl) xc81_38 rfl rfl) xc81_39 rfl rfl) xc81_40 rfl rfl) xc81_41 rfl rfl) xc81_42 rfl rfl) xc81_43 rfl rfl) xc81_44 rfl rfl) xc81_45 rfl rfl) xc81_46 rfl rfl) xc81_47 rfl rfl) xc81_48 rfl rfl) xc81_49 rfl rfl) xc81_50 rfl rfl) xc81_51 rfl rfl) xc81_52 rfl rfl) xc81_53 rfl rfl) xc81_54 rfl rfl) xc81_55 rfl rfl) xc81_56 rfl rfl) xc81_57 rfl rfl) xc81_58 rfl rfl) xc81_59 rfl rfl) xc81_60 rfl rfl)
theorem xl81 : link 514 false false (evenRows (read x81)) xv81 ws radial81 = true :=
  linkFull xt81 xc81 (by decide +kernel)
