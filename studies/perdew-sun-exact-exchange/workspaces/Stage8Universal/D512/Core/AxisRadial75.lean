import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x75 : Data := xTaylor 75
theorem xr75_0 : block (radChecks 75 x75) 0 80 = true := radBlock_to_block 75 x75 0 80 (by decide +kernel)
theorem xr75_1 : block (radChecks 75 x75) 80 80 = true := radBlock_to_block 75 x75 80 80 (by decide +kernel)
theorem xr75_2 : block (radChecks 75 x75) 160 80 = true := radBlock_to_block 75 x75 160 80 (by decide +kernel)
theorem xr75_3 : block (radChecks 75 x75) 240 80 = true := radBlock_to_block 75 x75 240 80 (by decide +kernel)
theorem xr75_4 : block (radChecks 75 x75) 320 80 = true := radBlock_to_block 75 x75 320 80 (by decide +kernel)
theorem xr75_5 : block (radChecks 75 x75) 400 80 = true := radBlock_to_block 75 x75 400 80 (by decide +kernel)
theorem xr75_6 : block (radChecks 75 x75) 480 80 = true := radBlock_to_block 75 x75 480 80 (by decide +kernel)
theorem xr75_7 : block (radChecks 75 x75) 560 80 = true := radBlock_to_block 75 x75 560 80 (by decide +kernel)
theorem xr75_8 : block (radChecks 75 x75) 640 80 = true := radBlock_to_block 75 x75 640 80 (by decide +kernel)
theorem xr75_9 : block (radChecks 75 x75) 720 80 = true := radBlock_to_block 75 x75 720 80 (by decide +kernel)
theorem xr75_10 : block (radChecks 75 x75) 800 80 = true := radBlock_to_block 75 x75 800 80 (by decide +kernel)
theorem xr75_11 : block (radChecks 75 x75) 880 80 = true := radBlock_to_block 75 x75 880 80 (by decide +kernel)
theorem xr75_12 : block (radChecks 75 x75) 960 65 = true := radBlock_to_block 75 x75 960 65 (by decide +kernel)
theorem xr75 : radialOK (xcell 75) (read x75) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr75_0 xr75_1 rfl rfl) xr75_2 rfl rfl) xr75_3 rfl rfl) xr75_4 rfl rfl) xr75_5 rfl rfl) xr75_6 rfl rfl) xr75_7 rfl rfl) xr75_8 rfl rfl) xr75_9 rfl rfl) xr75_10 rfl rfl) xr75_11 rfl rfl) xr75_12 rfl rfl) (by decide +kernel)

def xv75 : PackedRows := xPacked 75
theorem xt75_0 : block (taylorOK (evenRows (read x75)) xv75) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 0 65 (by decide +kernel)
theorem xt75_1 : block (taylorOK (evenRows (read x75)) xv75) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 65 65 (by decide +kernel)
theorem xt75_2 : block (taylorOK (evenRows (read x75)) xv75) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 130 65 (by decide +kernel)
theorem xt75_3 : block (taylorOK (evenRows (read x75)) xv75) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 195 65 (by decide +kernel)
theorem xt75_4 : block (taylorOK (evenRows (read x75)) xv75) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 260 65 (by decide +kernel)
theorem xt75_5 : block (taylorOK (evenRows (read x75)) xv75) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 325 65 (by decide +kernel)
theorem xt75_6 : block (taylorOK (evenRows (read x75)) xv75) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 390 65 (by decide +kernel)
theorem xt75_7 : block (taylorOK (evenRows (read x75)) xv75) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x75 xv75 455 59 (by decide +kernel)
theorem xt75 : every (taylorOK (evenRows (read x75)) xv75) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt75_0 xt75_1 rfl rfl) xt75_2 rfl rfl) xt75_3 rfl rfl) xt75_4 rfl rfl) xt75_5 rfl rfl) xt75_6 rfl rfl) xt75_7 rfl rfl)
theorem xc75_0 : block (columnOK false false xv75 ws radial75) 0 1 = true := by decide +kernel
theorem xc75_1 : block (columnOK false false xv75 ws radial75) 1 1 = true := by decide +kernel
theorem xc75_2 : block (columnOK false false xv75 ws radial75) 2 1 = true := by decide +kernel
theorem xc75_3 : block (columnOK false false xv75 ws radial75) 3 1 = true := by decide +kernel
theorem xc75_4 : block (columnOK false false xv75 ws radial75) 4 1 = true := by decide +kernel
theorem xc75_5 : block (columnOK false false xv75 ws radial75) 5 1 = true := by decide +kernel
theorem xc75_6 : block (columnOK false false xv75 ws radial75) 6 1 = true := by decide +kernel
theorem xc75_7 : block (columnOK false false xv75 ws radial75) 7 1 = true := by decide +kernel
theorem xc75_8 : block (columnOK false false xv75 ws radial75) 8 1 = true := by decide +kernel
theorem xc75_9 : block (columnOK false false xv75 ws radial75) 9 1 = true := by decide +kernel
theorem xc75_10 : block (columnOK false false xv75 ws radial75) 10 1 = true := by decide +kernel
theorem xc75_11 : block (columnOK false false xv75 ws radial75) 11 1 = true := by decide +kernel
theorem xc75_12 : block (columnOK false false xv75 ws radial75) 12 1 = true := by decide +kernel
theorem xc75_13 : block (columnOK false false xv75 ws radial75) 13 1 = true := by decide +kernel
theorem xc75_14 : block (columnOK false false xv75 ws radial75) 14 1 = true := by decide +kernel
theorem xc75_15 : block (columnOK false false xv75 ws radial75) 15 1 = true := by decide +kernel
theorem xc75_16 : block (columnOK false false xv75 ws radial75) 16 1 = true := by decide +kernel
theorem xc75_17 : block (columnOK false false xv75 ws radial75) 17 1 = true := by decide +kernel
theorem xc75_18 : block (columnOK false false xv75 ws radial75) 18 1 = true := by decide +kernel
theorem xc75_19 : block (columnOK false false xv75 ws radial75) 19 1 = true := by decide +kernel
theorem xc75_20 : block (columnOK false false xv75 ws radial75) 20 1 = true := by decide +kernel
theorem xc75_21 : block (columnOK false false xv75 ws radial75) 21 1 = true := by decide +kernel
theorem xc75_22 : block (columnOK false false xv75 ws radial75) 22 1 = true := by decide +kernel
theorem xc75_23 : block (columnOK false false xv75 ws radial75) 23 1 = true := by decide +kernel
theorem xc75_24 : block (columnOK false false xv75 ws radial75) 24 1 = true := by decide +kernel
theorem xc75_25 : block (columnOK false false xv75 ws radial75) 25 1 = true := by decide +kernel
theorem xc75_26 : block (columnOK false false xv75 ws radial75) 26 1 = true := by decide +kernel
theorem xc75_27 : block (columnOK false false xv75 ws radial75) 27 1 = true := by decide +kernel
theorem xc75_28 : block (columnOK false false xv75 ws radial75) 28 1 = true := by decide +kernel
theorem xc75_29 : block (columnOK false false xv75 ws radial75) 29 1 = true := by decide +kernel
theorem xc75_30 : block (columnOK false false xv75 ws radial75) 30 1 = true := by decide +kernel
theorem xc75_31 : block (columnOK false false xv75 ws radial75) 31 1 = true := by decide +kernel
theorem xc75_32 : block (columnOK false false xv75 ws radial75) 32 1 = true := by decide +kernel
theorem xc75_33 : block (columnOK false false xv75 ws radial75) 33 1 = true := by decide +kernel
theorem xc75_34 : block (columnOK false false xv75 ws radial75) 34 1 = true := by decide +kernel
theorem xc75_35 : block (columnOK false false xv75 ws radial75) 35 1 = true := by decide +kernel
theorem xc75_36 : block (columnOK false false xv75 ws radial75) 36 1 = true := by decide +kernel
theorem xc75_37 : block (columnOK false false xv75 ws radial75) 37 1 = true := by decide +kernel
theorem xc75_38 : block (columnOK false false xv75 ws radial75) 38 1 = true := by decide +kernel
theorem xc75_39 : block (columnOK false false xv75 ws radial75) 39 1 = true := by decide +kernel
theorem xc75_40 : block (columnOK false false xv75 ws radial75) 40 1 = true := by decide +kernel
theorem xc75_41 : block (columnOK false false xv75 ws radial75) 41 1 = true := by decide +kernel
theorem xc75_42 : block (columnOK false false xv75 ws radial75) 42 1 = true := by decide +kernel
theorem xc75_43 : block (columnOK false false xv75 ws radial75) 43 1 = true := by decide +kernel
theorem xc75_44 : block (columnOK false false xv75 ws radial75) 44 1 = true := by decide +kernel
theorem xc75_45 : block (columnOK false false xv75 ws radial75) 45 1 = true := by decide +kernel
theorem xc75_46 : block (columnOK false false xv75 ws radial75) 46 1 = true := by decide +kernel
theorem xc75_47 : block (columnOK false false xv75 ws radial75) 47 1 = true := by decide +kernel
theorem xc75_48 : block (columnOK false false xv75 ws radial75) 48 1 = true := by decide +kernel
theorem xc75_49 : block (columnOK false false xv75 ws radial75) 49 1 = true := by decide +kernel
theorem xc75_50 : block (columnOK false false xv75 ws radial75) 50 1 = true := by decide +kernel
theorem xc75_51 : block (columnOK false false xv75 ws radial75) 51 1 = true := by decide +kernel
theorem xc75_52 : block (columnOK false false xv75 ws radial75) 52 1 = true := by decide +kernel
theorem xc75_53 : block (columnOK false false xv75 ws radial75) 53 1 = true := by decide +kernel
theorem xc75_54 : block (columnOK false false xv75 ws radial75) 54 1 = true := by decide +kernel
theorem xc75_55 : block (columnOK false false xv75 ws radial75) 55 1 = true := by decide +kernel
theorem xc75_56 : block (columnOK false false xv75 ws radial75) 56 1 = true := by decide +kernel
theorem xc75_57 : block (columnOK false false xv75 ws radial75) 57 1 = true := by decide +kernel
theorem xc75_58 : block (columnOK false false xv75 ws radial75) 58 1 = true := by decide +kernel
theorem xc75_59 : block (columnOK false false xv75 ws radial75) 59 1 = true := by decide +kernel
theorem xc75_60 : block (columnOK false false xv75 ws radial75) 60 1 = true := by decide +kernel
theorem xc75 : every (columnOK false false xv75 ws radial75) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc75_0 xc75_1 rfl rfl) xc75_2 rfl rfl) xc75_3 rfl rfl) xc75_4 rfl rfl) xc75_5 rfl rfl) xc75_6 rfl rfl) xc75_7 rfl rfl) xc75_8 rfl rfl) xc75_9 rfl rfl) xc75_10 rfl rfl) xc75_11 rfl rfl) xc75_12 rfl rfl) xc75_13 rfl rfl) xc75_14 rfl rfl) xc75_15 rfl rfl) xc75_16 rfl rfl) xc75_17 rfl rfl) xc75_18 rfl rfl) xc75_19 rfl rfl) xc75_20 rfl rfl) xc75_21 rfl rfl) xc75_22 rfl rfl) xc75_23 rfl rfl) xc75_24 rfl rfl) xc75_25 rfl rfl) xc75_26 rfl rfl) xc75_27 rfl rfl) xc75_28 rfl rfl) xc75_29 rfl rfl) xc75_30 rfl rfl) xc75_31 rfl rfl) xc75_32 rfl rfl) xc75_33 rfl rfl) xc75_34 rfl rfl) xc75_35 rfl rfl) xc75_36 rfl rfl) xc75_37 rfl rfl) xc75_38 rfl rfl) xc75_39 rfl rfl) xc75_40 rfl rfl) xc75_41 rfl rfl) xc75_42 rfl rfl) xc75_43 rfl rfl) xc75_44 rfl rfl) xc75_45 rfl rfl) xc75_46 rfl rfl) xc75_47 rfl rfl) xc75_48 rfl rfl) xc75_49 rfl rfl) xc75_50 rfl rfl) xc75_51 rfl rfl) xc75_52 rfl rfl) xc75_53 rfl rfl) xc75_54 rfl rfl) xc75_55 rfl rfl) xc75_56 rfl rfl) xc75_57 rfl rfl) xc75_58 rfl rfl) xc75_59 rfl rfl) xc75_60 rfl rfl)
theorem xl75 : link 514 false false (evenRows (read x75)) xv75 ws radial75 = true :=
  linkFull xt75 xc75 (by decide +kernel)
