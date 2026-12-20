import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x0 : Data := xTaylor 0
theorem xr0_0 : block (radChecks 0 x0) 0 80 = true := radBlock_to_block 0 x0 0 80 (by decide +kernel)
theorem xr0_1 : block (radChecks 0 x0) 80 80 = true := radBlock_to_block 0 x0 80 80 (by decide +kernel)
theorem xr0_2 : block (radChecks 0 x0) 160 80 = true := radBlock_to_block 0 x0 160 80 (by decide +kernel)
theorem xr0_3 : block (radChecks 0 x0) 240 80 = true := radBlock_to_block 0 x0 240 80 (by decide +kernel)
theorem xr0_4 : block (radChecks 0 x0) 320 80 = true := radBlock_to_block 0 x0 320 80 (by decide +kernel)
theorem xr0_5 : block (radChecks 0 x0) 400 80 = true := radBlock_to_block 0 x0 400 80 (by decide +kernel)
theorem xr0_6 : block (radChecks 0 x0) 480 80 = true := radBlock_to_block 0 x0 480 80 (by decide +kernel)
theorem xr0_7 : block (radChecks 0 x0) 560 80 = true := radBlock_to_block 0 x0 560 80 (by decide +kernel)
theorem xr0_8 : block (radChecks 0 x0) 640 80 = true := radBlock_to_block 0 x0 640 80 (by decide +kernel)
theorem xr0_9 : block (radChecks 0 x0) 720 80 = true := radBlock_to_block 0 x0 720 80 (by decide +kernel)
theorem xr0_10 : block (radChecks 0 x0) 800 80 = true := radBlock_to_block 0 x0 800 80 (by decide +kernel)
theorem xr0_11 : block (radChecks 0 x0) 880 80 = true := radBlock_to_block 0 x0 880 80 (by decide +kernel)
theorem xr0_12 : block (radChecks 0 x0) 960 65 = true := radBlock_to_block 0 x0 960 65 (by decide +kernel)
theorem xr0 : radialOK (xcell 0) (read x0) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr0_0 xr0_1 rfl rfl) xr0_2 rfl rfl) xr0_3 rfl rfl) xr0_4 rfl rfl) xr0_5 rfl rfl) xr0_6 rfl rfl) xr0_7 rfl rfl) xr0_8 rfl rfl) xr0_9 rfl rfl) xr0_10 rfl rfl) xr0_11 rfl rfl) xr0_12 rfl rfl) (by decide +kernel)

def xv0 : PackedRows := xPacked 0
theorem xt0_0 : block (taylorOK (evenRows (read x0)) xv0) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 0 65 (by decide +kernel)
theorem xt0_1 : block (taylorOK (evenRows (read x0)) xv0) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 65 65 (by decide +kernel)
theorem xt0_2 : block (taylorOK (evenRows (read x0)) xv0) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 130 65 (by decide +kernel)
theorem xt0_3 : block (taylorOK (evenRows (read x0)) xv0) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 195 65 (by decide +kernel)
theorem xt0_4 : block (taylorOK (evenRows (read x0)) xv0) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 260 65 (by decide +kernel)
theorem xt0_5 : block (taylorOK (evenRows (read x0)) xv0) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 325 65 (by decide +kernel)
theorem xt0_6 : block (taylorOK (evenRows (read x0)) xv0) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 390 65 (by decide +kernel)
theorem xt0_7 : block (taylorOK (evenRows (read x0)) xv0) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x0 xv0 455 59 (by decide +kernel)
theorem xt0 : every (taylorOK (evenRows (read x0)) xv0) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt0_0 xt0_1 rfl rfl) xt0_2 rfl rfl) xt0_3 rfl rfl) xt0_4 rfl rfl) xt0_5 rfl rfl) xt0_6 rfl rfl) xt0_7 rfl rfl)
theorem xc0_0 : block (columnOK false false xv0 ws radial0) 0 1 = true := by decide +kernel
theorem xc0_1 : block (columnOK false false xv0 ws radial0) 1 1 = true := by decide +kernel
theorem xc0_2 : block (columnOK false false xv0 ws radial0) 2 1 = true := by decide +kernel
theorem xc0_3 : block (columnOK false false xv0 ws radial0) 3 1 = true := by decide +kernel
theorem xc0_4 : block (columnOK false false xv0 ws radial0) 4 1 = true := by decide +kernel
theorem xc0_5 : block (columnOK false false xv0 ws radial0) 5 1 = true := by decide +kernel
theorem xc0_6 : block (columnOK false false xv0 ws radial0) 6 1 = true := by decide +kernel
theorem xc0_7 : block (columnOK false false xv0 ws radial0) 7 1 = true := by decide +kernel
theorem xc0_8 : block (columnOK false false xv0 ws radial0) 8 1 = true := by decide +kernel
theorem xc0_9 : block (columnOK false false xv0 ws radial0) 9 1 = true := by decide +kernel
theorem xc0_10 : block (columnOK false false xv0 ws radial0) 10 1 = true := by decide +kernel
theorem xc0_11 : block (columnOK false false xv0 ws radial0) 11 1 = true := by decide +kernel
theorem xc0_12 : block (columnOK false false xv0 ws radial0) 12 1 = true := by decide +kernel
theorem xc0_13 : block (columnOK false false xv0 ws radial0) 13 1 = true := by decide +kernel
theorem xc0_14 : block (columnOK false false xv0 ws radial0) 14 1 = true := by decide +kernel
theorem xc0_15 : block (columnOK false false xv0 ws radial0) 15 1 = true := by decide +kernel
theorem xc0_16 : block (columnOK false false xv0 ws radial0) 16 1 = true := by decide +kernel
theorem xc0_17 : block (columnOK false false xv0 ws radial0) 17 1 = true := by decide +kernel
theorem xc0_18 : block (columnOK false false xv0 ws radial0) 18 1 = true := by decide +kernel
theorem xc0_19 : block (columnOK false false xv0 ws radial0) 19 1 = true := by decide +kernel
theorem xc0_20 : block (columnOK false false xv0 ws radial0) 20 1 = true := by decide +kernel
theorem xc0_21 : block (columnOK false false xv0 ws radial0) 21 1 = true := by decide +kernel
theorem xc0_22 : block (columnOK false false xv0 ws radial0) 22 1 = true := by decide +kernel
theorem xc0_23 : block (columnOK false false xv0 ws radial0) 23 1 = true := by decide +kernel
theorem xc0_24 : block (columnOK false false xv0 ws radial0) 24 1 = true := by decide +kernel
theorem xc0_25 : block (columnOK false false xv0 ws radial0) 25 1 = true := by decide +kernel
theorem xc0_26 : block (columnOK false false xv0 ws radial0) 26 1 = true := by decide +kernel
theorem xc0_27 : block (columnOK false false xv0 ws radial0) 27 1 = true := by decide +kernel
theorem xc0_28 : block (columnOK false false xv0 ws radial0) 28 1 = true := by decide +kernel
theorem xc0_29 : block (columnOK false false xv0 ws radial0) 29 1 = true := by decide +kernel
theorem xc0_30 : block (columnOK false false xv0 ws radial0) 30 1 = true := by decide +kernel
theorem xc0_31 : block (columnOK false false xv0 ws radial0) 31 1 = true := by decide +kernel
theorem xc0_32 : block (columnOK false false xv0 ws radial0) 32 1 = true := by decide +kernel
theorem xc0_33 : block (columnOK false false xv0 ws radial0) 33 1 = true := by decide +kernel
theorem xc0_34 : block (columnOK false false xv0 ws radial0) 34 1 = true := by decide +kernel
theorem xc0_35 : block (columnOK false false xv0 ws radial0) 35 1 = true := by decide +kernel
theorem xc0_36 : block (columnOK false false xv0 ws radial0) 36 1 = true := by decide +kernel
theorem xc0_37 : block (columnOK false false xv0 ws radial0) 37 1 = true := by decide +kernel
theorem xc0_38 : block (columnOK false false xv0 ws radial0) 38 1 = true := by decide +kernel
theorem xc0_39 : block (columnOK false false xv0 ws radial0) 39 1 = true := by decide +kernel
theorem xc0_40 : block (columnOK false false xv0 ws radial0) 40 1 = true := by decide +kernel
theorem xc0_41 : block (columnOK false false xv0 ws radial0) 41 1 = true := by decide +kernel
theorem xc0_42 : block (columnOK false false xv0 ws radial0) 42 1 = true := by decide +kernel
theorem xc0_43 : block (columnOK false false xv0 ws radial0) 43 1 = true := by decide +kernel
theorem xc0_44 : block (columnOK false false xv0 ws radial0) 44 1 = true := by decide +kernel
theorem xc0_45 : block (columnOK false false xv0 ws radial0) 45 1 = true := by decide +kernel
theorem xc0_46 : block (columnOK false false xv0 ws radial0) 46 1 = true := by decide +kernel
theorem xc0_47 : block (columnOK false false xv0 ws radial0) 47 1 = true := by decide +kernel
theorem xc0_48 : block (columnOK false false xv0 ws radial0) 48 1 = true := by decide +kernel
theorem xc0_49 : block (columnOK false false xv0 ws radial0) 49 1 = true := by decide +kernel
theorem xc0_50 : block (columnOK false false xv0 ws radial0) 50 1 = true := by decide +kernel
theorem xc0_51 : block (columnOK false false xv0 ws radial0) 51 1 = true := by decide +kernel
theorem xc0_52 : block (columnOK false false xv0 ws radial0) 52 1 = true := by decide +kernel
theorem xc0_53 : block (columnOK false false xv0 ws radial0) 53 1 = true := by decide +kernel
theorem xc0_54 : block (columnOK false false xv0 ws radial0) 54 1 = true := by decide +kernel
theorem xc0_55 : block (columnOK false false xv0 ws radial0) 55 1 = true := by decide +kernel
theorem xc0_56 : block (columnOK false false xv0 ws radial0) 56 1 = true := by decide +kernel
theorem xc0_57 : block (columnOK false false xv0 ws radial0) 57 1 = true := by decide +kernel
theorem xc0_58 : block (columnOK false false xv0 ws radial0) 58 1 = true := by decide +kernel
theorem xc0_59 : block (columnOK false false xv0 ws radial0) 59 1 = true := by decide +kernel
theorem xc0_60 : block (columnOK false false xv0 ws radial0) 60 1 = true := by decide +kernel
theorem xc0 : every (columnOK false false xv0 ws radial0) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc0_0 xc0_1 rfl rfl) xc0_2 rfl rfl) xc0_3 rfl rfl) xc0_4 rfl rfl) xc0_5 rfl rfl) xc0_6 rfl rfl) xc0_7 rfl rfl) xc0_8 rfl rfl) xc0_9 rfl rfl) xc0_10 rfl rfl) xc0_11 rfl rfl) xc0_12 rfl rfl) xc0_13 rfl rfl) xc0_14 rfl rfl) xc0_15 rfl rfl) xc0_16 rfl rfl) xc0_17 rfl rfl) xc0_18 rfl rfl) xc0_19 rfl rfl) xc0_20 rfl rfl) xc0_21 rfl rfl) xc0_22 rfl rfl) xc0_23 rfl rfl) xc0_24 rfl rfl) xc0_25 rfl rfl) xc0_26 rfl rfl) xc0_27 rfl rfl) xc0_28 rfl rfl) xc0_29 rfl rfl) xc0_30 rfl rfl) xc0_31 rfl rfl) xc0_32 rfl rfl) xc0_33 rfl rfl) xc0_34 rfl rfl) xc0_35 rfl rfl) xc0_36 rfl rfl) xc0_37 rfl rfl) xc0_38 rfl rfl) xc0_39 rfl rfl) xc0_40 rfl rfl) xc0_41 rfl rfl) xc0_42 rfl rfl) xc0_43 rfl rfl) xc0_44 rfl rfl) xc0_45 rfl rfl) xc0_46 rfl rfl) xc0_47 rfl rfl) xc0_48 rfl rfl) xc0_49 rfl rfl) xc0_50 rfl rfl) xc0_51 rfl rfl) xc0_52 rfl rfl) xc0_53 rfl rfl) xc0_54 rfl rfl) xc0_55 rfl rfl) xc0_56 rfl rfl) xc0_57 rfl rfl) xc0_58 rfl rfl) xc0_59 rfl rfl) xc0_60 rfl rfl)
theorem xl0 : link 514 false false (evenRows (read x0)) xv0 ws radial0 = true :=
  linkFull xt0 xc0 (by decide +kernel)
