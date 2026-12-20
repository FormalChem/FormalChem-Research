import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x83 : Data := xTaylor 83
theorem xr83_0 : block (radChecks 83 x83) 0 80 = true := radBlock_to_block 83 x83 0 80 (by decide +kernel)
theorem xr83_1 : block (radChecks 83 x83) 80 80 = true := radBlock_to_block 83 x83 80 80 (by decide +kernel)
theorem xr83_2 : block (radChecks 83 x83) 160 80 = true := radBlock_to_block 83 x83 160 80 (by decide +kernel)
theorem xr83_3 : block (radChecks 83 x83) 240 80 = true := radBlock_to_block 83 x83 240 80 (by decide +kernel)
theorem xr83_4 : block (radChecks 83 x83) 320 80 = true := radBlock_to_block 83 x83 320 80 (by decide +kernel)
theorem xr83_5 : block (radChecks 83 x83) 400 80 = true := radBlock_to_block 83 x83 400 80 (by decide +kernel)
theorem xr83_6 : block (radChecks 83 x83) 480 80 = true := radBlock_to_block 83 x83 480 80 (by decide +kernel)
theorem xr83_7 : block (radChecks 83 x83) 560 80 = true := radBlock_to_block 83 x83 560 80 (by decide +kernel)
theorem xr83_8 : block (radChecks 83 x83) 640 80 = true := radBlock_to_block 83 x83 640 80 (by decide +kernel)
theorem xr83_9 : block (radChecks 83 x83) 720 80 = true := radBlock_to_block 83 x83 720 80 (by decide +kernel)
theorem xr83_10 : block (radChecks 83 x83) 800 80 = true := radBlock_to_block 83 x83 800 80 (by decide +kernel)
theorem xr83_11 : block (radChecks 83 x83) 880 80 = true := radBlock_to_block 83 x83 880 80 (by decide +kernel)
theorem xr83_12 : block (radChecks 83 x83) 960 65 = true := radBlock_to_block 83 x83 960 65 (by decide +kernel)
theorem xr83 : radialOK (xcell 83) (read x83) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr83_0 xr83_1 rfl rfl) xr83_2 rfl rfl) xr83_3 rfl rfl) xr83_4 rfl rfl) xr83_5 rfl rfl) xr83_6 rfl rfl) xr83_7 rfl rfl) xr83_8 rfl rfl) xr83_9 rfl rfl) xr83_10 rfl rfl) xr83_11 rfl rfl) xr83_12 rfl rfl) (by decide +kernel)

def xv83 : PackedRows := xPacked 83
theorem xt83_0 : block (taylorOK (evenRows (read x83)) xv83) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 0 65 (by decide +kernel)
theorem xt83_1 : block (taylorOK (evenRows (read x83)) xv83) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 65 65 (by decide +kernel)
theorem xt83_2 : block (taylorOK (evenRows (read x83)) xv83) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 130 65 (by decide +kernel)
theorem xt83_3 : block (taylorOK (evenRows (read x83)) xv83) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 195 65 (by decide +kernel)
theorem xt83_4 : block (taylorOK (evenRows (read x83)) xv83) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 260 65 (by decide +kernel)
theorem xt83_5 : block (taylorOK (evenRows (read x83)) xv83) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 325 65 (by decide +kernel)
theorem xt83_6 : block (taylorOK (evenRows (read x83)) xv83) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 390 65 (by decide +kernel)
theorem xt83_7 : block (taylorOK (evenRows (read x83)) xv83) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x83 xv83 455 59 (by decide +kernel)
theorem xt83 : every (taylorOK (evenRows (read x83)) xv83) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt83_0 xt83_1 rfl rfl) xt83_2 rfl rfl) xt83_3 rfl rfl) xt83_4 rfl rfl) xt83_5 rfl rfl) xt83_6 rfl rfl) xt83_7 rfl rfl)
theorem xc83_0 : block (columnOK false false xv83 ws radial83) 0 1 = true := by decide +kernel
theorem xc83_1 : block (columnOK false false xv83 ws radial83) 1 1 = true := by decide +kernel
theorem xc83_2 : block (columnOK false false xv83 ws radial83) 2 1 = true := by decide +kernel
theorem xc83_3 : block (columnOK false false xv83 ws radial83) 3 1 = true := by decide +kernel
theorem xc83_4 : block (columnOK false false xv83 ws radial83) 4 1 = true := by decide +kernel
theorem xc83_5 : block (columnOK false false xv83 ws radial83) 5 1 = true := by decide +kernel
theorem xc83_6 : block (columnOK false false xv83 ws radial83) 6 1 = true := by decide +kernel
theorem xc83_7 : block (columnOK false false xv83 ws radial83) 7 1 = true := by decide +kernel
theorem xc83_8 : block (columnOK false false xv83 ws radial83) 8 1 = true := by decide +kernel
theorem xc83_9 : block (columnOK false false xv83 ws radial83) 9 1 = true := by decide +kernel
theorem xc83_10 : block (columnOK false false xv83 ws radial83) 10 1 = true := by decide +kernel
theorem xc83_11 : block (columnOK false false xv83 ws radial83) 11 1 = true := by decide +kernel
theorem xc83_12 : block (columnOK false false xv83 ws radial83) 12 1 = true := by decide +kernel
theorem xc83_13 : block (columnOK false false xv83 ws radial83) 13 1 = true := by decide +kernel
theorem xc83_14 : block (columnOK false false xv83 ws radial83) 14 1 = true := by decide +kernel
theorem xc83_15 : block (columnOK false false xv83 ws radial83) 15 1 = true := by decide +kernel
theorem xc83_16 : block (columnOK false false xv83 ws radial83) 16 1 = true := by decide +kernel
theorem xc83_17 : block (columnOK false false xv83 ws radial83) 17 1 = true := by decide +kernel
theorem xc83_18 : block (columnOK false false xv83 ws radial83) 18 1 = true := by decide +kernel
theorem xc83_19 : block (columnOK false false xv83 ws radial83) 19 1 = true := by decide +kernel
theorem xc83_20 : block (columnOK false false xv83 ws radial83) 20 1 = true := by decide +kernel
theorem xc83_21 : block (columnOK false false xv83 ws radial83) 21 1 = true := by decide +kernel
theorem xc83_22 : block (columnOK false false xv83 ws radial83) 22 1 = true := by decide +kernel
theorem xc83_23 : block (columnOK false false xv83 ws radial83) 23 1 = true := by decide +kernel
theorem xc83_24 : block (columnOK false false xv83 ws radial83) 24 1 = true := by decide +kernel
theorem xc83_25 : block (columnOK false false xv83 ws radial83) 25 1 = true := by decide +kernel
theorem xc83_26 : block (columnOK false false xv83 ws radial83) 26 1 = true := by decide +kernel
theorem xc83_27 : block (columnOK false false xv83 ws radial83) 27 1 = true := by decide +kernel
theorem xc83_28 : block (columnOK false false xv83 ws radial83) 28 1 = true := by decide +kernel
theorem xc83_29 : block (columnOK false false xv83 ws radial83) 29 1 = true := by decide +kernel
theorem xc83_30 : block (columnOK false false xv83 ws radial83) 30 1 = true := by decide +kernel
theorem xc83_31 : block (columnOK false false xv83 ws radial83) 31 1 = true := by decide +kernel
theorem xc83_32 : block (columnOK false false xv83 ws radial83) 32 1 = true := by decide +kernel
theorem xc83_33 : block (columnOK false false xv83 ws radial83) 33 1 = true := by decide +kernel
theorem xc83_34 : block (columnOK false false xv83 ws radial83) 34 1 = true := by decide +kernel
theorem xc83_35 : block (columnOK false false xv83 ws radial83) 35 1 = true := by decide +kernel
theorem xc83_36 : block (columnOK false false xv83 ws radial83) 36 1 = true := by decide +kernel
theorem xc83_37 : block (columnOK false false xv83 ws radial83) 37 1 = true := by decide +kernel
theorem xc83_38 : block (columnOK false false xv83 ws radial83) 38 1 = true := by decide +kernel
theorem xc83_39 : block (columnOK false false xv83 ws radial83) 39 1 = true := by decide +kernel
theorem xc83_40 : block (columnOK false false xv83 ws radial83) 40 1 = true := by decide +kernel
theorem xc83_41 : block (columnOK false false xv83 ws radial83) 41 1 = true := by decide +kernel
theorem xc83_42 : block (columnOK false false xv83 ws radial83) 42 1 = true := by decide +kernel
theorem xc83_43 : block (columnOK false false xv83 ws radial83) 43 1 = true := by decide +kernel
theorem xc83_44 : block (columnOK false false xv83 ws radial83) 44 1 = true := by decide +kernel
theorem xc83_45 : block (columnOK false false xv83 ws radial83) 45 1 = true := by decide +kernel
theorem xc83_46 : block (columnOK false false xv83 ws radial83) 46 1 = true := by decide +kernel
theorem xc83_47 : block (columnOK false false xv83 ws radial83) 47 1 = true := by decide +kernel
theorem xc83_48 : block (columnOK false false xv83 ws radial83) 48 1 = true := by decide +kernel
theorem xc83_49 : block (columnOK false false xv83 ws radial83) 49 1 = true := by decide +kernel
theorem xc83_50 : block (columnOK false false xv83 ws radial83) 50 1 = true := by decide +kernel
theorem xc83_51 : block (columnOK false false xv83 ws radial83) 51 1 = true := by decide +kernel
theorem xc83_52 : block (columnOK false false xv83 ws radial83) 52 1 = true := by decide +kernel
theorem xc83_53 : block (columnOK false false xv83 ws radial83) 53 1 = true := by decide +kernel
theorem xc83_54 : block (columnOK false false xv83 ws radial83) 54 1 = true := by decide +kernel
theorem xc83_55 : block (columnOK false false xv83 ws radial83) 55 1 = true := by decide +kernel
theorem xc83_56 : block (columnOK false false xv83 ws radial83) 56 1 = true := by decide +kernel
theorem xc83_57 : block (columnOK false false xv83 ws radial83) 57 1 = true := by decide +kernel
theorem xc83_58 : block (columnOK false false xv83 ws radial83) 58 1 = true := by decide +kernel
theorem xc83_59 : block (columnOK false false xv83 ws radial83) 59 1 = true := by decide +kernel
theorem xc83_60 : block (columnOK false false xv83 ws radial83) 60 1 = true := by decide +kernel
theorem xc83 : every (columnOK false false xv83 ws radial83) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc83_0 xc83_1 rfl rfl) xc83_2 rfl rfl) xc83_3 rfl rfl) xc83_4 rfl rfl) xc83_5 rfl rfl) xc83_6 rfl rfl) xc83_7 rfl rfl) xc83_8 rfl rfl) xc83_9 rfl rfl) xc83_10 rfl rfl) xc83_11 rfl rfl) xc83_12 rfl rfl) xc83_13 rfl rfl) xc83_14 rfl rfl) xc83_15 rfl rfl) xc83_16 rfl rfl) xc83_17 rfl rfl) xc83_18 rfl rfl) xc83_19 rfl rfl) xc83_20 rfl rfl) xc83_21 rfl rfl) xc83_22 rfl rfl) xc83_23 rfl rfl) xc83_24 rfl rfl) xc83_25 rfl rfl) xc83_26 rfl rfl) xc83_27 rfl rfl) xc83_28 rfl rfl) xc83_29 rfl rfl) xc83_30 rfl rfl) xc83_31 rfl rfl) xc83_32 rfl rfl) xc83_33 rfl rfl) xc83_34 rfl rfl) xc83_35 rfl rfl) xc83_36 rfl rfl) xc83_37 rfl rfl) xc83_38 rfl rfl) xc83_39 rfl rfl) xc83_40 rfl rfl) xc83_41 rfl rfl) xc83_42 rfl rfl) xc83_43 rfl rfl) xc83_44 rfl rfl) xc83_45 rfl rfl) xc83_46 rfl rfl) xc83_47 rfl rfl) xc83_48 rfl rfl) xc83_49 rfl rfl) xc83_50 rfl rfl) xc83_51 rfl rfl) xc83_52 rfl rfl) xc83_53 rfl rfl) xc83_54 rfl rfl) xc83_55 rfl rfl) xc83_56 rfl rfl) xc83_57 rfl rfl) xc83_58 rfl rfl) xc83_59 rfl rfl) xc83_60 rfl rfl)
theorem xl83 : link 514 false false (evenRows (read x83)) xv83 ws radial83 = true :=
  linkFull xt83 xc83 (by decide +kernel)
