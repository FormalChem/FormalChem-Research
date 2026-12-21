import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x32 : Data := xTaylor 32
theorem xr32_0 : block (radChecks 32 x32) 0 80 = true := radBlock_to_block 32 x32 0 80 (by decide +kernel)
theorem xr32_1 : block (radChecks 32 x32) 80 80 = true := radBlock_to_block 32 x32 80 80 (by decide +kernel)
theorem xr32_2 : block (radChecks 32 x32) 160 80 = true := radBlock_to_block 32 x32 160 80 (by decide +kernel)
theorem xr32_3 : block (radChecks 32 x32) 240 80 = true := radBlock_to_block 32 x32 240 80 (by decide +kernel)
theorem xr32_4 : block (radChecks 32 x32) 320 80 = true := radBlock_to_block 32 x32 320 80 (by decide +kernel)
theorem xr32_5 : block (radChecks 32 x32) 400 80 = true := radBlock_to_block 32 x32 400 80 (by decide +kernel)
theorem xr32_6 : block (radChecks 32 x32) 480 80 = true := radBlock_to_block 32 x32 480 80 (by decide +kernel)
theorem xr32_7 : block (radChecks 32 x32) 560 80 = true := radBlock_to_block 32 x32 560 80 (by decide +kernel)
theorem xr32_8 : block (radChecks 32 x32) 640 80 = true := radBlock_to_block 32 x32 640 80 (by decide +kernel)
theorem xr32_9 : block (radChecks 32 x32) 720 80 = true := radBlock_to_block 32 x32 720 80 (by decide +kernel)
theorem xr32_10 : block (radChecks 32 x32) 800 80 = true := radBlock_to_block 32 x32 800 80 (by decide +kernel)
theorem xr32_11 : block (radChecks 32 x32) 880 80 = true := radBlock_to_block 32 x32 880 80 (by decide +kernel)
theorem xr32_12 : block (radChecks 32 x32) 960 65 = true := radBlock_to_block 32 x32 960 65 (by decide +kernel)
theorem xr32 : radialOK (xcell 32) (read x32) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr32_0 xr32_1 rfl rfl) xr32_2 rfl rfl) xr32_3 rfl rfl) xr32_4 rfl rfl) xr32_5 rfl rfl) xr32_6 rfl rfl) xr32_7 rfl rfl) xr32_8 rfl rfl) xr32_9 rfl rfl) xr32_10 rfl rfl) xr32_11 rfl rfl) xr32_12 rfl rfl) (by decide +kernel)

def xv32 : PackedRows := xPacked 32
theorem xt32_0 : block (taylorOK (evenRows (read x32)) xv32) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 0 65 (by decide +kernel)
theorem xt32_1 : block (taylorOK (evenRows (read x32)) xv32) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 65 65 (by decide +kernel)
theorem xt32_2 : block (taylorOK (evenRows (read x32)) xv32) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 130 65 (by decide +kernel)
theorem xt32_3 : block (taylorOK (evenRows (read x32)) xv32) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 195 65 (by decide +kernel)
theorem xt32_4 : block (taylorOK (evenRows (read x32)) xv32) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 260 65 (by decide +kernel)
theorem xt32_5 : block (taylorOK (evenRows (read x32)) xv32) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 325 65 (by decide +kernel)
theorem xt32_6 : block (taylorOK (evenRows (read x32)) xv32) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 390 65 (by decide +kernel)
theorem xt32_7 : block (taylorOK (evenRows (read x32)) xv32) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x32 xv32 455 59 (by decide +kernel)
theorem xt32 : every (taylorOK (evenRows (read x32)) xv32) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt32_0 xt32_1 rfl rfl) xt32_2 rfl rfl) xt32_3 rfl rfl) xt32_4 rfl rfl) xt32_5 rfl rfl) xt32_6 rfl rfl) xt32_7 rfl rfl)
theorem xc32_0 : block (columnOK false false xv32 ws radial32) 0 1 = true := by decide +kernel
theorem xc32_1 : block (columnOK false false xv32 ws radial32) 1 1 = true := by decide +kernel
theorem xc32_2 : block (columnOK false false xv32 ws radial32) 2 1 = true := by decide +kernel
theorem xc32_3 : block (columnOK false false xv32 ws radial32) 3 1 = true := by decide +kernel
theorem xc32_4 : block (columnOK false false xv32 ws radial32) 4 1 = true := by decide +kernel
theorem xc32_5 : block (columnOK false false xv32 ws radial32) 5 1 = true := by decide +kernel
theorem xc32_6 : block (columnOK false false xv32 ws radial32) 6 1 = true := by decide +kernel
theorem xc32_7 : block (columnOK false false xv32 ws radial32) 7 1 = true := by decide +kernel
theorem xc32_8 : block (columnOK false false xv32 ws radial32) 8 1 = true := by decide +kernel
theorem xc32_9 : block (columnOK false false xv32 ws radial32) 9 1 = true := by decide +kernel
theorem xc32_10 : block (columnOK false false xv32 ws radial32) 10 1 = true := by decide +kernel
theorem xc32_11 : block (columnOK false false xv32 ws radial32) 11 1 = true := by decide +kernel
theorem xc32_12 : block (columnOK false false xv32 ws radial32) 12 1 = true := by decide +kernel
theorem xc32_13 : block (columnOK false false xv32 ws radial32) 13 1 = true := by decide +kernel
theorem xc32_14 : block (columnOK false false xv32 ws radial32) 14 1 = true := by decide +kernel
theorem xc32_15 : block (columnOK false false xv32 ws radial32) 15 1 = true := by decide +kernel
theorem xc32_16 : block (columnOK false false xv32 ws radial32) 16 1 = true := by decide +kernel
theorem xc32_17 : block (columnOK false false xv32 ws radial32) 17 1 = true := by decide +kernel
theorem xc32_18 : block (columnOK false false xv32 ws radial32) 18 1 = true := by decide +kernel
theorem xc32_19 : block (columnOK false false xv32 ws radial32) 19 1 = true := by decide +kernel
theorem xc32_20 : block (columnOK false false xv32 ws radial32) 20 1 = true := by decide +kernel
theorem xc32_21 : block (columnOK false false xv32 ws radial32) 21 1 = true := by decide +kernel
theorem xc32_22 : block (columnOK false false xv32 ws radial32) 22 1 = true := by decide +kernel
theorem xc32_23 : block (columnOK false false xv32 ws radial32) 23 1 = true := by decide +kernel
theorem xc32_24 : block (columnOK false false xv32 ws radial32) 24 1 = true := by decide +kernel
theorem xc32_25 : block (columnOK false false xv32 ws radial32) 25 1 = true := by decide +kernel
theorem xc32_26 : block (columnOK false false xv32 ws radial32) 26 1 = true := by decide +kernel
theorem xc32_27 : block (columnOK false false xv32 ws radial32) 27 1 = true := by decide +kernel
theorem xc32_28 : block (columnOK false false xv32 ws radial32) 28 1 = true := by decide +kernel
theorem xc32_29 : block (columnOK false false xv32 ws radial32) 29 1 = true := by decide +kernel
theorem xc32_30 : block (columnOK false false xv32 ws radial32) 30 1 = true := by decide +kernel
theorem xc32_31 : block (columnOK false false xv32 ws radial32) 31 1 = true := by decide +kernel
theorem xc32_32 : block (columnOK false false xv32 ws radial32) 32 1 = true := by decide +kernel
theorem xc32_33 : block (columnOK false false xv32 ws radial32) 33 1 = true := by decide +kernel
theorem xc32_34 : block (columnOK false false xv32 ws radial32) 34 1 = true := by decide +kernel
theorem xc32_35 : block (columnOK false false xv32 ws radial32) 35 1 = true := by decide +kernel
theorem xc32_36 : block (columnOK false false xv32 ws radial32) 36 1 = true := by decide +kernel
theorem xc32_37 : block (columnOK false false xv32 ws radial32) 37 1 = true := by decide +kernel
theorem xc32_38 : block (columnOK false false xv32 ws radial32) 38 1 = true := by decide +kernel
theorem xc32_39 : block (columnOK false false xv32 ws radial32) 39 1 = true := by decide +kernel
theorem xc32_40 : block (columnOK false false xv32 ws radial32) 40 1 = true := by decide +kernel
theorem xc32_41 : block (columnOK false false xv32 ws radial32) 41 1 = true := by decide +kernel
theorem xc32_42 : block (columnOK false false xv32 ws radial32) 42 1 = true := by decide +kernel
theorem xc32_43 : block (columnOK false false xv32 ws radial32) 43 1 = true := by decide +kernel
theorem xc32_44 : block (columnOK false false xv32 ws radial32) 44 1 = true := by decide +kernel
theorem xc32_45 : block (columnOK false false xv32 ws radial32) 45 1 = true := by decide +kernel
theorem xc32_46 : block (columnOK false false xv32 ws radial32) 46 1 = true := by decide +kernel
theorem xc32_47 : block (columnOK false false xv32 ws radial32) 47 1 = true := by decide +kernel
theorem xc32_48 : block (columnOK false false xv32 ws radial32) 48 1 = true := by decide +kernel
theorem xc32_49 : block (columnOK false false xv32 ws radial32) 49 1 = true := by decide +kernel
theorem xc32_50 : block (columnOK false false xv32 ws radial32) 50 1 = true := by decide +kernel
theorem xc32_51 : block (columnOK false false xv32 ws radial32) 51 1 = true := by decide +kernel
theorem xc32_52 : block (columnOK false false xv32 ws radial32) 52 1 = true := by decide +kernel
theorem xc32_53 : block (columnOK false false xv32 ws radial32) 53 1 = true := by decide +kernel
theorem xc32_54 : block (columnOK false false xv32 ws radial32) 54 1 = true := by decide +kernel
theorem xc32_55 : block (columnOK false false xv32 ws radial32) 55 1 = true := by decide +kernel
theorem xc32_56 : block (columnOK false false xv32 ws radial32) 56 1 = true := by decide +kernel
theorem xc32_57 : block (columnOK false false xv32 ws radial32) 57 1 = true := by decide +kernel
theorem xc32_58 : block (columnOK false false xv32 ws radial32) 58 1 = true := by decide +kernel
theorem xc32_59 : block (columnOK false false xv32 ws radial32) 59 1 = true := by decide +kernel
theorem xc32_60 : block (columnOK false false xv32 ws radial32) 60 1 = true := by decide +kernel
theorem xc32 : every (columnOK false false xv32 ws radial32) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc32_0 xc32_1 rfl rfl) xc32_2 rfl rfl) xc32_3 rfl rfl) xc32_4 rfl rfl) xc32_5 rfl rfl) xc32_6 rfl rfl) xc32_7 rfl rfl) xc32_8 rfl rfl) xc32_9 rfl rfl) xc32_10 rfl rfl) xc32_11 rfl rfl) xc32_12 rfl rfl) xc32_13 rfl rfl) xc32_14 rfl rfl) xc32_15 rfl rfl) xc32_16 rfl rfl) xc32_17 rfl rfl) xc32_18 rfl rfl) xc32_19 rfl rfl) xc32_20 rfl rfl) xc32_21 rfl rfl) xc32_22 rfl rfl) xc32_23 rfl rfl) xc32_24 rfl rfl) xc32_25 rfl rfl) xc32_26 rfl rfl) xc32_27 rfl rfl) xc32_28 rfl rfl) xc32_29 rfl rfl) xc32_30 rfl rfl) xc32_31 rfl rfl) xc32_32 rfl rfl) xc32_33 rfl rfl) xc32_34 rfl rfl) xc32_35 rfl rfl) xc32_36 rfl rfl) xc32_37 rfl rfl) xc32_38 rfl rfl) xc32_39 rfl rfl) xc32_40 rfl rfl) xc32_41 rfl rfl) xc32_42 rfl rfl) xc32_43 rfl rfl) xc32_44 rfl rfl) xc32_45 rfl rfl) xc32_46 rfl rfl) xc32_47 rfl rfl) xc32_48 rfl rfl) xc32_49 rfl rfl) xc32_50 rfl rfl) xc32_51 rfl rfl) xc32_52 rfl rfl) xc32_53 rfl rfl) xc32_54 rfl rfl) xc32_55 rfl rfl) xc32_56 rfl rfl) xc32_57 rfl rfl) xc32_58 rfl rfl) xc32_59 rfl rfl) xc32_60 rfl rfl)
theorem xl32 : link 514 false false (evenRows (read x32)) xv32 ws radial32 = true :=
  linkFull xt32 xc32 (by decide +kernel)
