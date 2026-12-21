import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x8 : Data := xTaylor 8
theorem xr8_0 : block (radChecks 8 x8) 0 80 = true := radBlock_to_block 8 x8 0 80 (by decide +kernel)
theorem xr8_1 : block (radChecks 8 x8) 80 80 = true := radBlock_to_block 8 x8 80 80 (by decide +kernel)
theorem xr8_2 : block (radChecks 8 x8) 160 80 = true := radBlock_to_block 8 x8 160 80 (by decide +kernel)
theorem xr8_3 : block (radChecks 8 x8) 240 80 = true := radBlock_to_block 8 x8 240 80 (by decide +kernel)
theorem xr8_4 : block (radChecks 8 x8) 320 80 = true := radBlock_to_block 8 x8 320 80 (by decide +kernel)
theorem xr8_5 : block (radChecks 8 x8) 400 80 = true := radBlock_to_block 8 x8 400 80 (by decide +kernel)
theorem xr8_6 : block (radChecks 8 x8) 480 80 = true := radBlock_to_block 8 x8 480 80 (by decide +kernel)
theorem xr8_7 : block (radChecks 8 x8) 560 80 = true := radBlock_to_block 8 x8 560 80 (by decide +kernel)
theorem xr8_8 : block (radChecks 8 x8) 640 80 = true := radBlock_to_block 8 x8 640 80 (by decide +kernel)
theorem xr8_9 : block (radChecks 8 x8) 720 80 = true := radBlock_to_block 8 x8 720 80 (by decide +kernel)
theorem xr8_10 : block (radChecks 8 x8) 800 80 = true := radBlock_to_block 8 x8 800 80 (by decide +kernel)
theorem xr8_11 : block (radChecks 8 x8) 880 80 = true := radBlock_to_block 8 x8 880 80 (by decide +kernel)
theorem xr8_12 : block (radChecks 8 x8) 960 65 = true := radBlock_to_block 8 x8 960 65 (by decide +kernel)
theorem xr8 : radialOK (xcell 8) (read x8) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr8_0 xr8_1 rfl rfl) xr8_2 rfl rfl) xr8_3 rfl rfl) xr8_4 rfl rfl) xr8_5 rfl rfl) xr8_6 rfl rfl) xr8_7 rfl rfl) xr8_8 rfl rfl) xr8_9 rfl rfl) xr8_10 rfl rfl) xr8_11 rfl rfl) xr8_12 rfl rfl) (by decide +kernel)

def xv8 : PackedRows := xPacked 8
theorem xt8_0 : block (taylorOK (evenRows (read x8)) xv8) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 0 65 (by decide +kernel)
theorem xt8_1 : block (taylorOK (evenRows (read x8)) xv8) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 65 65 (by decide +kernel)
theorem xt8_2 : block (taylorOK (evenRows (read x8)) xv8) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 130 65 (by decide +kernel)
theorem xt8_3 : block (taylorOK (evenRows (read x8)) xv8) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 195 65 (by decide +kernel)
theorem xt8_4 : block (taylorOK (evenRows (read x8)) xv8) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 260 65 (by decide +kernel)
theorem xt8_5 : block (taylorOK (evenRows (read x8)) xv8) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 325 65 (by decide +kernel)
theorem xt8_6 : block (taylorOK (evenRows (read x8)) xv8) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 390 65 (by decide +kernel)
theorem xt8_7 : block (taylorOK (evenRows (read x8)) xv8) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x8 xv8 455 59 (by decide +kernel)
theorem xt8 : every (taylorOK (evenRows (read x8)) xv8) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt8_0 xt8_1 rfl rfl) xt8_2 rfl rfl) xt8_3 rfl rfl) xt8_4 rfl rfl) xt8_5 rfl rfl) xt8_6 rfl rfl) xt8_7 rfl rfl)
theorem xc8_0 : block (columnOK false false xv8 ws radial8) 0 1 = true := by decide +kernel
theorem xc8_1 : block (columnOK false false xv8 ws radial8) 1 1 = true := by decide +kernel
theorem xc8_2 : block (columnOK false false xv8 ws radial8) 2 1 = true := by decide +kernel
theorem xc8_3 : block (columnOK false false xv8 ws radial8) 3 1 = true := by decide +kernel
theorem xc8_4 : block (columnOK false false xv8 ws radial8) 4 1 = true := by decide +kernel
theorem xc8_5 : block (columnOK false false xv8 ws radial8) 5 1 = true := by decide +kernel
theorem xc8_6 : block (columnOK false false xv8 ws radial8) 6 1 = true := by decide +kernel
theorem xc8_7 : block (columnOK false false xv8 ws radial8) 7 1 = true := by decide +kernel
theorem xc8_8 : block (columnOK false false xv8 ws radial8) 8 1 = true := by decide +kernel
theorem xc8_9 : block (columnOK false false xv8 ws radial8) 9 1 = true := by decide +kernel
theorem xc8_10 : block (columnOK false false xv8 ws radial8) 10 1 = true := by decide +kernel
theorem xc8_11 : block (columnOK false false xv8 ws radial8) 11 1 = true := by decide +kernel
theorem xc8_12 : block (columnOK false false xv8 ws radial8) 12 1 = true := by decide +kernel
theorem xc8_13 : block (columnOK false false xv8 ws radial8) 13 1 = true := by decide +kernel
theorem xc8_14 : block (columnOK false false xv8 ws radial8) 14 1 = true := by decide +kernel
theorem xc8_15 : block (columnOK false false xv8 ws radial8) 15 1 = true := by decide +kernel
theorem xc8_16 : block (columnOK false false xv8 ws radial8) 16 1 = true := by decide +kernel
theorem xc8_17 : block (columnOK false false xv8 ws radial8) 17 1 = true := by decide +kernel
theorem xc8_18 : block (columnOK false false xv8 ws radial8) 18 1 = true := by decide +kernel
theorem xc8_19 : block (columnOK false false xv8 ws radial8) 19 1 = true := by decide +kernel
theorem xc8_20 : block (columnOK false false xv8 ws radial8) 20 1 = true := by decide +kernel
theorem xc8_21 : block (columnOK false false xv8 ws radial8) 21 1 = true := by decide +kernel
theorem xc8_22 : block (columnOK false false xv8 ws radial8) 22 1 = true := by decide +kernel
theorem xc8_23 : block (columnOK false false xv8 ws radial8) 23 1 = true := by decide +kernel
theorem xc8_24 : block (columnOK false false xv8 ws radial8) 24 1 = true := by decide +kernel
theorem xc8_25 : block (columnOK false false xv8 ws radial8) 25 1 = true := by decide +kernel
theorem xc8_26 : block (columnOK false false xv8 ws radial8) 26 1 = true := by decide +kernel
theorem xc8_27 : block (columnOK false false xv8 ws radial8) 27 1 = true := by decide +kernel
theorem xc8_28 : block (columnOK false false xv8 ws radial8) 28 1 = true := by decide +kernel
theorem xc8_29 : block (columnOK false false xv8 ws radial8) 29 1 = true := by decide +kernel
theorem xc8_30 : block (columnOK false false xv8 ws radial8) 30 1 = true := by decide +kernel
theorem xc8_31 : block (columnOK false false xv8 ws radial8) 31 1 = true := by decide +kernel
theorem xc8_32 : block (columnOK false false xv8 ws radial8) 32 1 = true := by decide +kernel
theorem xc8_33 : block (columnOK false false xv8 ws radial8) 33 1 = true := by decide +kernel
theorem xc8_34 : block (columnOK false false xv8 ws radial8) 34 1 = true := by decide +kernel
theorem xc8_35 : block (columnOK false false xv8 ws radial8) 35 1 = true := by decide +kernel
theorem xc8_36 : block (columnOK false false xv8 ws radial8) 36 1 = true := by decide +kernel
theorem xc8_37 : block (columnOK false false xv8 ws radial8) 37 1 = true := by decide +kernel
theorem xc8_38 : block (columnOK false false xv8 ws radial8) 38 1 = true := by decide +kernel
theorem xc8_39 : block (columnOK false false xv8 ws radial8) 39 1 = true := by decide +kernel
theorem xc8_40 : block (columnOK false false xv8 ws radial8) 40 1 = true := by decide +kernel
theorem xc8_41 : block (columnOK false false xv8 ws radial8) 41 1 = true := by decide +kernel
theorem xc8_42 : block (columnOK false false xv8 ws radial8) 42 1 = true := by decide +kernel
theorem xc8_43 : block (columnOK false false xv8 ws radial8) 43 1 = true := by decide +kernel
theorem xc8_44 : block (columnOK false false xv8 ws radial8) 44 1 = true := by decide +kernel
theorem xc8_45 : block (columnOK false false xv8 ws radial8) 45 1 = true := by decide +kernel
theorem xc8_46 : block (columnOK false false xv8 ws radial8) 46 1 = true := by decide +kernel
theorem xc8_47 : block (columnOK false false xv8 ws radial8) 47 1 = true := by decide +kernel
theorem xc8_48 : block (columnOK false false xv8 ws radial8) 48 1 = true := by decide +kernel
theorem xc8_49 : block (columnOK false false xv8 ws radial8) 49 1 = true := by decide +kernel
theorem xc8_50 : block (columnOK false false xv8 ws radial8) 50 1 = true := by decide +kernel
theorem xc8_51 : block (columnOK false false xv8 ws radial8) 51 1 = true := by decide +kernel
theorem xc8_52 : block (columnOK false false xv8 ws radial8) 52 1 = true := by decide +kernel
theorem xc8_53 : block (columnOK false false xv8 ws radial8) 53 1 = true := by decide +kernel
theorem xc8_54 : block (columnOK false false xv8 ws radial8) 54 1 = true := by decide +kernel
theorem xc8_55 : block (columnOK false false xv8 ws radial8) 55 1 = true := by decide +kernel
theorem xc8_56 : block (columnOK false false xv8 ws radial8) 56 1 = true := by decide +kernel
theorem xc8_57 : block (columnOK false false xv8 ws radial8) 57 1 = true := by decide +kernel
theorem xc8_58 : block (columnOK false false xv8 ws radial8) 58 1 = true := by decide +kernel
theorem xc8_59 : block (columnOK false false xv8 ws radial8) 59 1 = true := by decide +kernel
theorem xc8_60 : block (columnOK false false xv8 ws radial8) 60 1 = true := by decide +kernel
theorem xc8 : every (columnOK false false xv8 ws radial8) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc8_0 xc8_1 rfl rfl) xc8_2 rfl rfl) xc8_3 rfl rfl) xc8_4 rfl rfl) xc8_5 rfl rfl) xc8_6 rfl rfl) xc8_7 rfl rfl) xc8_8 rfl rfl) xc8_9 rfl rfl) xc8_10 rfl rfl) xc8_11 rfl rfl) xc8_12 rfl rfl) xc8_13 rfl rfl) xc8_14 rfl rfl) xc8_15 rfl rfl) xc8_16 rfl rfl) xc8_17 rfl rfl) xc8_18 rfl rfl) xc8_19 rfl rfl) xc8_20 rfl rfl) xc8_21 rfl rfl) xc8_22 rfl rfl) xc8_23 rfl rfl) xc8_24 rfl rfl) xc8_25 rfl rfl) xc8_26 rfl rfl) xc8_27 rfl rfl) xc8_28 rfl rfl) xc8_29 rfl rfl) xc8_30 rfl rfl) xc8_31 rfl rfl) xc8_32 rfl rfl) xc8_33 rfl rfl) xc8_34 rfl rfl) xc8_35 rfl rfl) xc8_36 rfl rfl) xc8_37 rfl rfl) xc8_38 rfl rfl) xc8_39 rfl rfl) xc8_40 rfl rfl) xc8_41 rfl rfl) xc8_42 rfl rfl) xc8_43 rfl rfl) xc8_44 rfl rfl) xc8_45 rfl rfl) xc8_46 rfl rfl) xc8_47 rfl rfl) xc8_48 rfl rfl) xc8_49 rfl rfl) xc8_50 rfl rfl) xc8_51 rfl rfl) xc8_52 rfl rfl) xc8_53 rfl rfl) xc8_54 rfl rfl) xc8_55 rfl rfl) xc8_56 rfl rfl) xc8_57 rfl rfl) xc8_58 rfl rfl) xc8_59 rfl rfl) xc8_60 rfl rfl)
theorem xl8 : link 514 false false (evenRows (read x8)) xv8 ws radial8 = true :=
  linkFull xt8 xc8 (by decide +kernel)
