import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x90 : Data := xTaylor 90
theorem xr90_0 : block (radChecks 90 x90) 0 80 = true := radBlock_to_block 90 x90 0 80 (by decide +kernel)
theorem xr90_1 : block (radChecks 90 x90) 80 80 = true := radBlock_to_block 90 x90 80 80 (by decide +kernel)
theorem xr90_2 : block (radChecks 90 x90) 160 80 = true := radBlock_to_block 90 x90 160 80 (by decide +kernel)
theorem xr90_3 : block (radChecks 90 x90) 240 80 = true := radBlock_to_block 90 x90 240 80 (by decide +kernel)
theorem xr90_4 : block (radChecks 90 x90) 320 80 = true := radBlock_to_block 90 x90 320 80 (by decide +kernel)
theorem xr90_5 : block (radChecks 90 x90) 400 80 = true := radBlock_to_block 90 x90 400 80 (by decide +kernel)
theorem xr90_6 : block (radChecks 90 x90) 480 80 = true := radBlock_to_block 90 x90 480 80 (by decide +kernel)
theorem xr90_7 : block (radChecks 90 x90) 560 80 = true := radBlock_to_block 90 x90 560 80 (by decide +kernel)
theorem xr90_8 : block (radChecks 90 x90) 640 80 = true := radBlock_to_block 90 x90 640 80 (by decide +kernel)
theorem xr90_9 : block (radChecks 90 x90) 720 80 = true := radBlock_to_block 90 x90 720 80 (by decide +kernel)
theorem xr90_10 : block (radChecks 90 x90) 800 80 = true := radBlock_to_block 90 x90 800 80 (by decide +kernel)
theorem xr90_11 : block (radChecks 90 x90) 880 80 = true := radBlock_to_block 90 x90 880 80 (by decide +kernel)
theorem xr90_12 : block (radChecks 90 x90) 960 65 = true := radBlock_to_block 90 x90 960 65 (by decide +kernel)
theorem xr90 : radialOK (xcell 90) (read x90) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr90_0 xr90_1 rfl rfl) xr90_2 rfl rfl) xr90_3 rfl rfl) xr90_4 rfl rfl) xr90_5 rfl rfl) xr90_6 rfl rfl) xr90_7 rfl rfl) xr90_8 rfl rfl) xr90_9 rfl rfl) xr90_10 rfl rfl) xr90_11 rfl rfl) xr90_12 rfl rfl) (by decide +kernel)

def xv90 : PackedRows := xPacked 90
theorem xt90_0 : block (taylorOK (evenRows (read x90)) xv90) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 0 65 (by decide +kernel)
theorem xt90_1 : block (taylorOK (evenRows (read x90)) xv90) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 65 65 (by decide +kernel)
theorem xt90_2 : block (taylorOK (evenRows (read x90)) xv90) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 130 65 (by decide +kernel)
theorem xt90_3 : block (taylorOK (evenRows (read x90)) xv90) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 195 65 (by decide +kernel)
theorem xt90_4 : block (taylorOK (evenRows (read x90)) xv90) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 260 65 (by decide +kernel)
theorem xt90_5 : block (taylorOK (evenRows (read x90)) xv90) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 325 65 (by decide +kernel)
theorem xt90_6 : block (taylorOK (evenRows (read x90)) xv90) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 390 65 (by decide +kernel)
theorem xt90_7 : block (taylorOK (evenRows (read x90)) xv90) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x90 xv90 455 59 (by decide +kernel)
theorem xt90 : every (taylorOK (evenRows (read x90)) xv90) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt90_0 xt90_1 rfl rfl) xt90_2 rfl rfl) xt90_3 rfl rfl) xt90_4 rfl rfl) xt90_5 rfl rfl) xt90_6 rfl rfl) xt90_7 rfl rfl)
theorem xc90_0 : block (columnOK false false xv90 ws radial90) 0 1 = true := by decide +kernel
theorem xc90_1 : block (columnOK false false xv90 ws radial90) 1 1 = true := by decide +kernel
theorem xc90_2 : block (columnOK false false xv90 ws radial90) 2 1 = true := by decide +kernel
theorem xc90_3 : block (columnOK false false xv90 ws radial90) 3 1 = true := by decide +kernel
theorem xc90_4 : block (columnOK false false xv90 ws radial90) 4 1 = true := by decide +kernel
theorem xc90_5 : block (columnOK false false xv90 ws radial90) 5 1 = true := by decide +kernel
theorem xc90_6 : block (columnOK false false xv90 ws radial90) 6 1 = true := by decide +kernel
theorem xc90_7 : block (columnOK false false xv90 ws radial90) 7 1 = true := by decide +kernel
theorem xc90_8 : block (columnOK false false xv90 ws radial90) 8 1 = true := by decide +kernel
theorem xc90_9 : block (columnOK false false xv90 ws radial90) 9 1 = true := by decide +kernel
theorem xc90_10 : block (columnOK false false xv90 ws radial90) 10 1 = true := by decide +kernel
theorem xc90_11 : block (columnOK false false xv90 ws radial90) 11 1 = true := by decide +kernel
theorem xc90_12 : block (columnOK false false xv90 ws radial90) 12 1 = true := by decide +kernel
theorem xc90_13 : block (columnOK false false xv90 ws radial90) 13 1 = true := by decide +kernel
theorem xc90_14 : block (columnOK false false xv90 ws radial90) 14 1 = true := by decide +kernel
theorem xc90_15 : block (columnOK false false xv90 ws radial90) 15 1 = true := by decide +kernel
theorem xc90_16 : block (columnOK false false xv90 ws radial90) 16 1 = true := by decide +kernel
theorem xc90_17 : block (columnOK false false xv90 ws radial90) 17 1 = true := by decide +kernel
theorem xc90_18 : block (columnOK false false xv90 ws radial90) 18 1 = true := by decide +kernel
theorem xc90_19 : block (columnOK false false xv90 ws radial90) 19 1 = true := by decide +kernel
theorem xc90_20 : block (columnOK false false xv90 ws radial90) 20 1 = true := by decide +kernel
theorem xc90_21 : block (columnOK false false xv90 ws radial90) 21 1 = true := by decide +kernel
theorem xc90_22 : block (columnOK false false xv90 ws radial90) 22 1 = true := by decide +kernel
theorem xc90_23 : block (columnOK false false xv90 ws radial90) 23 1 = true := by decide +kernel
theorem xc90_24 : block (columnOK false false xv90 ws radial90) 24 1 = true := by decide +kernel
theorem xc90_25 : block (columnOK false false xv90 ws radial90) 25 1 = true := by decide +kernel
theorem xc90_26 : block (columnOK false false xv90 ws radial90) 26 1 = true := by decide +kernel
theorem xc90_27 : block (columnOK false false xv90 ws radial90) 27 1 = true := by decide +kernel
theorem xc90_28 : block (columnOK false false xv90 ws radial90) 28 1 = true := by decide +kernel
theorem xc90_29 : block (columnOK false false xv90 ws radial90) 29 1 = true := by decide +kernel
theorem xc90_30 : block (columnOK false false xv90 ws radial90) 30 1 = true := by decide +kernel
theorem xc90_31 : block (columnOK false false xv90 ws radial90) 31 1 = true := by decide +kernel
theorem xc90_32 : block (columnOK false false xv90 ws radial90) 32 1 = true := by decide +kernel
theorem xc90_33 : block (columnOK false false xv90 ws radial90) 33 1 = true := by decide +kernel
theorem xc90_34 : block (columnOK false false xv90 ws radial90) 34 1 = true := by decide +kernel
theorem xc90_35 : block (columnOK false false xv90 ws radial90) 35 1 = true := by decide +kernel
theorem xc90_36 : block (columnOK false false xv90 ws radial90) 36 1 = true := by decide +kernel
theorem xc90_37 : block (columnOK false false xv90 ws radial90) 37 1 = true := by decide +kernel
theorem xc90_38 : block (columnOK false false xv90 ws radial90) 38 1 = true := by decide +kernel
theorem xc90_39 : block (columnOK false false xv90 ws radial90) 39 1 = true := by decide +kernel
theorem xc90_40 : block (columnOK false false xv90 ws radial90) 40 1 = true := by decide +kernel
theorem xc90_41 : block (columnOK false false xv90 ws radial90) 41 1 = true := by decide +kernel
theorem xc90_42 : block (columnOK false false xv90 ws radial90) 42 1 = true := by decide +kernel
theorem xc90_43 : block (columnOK false false xv90 ws radial90) 43 1 = true := by decide +kernel
theorem xc90_44 : block (columnOK false false xv90 ws radial90) 44 1 = true := by decide +kernel
theorem xc90_45 : block (columnOK false false xv90 ws radial90) 45 1 = true := by decide +kernel
theorem xc90_46 : block (columnOK false false xv90 ws radial90) 46 1 = true := by decide +kernel
theorem xc90_47 : block (columnOK false false xv90 ws radial90) 47 1 = true := by decide +kernel
theorem xc90_48 : block (columnOK false false xv90 ws radial90) 48 1 = true := by decide +kernel
theorem xc90_49 : block (columnOK false false xv90 ws radial90) 49 1 = true := by decide +kernel
theorem xc90_50 : block (columnOK false false xv90 ws radial90) 50 1 = true := by decide +kernel
theorem xc90_51 : block (columnOK false false xv90 ws radial90) 51 1 = true := by decide +kernel
theorem xc90_52 : block (columnOK false false xv90 ws radial90) 52 1 = true := by decide +kernel
theorem xc90_53 : block (columnOK false false xv90 ws radial90) 53 1 = true := by decide +kernel
theorem xc90_54 : block (columnOK false false xv90 ws radial90) 54 1 = true := by decide +kernel
theorem xc90_55 : block (columnOK false false xv90 ws radial90) 55 1 = true := by decide +kernel
theorem xc90_56 : block (columnOK false false xv90 ws radial90) 56 1 = true := by decide +kernel
theorem xc90_57 : block (columnOK false false xv90 ws radial90) 57 1 = true := by decide +kernel
theorem xc90_58 : block (columnOK false false xv90 ws radial90) 58 1 = true := by decide +kernel
theorem xc90_59 : block (columnOK false false xv90 ws radial90) 59 1 = true := by decide +kernel
theorem xc90_60 : block (columnOK false false xv90 ws radial90) 60 1 = true := by decide +kernel
theorem xc90 : every (columnOK false false xv90 ws radial90) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc90_0 xc90_1 rfl rfl) xc90_2 rfl rfl) xc90_3 rfl rfl) xc90_4 rfl rfl) xc90_5 rfl rfl) xc90_6 rfl rfl) xc90_7 rfl rfl) xc90_8 rfl rfl) xc90_9 rfl rfl) xc90_10 rfl rfl) xc90_11 rfl rfl) xc90_12 rfl rfl) xc90_13 rfl rfl) xc90_14 rfl rfl) xc90_15 rfl rfl) xc90_16 rfl rfl) xc90_17 rfl rfl) xc90_18 rfl rfl) xc90_19 rfl rfl) xc90_20 rfl rfl) xc90_21 rfl rfl) xc90_22 rfl rfl) xc90_23 rfl rfl) xc90_24 rfl rfl) xc90_25 rfl rfl) xc90_26 rfl rfl) xc90_27 rfl rfl) xc90_28 rfl rfl) xc90_29 rfl rfl) xc90_30 rfl rfl) xc90_31 rfl rfl) xc90_32 rfl rfl) xc90_33 rfl rfl) xc90_34 rfl rfl) xc90_35 rfl rfl) xc90_36 rfl rfl) xc90_37 rfl rfl) xc90_38 rfl rfl) xc90_39 rfl rfl) xc90_40 rfl rfl) xc90_41 rfl rfl) xc90_42 rfl rfl) xc90_43 rfl rfl) xc90_44 rfl rfl) xc90_45 rfl rfl) xc90_46 rfl rfl) xc90_47 rfl rfl) xc90_48 rfl rfl) xc90_49 rfl rfl) xc90_50 rfl rfl) xc90_51 rfl rfl) xc90_52 rfl rfl) xc90_53 rfl rfl) xc90_54 rfl rfl) xc90_55 rfl rfl) xc90_56 rfl rfl) xc90_57 rfl rfl) xc90_58 rfl rfl) xc90_59 rfl rfl) xc90_60 rfl rfl)
theorem xl90 : link 514 false false (evenRows (read x90)) xv90 ws radial90 = true :=
  linkFull xt90 xc90 (by decide +kernel)
