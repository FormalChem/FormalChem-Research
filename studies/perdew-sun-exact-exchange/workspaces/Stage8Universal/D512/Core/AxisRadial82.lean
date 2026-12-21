import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x82 : Data := xTaylor 82
theorem xr82_0 : block (radChecks 82 x82) 0 80 = true := radBlock_to_block 82 x82 0 80 (by decide +kernel)
theorem xr82_1 : block (radChecks 82 x82) 80 80 = true := radBlock_to_block 82 x82 80 80 (by decide +kernel)
theorem xr82_2 : block (radChecks 82 x82) 160 80 = true := radBlock_to_block 82 x82 160 80 (by decide +kernel)
theorem xr82_3 : block (radChecks 82 x82) 240 80 = true := radBlock_to_block 82 x82 240 80 (by decide +kernel)
theorem xr82_4 : block (radChecks 82 x82) 320 80 = true := radBlock_to_block 82 x82 320 80 (by decide +kernel)
theorem xr82_5 : block (radChecks 82 x82) 400 80 = true := radBlock_to_block 82 x82 400 80 (by decide +kernel)
theorem xr82_6 : block (radChecks 82 x82) 480 80 = true := radBlock_to_block 82 x82 480 80 (by decide +kernel)
theorem xr82_7 : block (radChecks 82 x82) 560 80 = true := radBlock_to_block 82 x82 560 80 (by decide +kernel)
theorem xr82_8 : block (radChecks 82 x82) 640 80 = true := radBlock_to_block 82 x82 640 80 (by decide +kernel)
theorem xr82_9 : block (radChecks 82 x82) 720 80 = true := radBlock_to_block 82 x82 720 80 (by decide +kernel)
theorem xr82_10 : block (radChecks 82 x82) 800 80 = true := radBlock_to_block 82 x82 800 80 (by decide +kernel)
theorem xr82_11 : block (radChecks 82 x82) 880 80 = true := radBlock_to_block 82 x82 880 80 (by decide +kernel)
theorem xr82_12 : block (radChecks 82 x82) 960 65 = true := radBlock_to_block 82 x82 960 65 (by decide +kernel)
theorem xr82 : radialOK (xcell 82) (read x82) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr82_0 xr82_1 rfl rfl) xr82_2 rfl rfl) xr82_3 rfl rfl) xr82_4 rfl rfl) xr82_5 rfl rfl) xr82_6 rfl rfl) xr82_7 rfl rfl) xr82_8 rfl rfl) xr82_9 rfl rfl) xr82_10 rfl rfl) xr82_11 rfl rfl) xr82_12 rfl rfl) (by decide +kernel)

def xv82 : PackedRows := xPacked 82
theorem xt82_0 : block (taylorOK (evenRows (read x82)) xv82) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 0 65 (by decide +kernel)
theorem xt82_1 : block (taylorOK (evenRows (read x82)) xv82) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 65 65 (by decide +kernel)
theorem xt82_2 : block (taylorOK (evenRows (read x82)) xv82) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 130 65 (by decide +kernel)
theorem xt82_3 : block (taylorOK (evenRows (read x82)) xv82) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 195 65 (by decide +kernel)
theorem xt82_4 : block (taylorOK (evenRows (read x82)) xv82) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 260 65 (by decide +kernel)
theorem xt82_5 : block (taylorOK (evenRows (read x82)) xv82) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 325 65 (by decide +kernel)
theorem xt82_6 : block (taylorOK (evenRows (read x82)) xv82) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 390 65 (by decide +kernel)
theorem xt82_7 : block (taylorOK (evenRows (read x82)) xv82) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x82 xv82 455 59 (by decide +kernel)
theorem xt82 : every (taylorOK (evenRows (read x82)) xv82) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt82_0 xt82_1 rfl rfl) xt82_2 rfl rfl) xt82_3 rfl rfl) xt82_4 rfl rfl) xt82_5 rfl rfl) xt82_6 rfl rfl) xt82_7 rfl rfl)
theorem xc82_0 : block (columnOK false false xv82 ws radial82) 0 1 = true := by decide +kernel
theorem xc82_1 : block (columnOK false false xv82 ws radial82) 1 1 = true := by decide +kernel
theorem xc82_2 : block (columnOK false false xv82 ws radial82) 2 1 = true := by decide +kernel
theorem xc82_3 : block (columnOK false false xv82 ws radial82) 3 1 = true := by decide +kernel
theorem xc82_4 : block (columnOK false false xv82 ws radial82) 4 1 = true := by decide +kernel
theorem xc82_5 : block (columnOK false false xv82 ws radial82) 5 1 = true := by decide +kernel
theorem xc82_6 : block (columnOK false false xv82 ws radial82) 6 1 = true := by decide +kernel
theorem xc82_7 : block (columnOK false false xv82 ws radial82) 7 1 = true := by decide +kernel
theorem xc82_8 : block (columnOK false false xv82 ws radial82) 8 1 = true := by decide +kernel
theorem xc82_9 : block (columnOK false false xv82 ws radial82) 9 1 = true := by decide +kernel
theorem xc82_10 : block (columnOK false false xv82 ws radial82) 10 1 = true := by decide +kernel
theorem xc82_11 : block (columnOK false false xv82 ws radial82) 11 1 = true := by decide +kernel
theorem xc82_12 : block (columnOK false false xv82 ws radial82) 12 1 = true := by decide +kernel
theorem xc82_13 : block (columnOK false false xv82 ws radial82) 13 1 = true := by decide +kernel
theorem xc82_14 : block (columnOK false false xv82 ws radial82) 14 1 = true := by decide +kernel
theorem xc82_15 : block (columnOK false false xv82 ws radial82) 15 1 = true := by decide +kernel
theorem xc82_16 : block (columnOK false false xv82 ws radial82) 16 1 = true := by decide +kernel
theorem xc82_17 : block (columnOK false false xv82 ws radial82) 17 1 = true := by decide +kernel
theorem xc82_18 : block (columnOK false false xv82 ws radial82) 18 1 = true := by decide +kernel
theorem xc82_19 : block (columnOK false false xv82 ws radial82) 19 1 = true := by decide +kernel
theorem xc82_20 : block (columnOK false false xv82 ws radial82) 20 1 = true := by decide +kernel
theorem xc82_21 : block (columnOK false false xv82 ws radial82) 21 1 = true := by decide +kernel
theorem xc82_22 : block (columnOK false false xv82 ws radial82) 22 1 = true := by decide +kernel
theorem xc82_23 : block (columnOK false false xv82 ws radial82) 23 1 = true := by decide +kernel
theorem xc82_24 : block (columnOK false false xv82 ws radial82) 24 1 = true := by decide +kernel
theorem xc82_25 : block (columnOK false false xv82 ws radial82) 25 1 = true := by decide +kernel
theorem xc82_26 : block (columnOK false false xv82 ws radial82) 26 1 = true := by decide +kernel
theorem xc82_27 : block (columnOK false false xv82 ws radial82) 27 1 = true := by decide +kernel
theorem xc82_28 : block (columnOK false false xv82 ws radial82) 28 1 = true := by decide +kernel
theorem xc82_29 : block (columnOK false false xv82 ws radial82) 29 1 = true := by decide +kernel
theorem xc82_30 : block (columnOK false false xv82 ws radial82) 30 1 = true := by decide +kernel
theorem xc82_31 : block (columnOK false false xv82 ws radial82) 31 1 = true := by decide +kernel
theorem xc82_32 : block (columnOK false false xv82 ws radial82) 32 1 = true := by decide +kernel
theorem xc82_33 : block (columnOK false false xv82 ws radial82) 33 1 = true := by decide +kernel
theorem xc82_34 : block (columnOK false false xv82 ws radial82) 34 1 = true := by decide +kernel
theorem xc82_35 : block (columnOK false false xv82 ws radial82) 35 1 = true := by decide +kernel
theorem xc82_36 : block (columnOK false false xv82 ws radial82) 36 1 = true := by decide +kernel
theorem xc82_37 : block (columnOK false false xv82 ws radial82) 37 1 = true := by decide +kernel
theorem xc82_38 : block (columnOK false false xv82 ws radial82) 38 1 = true := by decide +kernel
theorem xc82_39 : block (columnOK false false xv82 ws radial82) 39 1 = true := by decide +kernel
theorem xc82_40 : block (columnOK false false xv82 ws radial82) 40 1 = true := by decide +kernel
theorem xc82_41 : block (columnOK false false xv82 ws radial82) 41 1 = true := by decide +kernel
theorem xc82_42 : block (columnOK false false xv82 ws radial82) 42 1 = true := by decide +kernel
theorem xc82_43 : block (columnOK false false xv82 ws radial82) 43 1 = true := by decide +kernel
theorem xc82_44 : block (columnOK false false xv82 ws radial82) 44 1 = true := by decide +kernel
theorem xc82_45 : block (columnOK false false xv82 ws radial82) 45 1 = true := by decide +kernel
theorem xc82_46 : block (columnOK false false xv82 ws radial82) 46 1 = true := by decide +kernel
theorem xc82_47 : block (columnOK false false xv82 ws radial82) 47 1 = true := by decide +kernel
theorem xc82_48 : block (columnOK false false xv82 ws radial82) 48 1 = true := by decide +kernel
theorem xc82_49 : block (columnOK false false xv82 ws radial82) 49 1 = true := by decide +kernel
theorem xc82_50 : block (columnOK false false xv82 ws radial82) 50 1 = true := by decide +kernel
theorem xc82_51 : block (columnOK false false xv82 ws radial82) 51 1 = true := by decide +kernel
theorem xc82_52 : block (columnOK false false xv82 ws radial82) 52 1 = true := by decide +kernel
theorem xc82_53 : block (columnOK false false xv82 ws radial82) 53 1 = true := by decide +kernel
theorem xc82_54 : block (columnOK false false xv82 ws radial82) 54 1 = true := by decide +kernel
theorem xc82_55 : block (columnOK false false xv82 ws radial82) 55 1 = true := by decide +kernel
theorem xc82_56 : block (columnOK false false xv82 ws radial82) 56 1 = true := by decide +kernel
theorem xc82_57 : block (columnOK false false xv82 ws radial82) 57 1 = true := by decide +kernel
theorem xc82_58 : block (columnOK false false xv82 ws radial82) 58 1 = true := by decide +kernel
theorem xc82_59 : block (columnOK false false xv82 ws radial82) 59 1 = true := by decide +kernel
theorem xc82_60 : block (columnOK false false xv82 ws radial82) 60 1 = true := by decide +kernel
theorem xc82 : every (columnOK false false xv82 ws radial82) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc82_0 xc82_1 rfl rfl) xc82_2 rfl rfl) xc82_3 rfl rfl) xc82_4 rfl rfl) xc82_5 rfl rfl) xc82_6 rfl rfl) xc82_7 rfl rfl) xc82_8 rfl rfl) xc82_9 rfl rfl) xc82_10 rfl rfl) xc82_11 rfl rfl) xc82_12 rfl rfl) xc82_13 rfl rfl) xc82_14 rfl rfl) xc82_15 rfl rfl) xc82_16 rfl rfl) xc82_17 rfl rfl) xc82_18 rfl rfl) xc82_19 rfl rfl) xc82_20 rfl rfl) xc82_21 rfl rfl) xc82_22 rfl rfl) xc82_23 rfl rfl) xc82_24 rfl rfl) xc82_25 rfl rfl) xc82_26 rfl rfl) xc82_27 rfl rfl) xc82_28 rfl rfl) xc82_29 rfl rfl) xc82_30 rfl rfl) xc82_31 rfl rfl) xc82_32 rfl rfl) xc82_33 rfl rfl) xc82_34 rfl rfl) xc82_35 rfl rfl) xc82_36 rfl rfl) xc82_37 rfl rfl) xc82_38 rfl rfl) xc82_39 rfl rfl) xc82_40 rfl rfl) xc82_41 rfl rfl) xc82_42 rfl rfl) xc82_43 rfl rfl) xc82_44 rfl rfl) xc82_45 rfl rfl) xc82_46 rfl rfl) xc82_47 rfl rfl) xc82_48 rfl rfl) xc82_49 rfl rfl) xc82_50 rfl rfl) xc82_51 rfl rfl) xc82_52 rfl rfl) xc82_53 rfl rfl) xc82_54 rfl rfl) xc82_55 rfl rfl) xc82_56 rfl rfl) xc82_57 rfl rfl) xc82_58 rfl rfl) xc82_59 rfl rfl) xc82_60 rfl rfl)
theorem xl82 : link 514 false false (evenRows (read x82)) xv82 ws radial82 = true :=
  linkFull xt82 xc82 (by decide +kernel)
