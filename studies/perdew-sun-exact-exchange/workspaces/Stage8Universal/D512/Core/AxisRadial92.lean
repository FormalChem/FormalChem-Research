import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x92 : Data := xTaylor 92
theorem xr92_0 : block (radChecks 92 x92) 0 80 = true := radBlock_to_block 92 x92 0 80 (by decide +kernel)
theorem xr92_1 : block (radChecks 92 x92) 80 80 = true := radBlock_to_block 92 x92 80 80 (by decide +kernel)
theorem xr92_2 : block (radChecks 92 x92) 160 80 = true := radBlock_to_block 92 x92 160 80 (by decide +kernel)
theorem xr92_3 : block (radChecks 92 x92) 240 80 = true := radBlock_to_block 92 x92 240 80 (by decide +kernel)
theorem xr92_4 : block (radChecks 92 x92) 320 80 = true := radBlock_to_block 92 x92 320 80 (by decide +kernel)
theorem xr92_5 : block (radChecks 92 x92) 400 80 = true := radBlock_to_block 92 x92 400 80 (by decide +kernel)
theorem xr92_6 : block (radChecks 92 x92) 480 80 = true := radBlock_to_block 92 x92 480 80 (by decide +kernel)
theorem xr92_7 : block (radChecks 92 x92) 560 80 = true := radBlock_to_block 92 x92 560 80 (by decide +kernel)
theorem xr92_8 : block (radChecks 92 x92) 640 80 = true := radBlock_to_block 92 x92 640 80 (by decide +kernel)
theorem xr92_9 : block (radChecks 92 x92) 720 80 = true := radBlock_to_block 92 x92 720 80 (by decide +kernel)
theorem xr92_10 : block (radChecks 92 x92) 800 80 = true := radBlock_to_block 92 x92 800 80 (by decide +kernel)
theorem xr92_11 : block (radChecks 92 x92) 880 80 = true := radBlock_to_block 92 x92 880 80 (by decide +kernel)
theorem xr92_12 : block (radChecks 92 x92) 960 65 = true := radBlock_to_block 92 x92 960 65 (by decide +kernel)
theorem xr92 : radialOK (xcell 92) (read x92) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr92_0 xr92_1 rfl rfl) xr92_2 rfl rfl) xr92_3 rfl rfl) xr92_4 rfl rfl) xr92_5 rfl rfl) xr92_6 rfl rfl) xr92_7 rfl rfl) xr92_8 rfl rfl) xr92_9 rfl rfl) xr92_10 rfl rfl) xr92_11 rfl rfl) xr92_12 rfl rfl) (by decide +kernel)

def xv92 : PackedRows := xPacked 92
theorem xt92_0 : block (taylorOK (evenRows (read x92)) xv92) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 0 65 (by decide +kernel)
theorem xt92_1 : block (taylorOK (evenRows (read x92)) xv92) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 65 65 (by decide +kernel)
theorem xt92_2 : block (taylorOK (evenRows (read x92)) xv92) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 130 65 (by decide +kernel)
theorem xt92_3 : block (taylorOK (evenRows (read x92)) xv92) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 195 65 (by decide +kernel)
theorem xt92_4 : block (taylorOK (evenRows (read x92)) xv92) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 260 65 (by decide +kernel)
theorem xt92_5 : block (taylorOK (evenRows (read x92)) xv92) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 325 65 (by decide +kernel)
theorem xt92_6 : block (taylorOK (evenRows (read x92)) xv92) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 390 65 (by decide +kernel)
theorem xt92_7 : block (taylorOK (evenRows (read x92)) xv92) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x92 xv92 455 59 (by decide +kernel)
theorem xt92 : every (taylorOK (evenRows (read x92)) xv92) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt92_0 xt92_1 rfl rfl) xt92_2 rfl rfl) xt92_3 rfl rfl) xt92_4 rfl rfl) xt92_5 rfl rfl) xt92_6 rfl rfl) xt92_7 rfl rfl)
theorem xc92_0 : block (columnOK false false xv92 ws radial92) 0 1 = true := by decide +kernel
theorem xc92_1 : block (columnOK false false xv92 ws radial92) 1 1 = true := by decide +kernel
theorem xc92_2 : block (columnOK false false xv92 ws radial92) 2 1 = true := by decide +kernel
theorem xc92_3 : block (columnOK false false xv92 ws radial92) 3 1 = true := by decide +kernel
theorem xc92_4 : block (columnOK false false xv92 ws radial92) 4 1 = true := by decide +kernel
theorem xc92_5 : block (columnOK false false xv92 ws radial92) 5 1 = true := by decide +kernel
theorem xc92_6 : block (columnOK false false xv92 ws radial92) 6 1 = true := by decide +kernel
theorem xc92_7 : block (columnOK false false xv92 ws radial92) 7 1 = true := by decide +kernel
theorem xc92_8 : block (columnOK false false xv92 ws radial92) 8 1 = true := by decide +kernel
theorem xc92_9 : block (columnOK false false xv92 ws radial92) 9 1 = true := by decide +kernel
theorem xc92_10 : block (columnOK false false xv92 ws radial92) 10 1 = true := by decide +kernel
theorem xc92_11 : block (columnOK false false xv92 ws radial92) 11 1 = true := by decide +kernel
theorem xc92_12 : block (columnOK false false xv92 ws radial92) 12 1 = true := by decide +kernel
theorem xc92_13 : block (columnOK false false xv92 ws radial92) 13 1 = true := by decide +kernel
theorem xc92_14 : block (columnOK false false xv92 ws radial92) 14 1 = true := by decide +kernel
theorem xc92_15 : block (columnOK false false xv92 ws radial92) 15 1 = true := by decide +kernel
theorem xc92_16 : block (columnOK false false xv92 ws radial92) 16 1 = true := by decide +kernel
theorem xc92_17 : block (columnOK false false xv92 ws radial92) 17 1 = true := by decide +kernel
theorem xc92_18 : block (columnOK false false xv92 ws radial92) 18 1 = true := by decide +kernel
theorem xc92_19 : block (columnOK false false xv92 ws radial92) 19 1 = true := by decide +kernel
theorem xc92_20 : block (columnOK false false xv92 ws radial92) 20 1 = true := by decide +kernel
theorem xc92_21 : block (columnOK false false xv92 ws radial92) 21 1 = true := by decide +kernel
theorem xc92_22 : block (columnOK false false xv92 ws radial92) 22 1 = true := by decide +kernel
theorem xc92_23 : block (columnOK false false xv92 ws radial92) 23 1 = true := by decide +kernel
theorem xc92_24 : block (columnOK false false xv92 ws radial92) 24 1 = true := by decide +kernel
theorem xc92_25 : block (columnOK false false xv92 ws radial92) 25 1 = true := by decide +kernel
theorem xc92_26 : block (columnOK false false xv92 ws radial92) 26 1 = true := by decide +kernel
theorem xc92_27 : block (columnOK false false xv92 ws radial92) 27 1 = true := by decide +kernel
theorem xc92_28 : block (columnOK false false xv92 ws radial92) 28 1 = true := by decide +kernel
theorem xc92_29 : block (columnOK false false xv92 ws radial92) 29 1 = true := by decide +kernel
theorem xc92_30 : block (columnOK false false xv92 ws radial92) 30 1 = true := by decide +kernel
theorem xc92_31 : block (columnOK false false xv92 ws radial92) 31 1 = true := by decide +kernel
theorem xc92_32 : block (columnOK false false xv92 ws radial92) 32 1 = true := by decide +kernel
theorem xc92_33 : block (columnOK false false xv92 ws radial92) 33 1 = true := by decide +kernel
theorem xc92_34 : block (columnOK false false xv92 ws radial92) 34 1 = true := by decide +kernel
theorem xc92_35 : block (columnOK false false xv92 ws radial92) 35 1 = true := by decide +kernel
theorem xc92_36 : block (columnOK false false xv92 ws radial92) 36 1 = true := by decide +kernel
theorem xc92_37 : block (columnOK false false xv92 ws radial92) 37 1 = true := by decide +kernel
theorem xc92_38 : block (columnOK false false xv92 ws radial92) 38 1 = true := by decide +kernel
theorem xc92_39 : block (columnOK false false xv92 ws radial92) 39 1 = true := by decide +kernel
theorem xc92_40 : block (columnOK false false xv92 ws radial92) 40 1 = true := by decide +kernel
theorem xc92_41 : block (columnOK false false xv92 ws radial92) 41 1 = true := by decide +kernel
theorem xc92_42 : block (columnOK false false xv92 ws radial92) 42 1 = true := by decide +kernel
theorem xc92_43 : block (columnOK false false xv92 ws radial92) 43 1 = true := by decide +kernel
theorem xc92_44 : block (columnOK false false xv92 ws radial92) 44 1 = true := by decide +kernel
theorem xc92_45 : block (columnOK false false xv92 ws radial92) 45 1 = true := by decide +kernel
theorem xc92_46 : block (columnOK false false xv92 ws radial92) 46 1 = true := by decide +kernel
theorem xc92_47 : block (columnOK false false xv92 ws radial92) 47 1 = true := by decide +kernel
theorem xc92_48 : block (columnOK false false xv92 ws radial92) 48 1 = true := by decide +kernel
theorem xc92_49 : block (columnOK false false xv92 ws radial92) 49 1 = true := by decide +kernel
theorem xc92_50 : block (columnOK false false xv92 ws radial92) 50 1 = true := by decide +kernel
theorem xc92_51 : block (columnOK false false xv92 ws radial92) 51 1 = true := by decide +kernel
theorem xc92_52 : block (columnOK false false xv92 ws radial92) 52 1 = true := by decide +kernel
theorem xc92_53 : block (columnOK false false xv92 ws radial92) 53 1 = true := by decide +kernel
theorem xc92_54 : block (columnOK false false xv92 ws radial92) 54 1 = true := by decide +kernel
theorem xc92_55 : block (columnOK false false xv92 ws radial92) 55 1 = true := by decide +kernel
theorem xc92_56 : block (columnOK false false xv92 ws radial92) 56 1 = true := by decide +kernel
theorem xc92_57 : block (columnOK false false xv92 ws radial92) 57 1 = true := by decide +kernel
theorem xc92_58 : block (columnOK false false xv92 ws radial92) 58 1 = true := by decide +kernel
theorem xc92_59 : block (columnOK false false xv92 ws radial92) 59 1 = true := by decide +kernel
theorem xc92_60 : block (columnOK false false xv92 ws radial92) 60 1 = true := by decide +kernel
theorem xc92 : every (columnOK false false xv92 ws radial92) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc92_0 xc92_1 rfl rfl) xc92_2 rfl rfl) xc92_3 rfl rfl) xc92_4 rfl rfl) xc92_5 rfl rfl) xc92_6 rfl rfl) xc92_7 rfl rfl) xc92_8 rfl rfl) xc92_9 rfl rfl) xc92_10 rfl rfl) xc92_11 rfl rfl) xc92_12 rfl rfl) xc92_13 rfl rfl) xc92_14 rfl rfl) xc92_15 rfl rfl) xc92_16 rfl rfl) xc92_17 rfl rfl) xc92_18 rfl rfl) xc92_19 rfl rfl) xc92_20 rfl rfl) xc92_21 rfl rfl) xc92_22 rfl rfl) xc92_23 rfl rfl) xc92_24 rfl rfl) xc92_25 rfl rfl) xc92_26 rfl rfl) xc92_27 rfl rfl) xc92_28 rfl rfl) xc92_29 rfl rfl) xc92_30 rfl rfl) xc92_31 rfl rfl) xc92_32 rfl rfl) xc92_33 rfl rfl) xc92_34 rfl rfl) xc92_35 rfl rfl) xc92_36 rfl rfl) xc92_37 rfl rfl) xc92_38 rfl rfl) xc92_39 rfl rfl) xc92_40 rfl rfl) xc92_41 rfl rfl) xc92_42 rfl rfl) xc92_43 rfl rfl) xc92_44 rfl rfl) xc92_45 rfl rfl) xc92_46 rfl rfl) xc92_47 rfl rfl) xc92_48 rfl rfl) xc92_49 rfl rfl) xc92_50 rfl rfl) xc92_51 rfl rfl) xc92_52 rfl rfl) xc92_53 rfl rfl) xc92_54 rfl rfl) xc92_55 rfl rfl) xc92_56 rfl rfl) xc92_57 rfl rfl) xc92_58 rfl rfl) xc92_59 rfl rfl) xc92_60 rfl rfl)
theorem xl92 : link 514 false false (evenRows (read x92)) xv92 ws radial92 = true :=
  linkFull xt92 xc92 (by decide +kernel)
