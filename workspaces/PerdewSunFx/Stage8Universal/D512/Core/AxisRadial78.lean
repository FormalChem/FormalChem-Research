import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x78 : Data := xTaylor 78
theorem xr78_0 : block (radChecks 78 x78) 0 80 = true := radBlock_to_block 78 x78 0 80 (by decide +kernel)
theorem xr78_1 : block (radChecks 78 x78) 80 80 = true := radBlock_to_block 78 x78 80 80 (by decide +kernel)
theorem xr78_2 : block (radChecks 78 x78) 160 80 = true := radBlock_to_block 78 x78 160 80 (by decide +kernel)
theorem xr78_3 : block (radChecks 78 x78) 240 80 = true := radBlock_to_block 78 x78 240 80 (by decide +kernel)
theorem xr78_4 : block (radChecks 78 x78) 320 80 = true := radBlock_to_block 78 x78 320 80 (by decide +kernel)
theorem xr78_5 : block (radChecks 78 x78) 400 80 = true := radBlock_to_block 78 x78 400 80 (by decide +kernel)
theorem xr78_6 : block (radChecks 78 x78) 480 80 = true := radBlock_to_block 78 x78 480 80 (by decide +kernel)
theorem xr78_7 : block (radChecks 78 x78) 560 80 = true := radBlock_to_block 78 x78 560 80 (by decide +kernel)
theorem xr78_8 : block (radChecks 78 x78) 640 80 = true := radBlock_to_block 78 x78 640 80 (by decide +kernel)
theorem xr78_9 : block (radChecks 78 x78) 720 80 = true := radBlock_to_block 78 x78 720 80 (by decide +kernel)
theorem xr78_10 : block (radChecks 78 x78) 800 80 = true := radBlock_to_block 78 x78 800 80 (by decide +kernel)
theorem xr78_11 : block (radChecks 78 x78) 880 80 = true := radBlock_to_block 78 x78 880 80 (by decide +kernel)
theorem xr78_12 : block (radChecks 78 x78) 960 65 = true := radBlock_to_block 78 x78 960 65 (by decide +kernel)
theorem xr78 : radialOK (xcell 78) (read x78) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr78_0 xr78_1 rfl rfl) xr78_2 rfl rfl) xr78_3 rfl rfl) xr78_4 rfl rfl) xr78_5 rfl rfl) xr78_6 rfl rfl) xr78_7 rfl rfl) xr78_8 rfl rfl) xr78_9 rfl rfl) xr78_10 rfl rfl) xr78_11 rfl rfl) xr78_12 rfl rfl) (by decide +kernel)

def xv78 : PackedRows := xPacked 78
theorem xt78_0 : block (taylorOK (evenRows (read x78)) xv78) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 0 65 (by decide +kernel)
theorem xt78_1 : block (taylorOK (evenRows (read x78)) xv78) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 65 65 (by decide +kernel)
theorem xt78_2 : block (taylorOK (evenRows (read x78)) xv78) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 130 65 (by decide +kernel)
theorem xt78_3 : block (taylorOK (evenRows (read x78)) xv78) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 195 65 (by decide +kernel)
theorem xt78_4 : block (taylorOK (evenRows (read x78)) xv78) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 260 65 (by decide +kernel)
theorem xt78_5 : block (taylorOK (evenRows (read x78)) xv78) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 325 65 (by decide +kernel)
theorem xt78_6 : block (taylorOK (evenRows (read x78)) xv78) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 390 65 (by decide +kernel)
theorem xt78_7 : block (taylorOK (evenRows (read x78)) xv78) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x78 xv78 455 59 (by decide +kernel)
theorem xt78 : every (taylorOK (evenRows (read x78)) xv78) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt78_0 xt78_1 rfl rfl) xt78_2 rfl rfl) xt78_3 rfl rfl) xt78_4 rfl rfl) xt78_5 rfl rfl) xt78_6 rfl rfl) xt78_7 rfl rfl)
theorem xc78_0 : block (columnOK false false xv78 ws radial78) 0 1 = true := by decide +kernel
theorem xc78_1 : block (columnOK false false xv78 ws radial78) 1 1 = true := by decide +kernel
theorem xc78_2 : block (columnOK false false xv78 ws radial78) 2 1 = true := by decide +kernel
theorem xc78_3 : block (columnOK false false xv78 ws radial78) 3 1 = true := by decide +kernel
theorem xc78_4 : block (columnOK false false xv78 ws radial78) 4 1 = true := by decide +kernel
theorem xc78_5 : block (columnOK false false xv78 ws radial78) 5 1 = true := by decide +kernel
theorem xc78_6 : block (columnOK false false xv78 ws radial78) 6 1 = true := by decide +kernel
theorem xc78_7 : block (columnOK false false xv78 ws radial78) 7 1 = true := by decide +kernel
theorem xc78_8 : block (columnOK false false xv78 ws radial78) 8 1 = true := by decide +kernel
theorem xc78_9 : block (columnOK false false xv78 ws radial78) 9 1 = true := by decide +kernel
theorem xc78_10 : block (columnOK false false xv78 ws radial78) 10 1 = true := by decide +kernel
theorem xc78_11 : block (columnOK false false xv78 ws radial78) 11 1 = true := by decide +kernel
theorem xc78_12 : block (columnOK false false xv78 ws radial78) 12 1 = true := by decide +kernel
theorem xc78_13 : block (columnOK false false xv78 ws radial78) 13 1 = true := by decide +kernel
theorem xc78_14 : block (columnOK false false xv78 ws radial78) 14 1 = true := by decide +kernel
theorem xc78_15 : block (columnOK false false xv78 ws radial78) 15 1 = true := by decide +kernel
theorem xc78_16 : block (columnOK false false xv78 ws radial78) 16 1 = true := by decide +kernel
theorem xc78_17 : block (columnOK false false xv78 ws radial78) 17 1 = true := by decide +kernel
theorem xc78_18 : block (columnOK false false xv78 ws radial78) 18 1 = true := by decide +kernel
theorem xc78_19 : block (columnOK false false xv78 ws radial78) 19 1 = true := by decide +kernel
theorem xc78_20 : block (columnOK false false xv78 ws radial78) 20 1 = true := by decide +kernel
theorem xc78_21 : block (columnOK false false xv78 ws radial78) 21 1 = true := by decide +kernel
theorem xc78_22 : block (columnOK false false xv78 ws radial78) 22 1 = true := by decide +kernel
theorem xc78_23 : block (columnOK false false xv78 ws radial78) 23 1 = true := by decide +kernel
theorem xc78_24 : block (columnOK false false xv78 ws radial78) 24 1 = true := by decide +kernel
theorem xc78_25 : block (columnOK false false xv78 ws radial78) 25 1 = true := by decide +kernel
theorem xc78_26 : block (columnOK false false xv78 ws radial78) 26 1 = true := by decide +kernel
theorem xc78_27 : block (columnOK false false xv78 ws radial78) 27 1 = true := by decide +kernel
theorem xc78_28 : block (columnOK false false xv78 ws radial78) 28 1 = true := by decide +kernel
theorem xc78_29 : block (columnOK false false xv78 ws radial78) 29 1 = true := by decide +kernel
theorem xc78_30 : block (columnOK false false xv78 ws radial78) 30 1 = true := by decide +kernel
theorem xc78_31 : block (columnOK false false xv78 ws radial78) 31 1 = true := by decide +kernel
theorem xc78_32 : block (columnOK false false xv78 ws radial78) 32 1 = true := by decide +kernel
theorem xc78_33 : block (columnOK false false xv78 ws radial78) 33 1 = true := by decide +kernel
theorem xc78_34 : block (columnOK false false xv78 ws radial78) 34 1 = true := by decide +kernel
theorem xc78_35 : block (columnOK false false xv78 ws radial78) 35 1 = true := by decide +kernel
theorem xc78_36 : block (columnOK false false xv78 ws radial78) 36 1 = true := by decide +kernel
theorem xc78_37 : block (columnOK false false xv78 ws radial78) 37 1 = true := by decide +kernel
theorem xc78_38 : block (columnOK false false xv78 ws radial78) 38 1 = true := by decide +kernel
theorem xc78_39 : block (columnOK false false xv78 ws radial78) 39 1 = true := by decide +kernel
theorem xc78_40 : block (columnOK false false xv78 ws radial78) 40 1 = true := by decide +kernel
theorem xc78_41 : block (columnOK false false xv78 ws radial78) 41 1 = true := by decide +kernel
theorem xc78_42 : block (columnOK false false xv78 ws radial78) 42 1 = true := by decide +kernel
theorem xc78_43 : block (columnOK false false xv78 ws radial78) 43 1 = true := by decide +kernel
theorem xc78_44 : block (columnOK false false xv78 ws radial78) 44 1 = true := by decide +kernel
theorem xc78_45 : block (columnOK false false xv78 ws radial78) 45 1 = true := by decide +kernel
theorem xc78_46 : block (columnOK false false xv78 ws radial78) 46 1 = true := by decide +kernel
theorem xc78_47 : block (columnOK false false xv78 ws radial78) 47 1 = true := by decide +kernel
theorem xc78_48 : block (columnOK false false xv78 ws radial78) 48 1 = true := by decide +kernel
theorem xc78_49 : block (columnOK false false xv78 ws radial78) 49 1 = true := by decide +kernel
theorem xc78_50 : block (columnOK false false xv78 ws radial78) 50 1 = true := by decide +kernel
theorem xc78_51 : block (columnOK false false xv78 ws radial78) 51 1 = true := by decide +kernel
theorem xc78_52 : block (columnOK false false xv78 ws radial78) 52 1 = true := by decide +kernel
theorem xc78_53 : block (columnOK false false xv78 ws radial78) 53 1 = true := by decide +kernel
theorem xc78_54 : block (columnOK false false xv78 ws radial78) 54 1 = true := by decide +kernel
theorem xc78_55 : block (columnOK false false xv78 ws radial78) 55 1 = true := by decide +kernel
theorem xc78_56 : block (columnOK false false xv78 ws radial78) 56 1 = true := by decide +kernel
theorem xc78_57 : block (columnOK false false xv78 ws radial78) 57 1 = true := by decide +kernel
theorem xc78_58 : block (columnOK false false xv78 ws radial78) 58 1 = true := by decide +kernel
theorem xc78_59 : block (columnOK false false xv78 ws radial78) 59 1 = true := by decide +kernel
theorem xc78_60 : block (columnOK false false xv78 ws radial78) 60 1 = true := by decide +kernel
theorem xc78 : every (columnOK false false xv78 ws radial78) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc78_0 xc78_1 rfl rfl) xc78_2 rfl rfl) xc78_3 rfl rfl) xc78_4 rfl rfl) xc78_5 rfl rfl) xc78_6 rfl rfl) xc78_7 rfl rfl) xc78_8 rfl rfl) xc78_9 rfl rfl) xc78_10 rfl rfl) xc78_11 rfl rfl) xc78_12 rfl rfl) xc78_13 rfl rfl) xc78_14 rfl rfl) xc78_15 rfl rfl) xc78_16 rfl rfl) xc78_17 rfl rfl) xc78_18 rfl rfl) xc78_19 rfl rfl) xc78_20 rfl rfl) xc78_21 rfl rfl) xc78_22 rfl rfl) xc78_23 rfl rfl) xc78_24 rfl rfl) xc78_25 rfl rfl) xc78_26 rfl rfl) xc78_27 rfl rfl) xc78_28 rfl rfl) xc78_29 rfl rfl) xc78_30 rfl rfl) xc78_31 rfl rfl) xc78_32 rfl rfl) xc78_33 rfl rfl) xc78_34 rfl rfl) xc78_35 rfl rfl) xc78_36 rfl rfl) xc78_37 rfl rfl) xc78_38 rfl rfl) xc78_39 rfl rfl) xc78_40 rfl rfl) xc78_41 rfl rfl) xc78_42 rfl rfl) xc78_43 rfl rfl) xc78_44 rfl rfl) xc78_45 rfl rfl) xc78_46 rfl rfl) xc78_47 rfl rfl) xc78_48 rfl rfl) xc78_49 rfl rfl) xc78_50 rfl rfl) xc78_51 rfl rfl) xc78_52 rfl rfl) xc78_53 rfl rfl) xc78_54 rfl rfl) xc78_55 rfl rfl) xc78_56 rfl rfl) xc78_57 rfl rfl) xc78_58 rfl rfl) xc78_59 rfl rfl) xc78_60 rfl rfl)
theorem xl78 : link 514 false false (evenRows (read x78)) xv78 ws radial78 = true :=
  linkFull xt78 xc78 (by decide +kernel)
