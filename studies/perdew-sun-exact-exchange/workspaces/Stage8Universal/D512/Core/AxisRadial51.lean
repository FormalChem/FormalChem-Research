import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x51 : Data := xTaylor 51
theorem xr51_0 : block (radChecks 51 x51) 0 80 = true := radBlock_to_block 51 x51 0 80 (by decide +kernel)
theorem xr51_1 : block (radChecks 51 x51) 80 80 = true := radBlock_to_block 51 x51 80 80 (by decide +kernel)
theorem xr51_2 : block (radChecks 51 x51) 160 80 = true := radBlock_to_block 51 x51 160 80 (by decide +kernel)
theorem xr51_3 : block (radChecks 51 x51) 240 80 = true := radBlock_to_block 51 x51 240 80 (by decide +kernel)
theorem xr51_4 : block (radChecks 51 x51) 320 80 = true := radBlock_to_block 51 x51 320 80 (by decide +kernel)
theorem xr51_5 : block (radChecks 51 x51) 400 80 = true := radBlock_to_block 51 x51 400 80 (by decide +kernel)
theorem xr51_6 : block (radChecks 51 x51) 480 80 = true := radBlock_to_block 51 x51 480 80 (by decide +kernel)
theorem xr51_7 : block (radChecks 51 x51) 560 80 = true := radBlock_to_block 51 x51 560 80 (by decide +kernel)
theorem xr51_8 : block (radChecks 51 x51) 640 80 = true := radBlock_to_block 51 x51 640 80 (by decide +kernel)
theorem xr51_9 : block (radChecks 51 x51) 720 80 = true := radBlock_to_block 51 x51 720 80 (by decide +kernel)
theorem xr51_10 : block (radChecks 51 x51) 800 80 = true := radBlock_to_block 51 x51 800 80 (by decide +kernel)
theorem xr51_11 : block (radChecks 51 x51) 880 80 = true := radBlock_to_block 51 x51 880 80 (by decide +kernel)
theorem xr51_12 : block (radChecks 51 x51) 960 65 = true := radBlock_to_block 51 x51 960 65 (by decide +kernel)
theorem xr51 : radialOK (xcell 51) (read x51) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr51_0 xr51_1 rfl rfl) xr51_2 rfl rfl) xr51_3 rfl rfl) xr51_4 rfl rfl) xr51_5 rfl rfl) xr51_6 rfl rfl) xr51_7 rfl rfl) xr51_8 rfl rfl) xr51_9 rfl rfl) xr51_10 rfl rfl) xr51_11 rfl rfl) xr51_12 rfl rfl) (by decide +kernel)

def xv51 : PackedRows := xPacked 51
theorem xt51_0 : block (taylorOK (evenRows (read x51)) xv51) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 0 65 (by decide +kernel)
theorem xt51_1 : block (taylorOK (evenRows (read x51)) xv51) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 65 65 (by decide +kernel)
theorem xt51_2 : block (taylorOK (evenRows (read x51)) xv51) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 130 65 (by decide +kernel)
theorem xt51_3 : block (taylorOK (evenRows (read x51)) xv51) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 195 65 (by decide +kernel)
theorem xt51_4 : block (taylorOK (evenRows (read x51)) xv51) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 260 65 (by decide +kernel)
theorem xt51_5 : block (taylorOK (evenRows (read x51)) xv51) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 325 65 (by decide +kernel)
theorem xt51_6 : block (taylorOK (evenRows (read x51)) xv51) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 390 65 (by decide +kernel)
theorem xt51_7 : block (taylorOK (evenRows (read x51)) xv51) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x51 xv51 455 59 (by decide +kernel)
theorem xt51 : every (taylorOK (evenRows (read x51)) xv51) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt51_0 xt51_1 rfl rfl) xt51_2 rfl rfl) xt51_3 rfl rfl) xt51_4 rfl rfl) xt51_5 rfl rfl) xt51_6 rfl rfl) xt51_7 rfl rfl)
theorem xc51_0 : block (columnOK false false xv51 ws radial51) 0 1 = true := by decide +kernel
theorem xc51_1 : block (columnOK false false xv51 ws radial51) 1 1 = true := by decide +kernel
theorem xc51_2 : block (columnOK false false xv51 ws radial51) 2 1 = true := by decide +kernel
theorem xc51_3 : block (columnOK false false xv51 ws radial51) 3 1 = true := by decide +kernel
theorem xc51_4 : block (columnOK false false xv51 ws radial51) 4 1 = true := by decide +kernel
theorem xc51_5 : block (columnOK false false xv51 ws radial51) 5 1 = true := by decide +kernel
theorem xc51_6 : block (columnOK false false xv51 ws radial51) 6 1 = true := by decide +kernel
theorem xc51_7 : block (columnOK false false xv51 ws radial51) 7 1 = true := by decide +kernel
theorem xc51_8 : block (columnOK false false xv51 ws radial51) 8 1 = true := by decide +kernel
theorem xc51_9 : block (columnOK false false xv51 ws radial51) 9 1 = true := by decide +kernel
theorem xc51_10 : block (columnOK false false xv51 ws radial51) 10 1 = true := by decide +kernel
theorem xc51_11 : block (columnOK false false xv51 ws radial51) 11 1 = true := by decide +kernel
theorem xc51_12 : block (columnOK false false xv51 ws radial51) 12 1 = true := by decide +kernel
theorem xc51_13 : block (columnOK false false xv51 ws radial51) 13 1 = true := by decide +kernel
theorem xc51_14 : block (columnOK false false xv51 ws radial51) 14 1 = true := by decide +kernel
theorem xc51_15 : block (columnOK false false xv51 ws radial51) 15 1 = true := by decide +kernel
theorem xc51_16 : block (columnOK false false xv51 ws radial51) 16 1 = true := by decide +kernel
theorem xc51_17 : block (columnOK false false xv51 ws radial51) 17 1 = true := by decide +kernel
theorem xc51_18 : block (columnOK false false xv51 ws radial51) 18 1 = true := by decide +kernel
theorem xc51_19 : block (columnOK false false xv51 ws radial51) 19 1 = true := by decide +kernel
theorem xc51_20 : block (columnOK false false xv51 ws radial51) 20 1 = true := by decide +kernel
theorem xc51_21 : block (columnOK false false xv51 ws radial51) 21 1 = true := by decide +kernel
theorem xc51_22 : block (columnOK false false xv51 ws radial51) 22 1 = true := by decide +kernel
theorem xc51_23 : block (columnOK false false xv51 ws radial51) 23 1 = true := by decide +kernel
theorem xc51_24 : block (columnOK false false xv51 ws radial51) 24 1 = true := by decide +kernel
theorem xc51_25 : block (columnOK false false xv51 ws radial51) 25 1 = true := by decide +kernel
theorem xc51_26 : block (columnOK false false xv51 ws radial51) 26 1 = true := by decide +kernel
theorem xc51_27 : block (columnOK false false xv51 ws radial51) 27 1 = true := by decide +kernel
theorem xc51_28 : block (columnOK false false xv51 ws radial51) 28 1 = true := by decide +kernel
theorem xc51_29 : block (columnOK false false xv51 ws radial51) 29 1 = true := by decide +kernel
theorem xc51_30 : block (columnOK false false xv51 ws radial51) 30 1 = true := by decide +kernel
theorem xc51_31 : block (columnOK false false xv51 ws radial51) 31 1 = true := by decide +kernel
theorem xc51_32 : block (columnOK false false xv51 ws radial51) 32 1 = true := by decide +kernel
theorem xc51_33 : block (columnOK false false xv51 ws radial51) 33 1 = true := by decide +kernel
theorem xc51_34 : block (columnOK false false xv51 ws radial51) 34 1 = true := by decide +kernel
theorem xc51_35 : block (columnOK false false xv51 ws radial51) 35 1 = true := by decide +kernel
theorem xc51_36 : block (columnOK false false xv51 ws radial51) 36 1 = true := by decide +kernel
theorem xc51_37 : block (columnOK false false xv51 ws radial51) 37 1 = true := by decide +kernel
theorem xc51_38 : block (columnOK false false xv51 ws radial51) 38 1 = true := by decide +kernel
theorem xc51_39 : block (columnOK false false xv51 ws radial51) 39 1 = true := by decide +kernel
theorem xc51_40 : block (columnOK false false xv51 ws radial51) 40 1 = true := by decide +kernel
theorem xc51_41 : block (columnOK false false xv51 ws radial51) 41 1 = true := by decide +kernel
theorem xc51_42 : block (columnOK false false xv51 ws radial51) 42 1 = true := by decide +kernel
theorem xc51_43 : block (columnOK false false xv51 ws radial51) 43 1 = true := by decide +kernel
theorem xc51_44 : block (columnOK false false xv51 ws radial51) 44 1 = true := by decide +kernel
theorem xc51_45 : block (columnOK false false xv51 ws radial51) 45 1 = true := by decide +kernel
theorem xc51_46 : block (columnOK false false xv51 ws radial51) 46 1 = true := by decide +kernel
theorem xc51_47 : block (columnOK false false xv51 ws radial51) 47 1 = true := by decide +kernel
theorem xc51_48 : block (columnOK false false xv51 ws radial51) 48 1 = true := by decide +kernel
theorem xc51_49 : block (columnOK false false xv51 ws radial51) 49 1 = true := by decide +kernel
theorem xc51_50 : block (columnOK false false xv51 ws radial51) 50 1 = true := by decide +kernel
theorem xc51_51 : block (columnOK false false xv51 ws radial51) 51 1 = true := by decide +kernel
theorem xc51_52 : block (columnOK false false xv51 ws radial51) 52 1 = true := by decide +kernel
theorem xc51_53 : block (columnOK false false xv51 ws radial51) 53 1 = true := by decide +kernel
theorem xc51_54 : block (columnOK false false xv51 ws radial51) 54 1 = true := by decide +kernel
theorem xc51_55 : block (columnOK false false xv51 ws radial51) 55 1 = true := by decide +kernel
theorem xc51_56 : block (columnOK false false xv51 ws radial51) 56 1 = true := by decide +kernel
theorem xc51_57 : block (columnOK false false xv51 ws radial51) 57 1 = true := by decide +kernel
theorem xc51_58 : block (columnOK false false xv51 ws radial51) 58 1 = true := by decide +kernel
theorem xc51_59 : block (columnOK false false xv51 ws radial51) 59 1 = true := by decide +kernel
theorem xc51_60 : block (columnOK false false xv51 ws radial51) 60 1 = true := by decide +kernel
theorem xc51 : every (columnOK false false xv51 ws radial51) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc51_0 xc51_1 rfl rfl) xc51_2 rfl rfl) xc51_3 rfl rfl) xc51_4 rfl rfl) xc51_5 rfl rfl) xc51_6 rfl rfl) xc51_7 rfl rfl) xc51_8 rfl rfl) xc51_9 rfl rfl) xc51_10 rfl rfl) xc51_11 rfl rfl) xc51_12 rfl rfl) xc51_13 rfl rfl) xc51_14 rfl rfl) xc51_15 rfl rfl) xc51_16 rfl rfl) xc51_17 rfl rfl) xc51_18 rfl rfl) xc51_19 rfl rfl) xc51_20 rfl rfl) xc51_21 rfl rfl) xc51_22 rfl rfl) xc51_23 rfl rfl) xc51_24 rfl rfl) xc51_25 rfl rfl) xc51_26 rfl rfl) xc51_27 rfl rfl) xc51_28 rfl rfl) xc51_29 rfl rfl) xc51_30 rfl rfl) xc51_31 rfl rfl) xc51_32 rfl rfl) xc51_33 rfl rfl) xc51_34 rfl rfl) xc51_35 rfl rfl) xc51_36 rfl rfl) xc51_37 rfl rfl) xc51_38 rfl rfl) xc51_39 rfl rfl) xc51_40 rfl rfl) xc51_41 rfl rfl) xc51_42 rfl rfl) xc51_43 rfl rfl) xc51_44 rfl rfl) xc51_45 rfl rfl) xc51_46 rfl rfl) xc51_47 rfl rfl) xc51_48 rfl rfl) xc51_49 rfl rfl) xc51_50 rfl rfl) xc51_51 rfl rfl) xc51_52 rfl rfl) xc51_53 rfl rfl) xc51_54 rfl rfl) xc51_55 rfl rfl) xc51_56 rfl rfl) xc51_57 rfl rfl) xc51_58 rfl rfl) xc51_59 rfl rfl) xc51_60 rfl rfl)
theorem xl51 : link 514 false false (evenRows (read x51)) xv51 ws radial51 = true :=
  linkFull xt51 xc51 (by decide +kernel)
