import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x54 : Data := xTaylor 54
theorem xr54_0 : block (radChecks 54 x54) 0 80 = true := radBlock_to_block 54 x54 0 80 (by decide +kernel)
theorem xr54_1 : block (radChecks 54 x54) 80 80 = true := radBlock_to_block 54 x54 80 80 (by decide +kernel)
theorem xr54_2 : block (radChecks 54 x54) 160 80 = true := radBlock_to_block 54 x54 160 80 (by decide +kernel)
theorem xr54_3 : block (radChecks 54 x54) 240 80 = true := radBlock_to_block 54 x54 240 80 (by decide +kernel)
theorem xr54_4 : block (radChecks 54 x54) 320 80 = true := radBlock_to_block 54 x54 320 80 (by decide +kernel)
theorem xr54_5 : block (radChecks 54 x54) 400 80 = true := radBlock_to_block 54 x54 400 80 (by decide +kernel)
theorem xr54_6 : block (radChecks 54 x54) 480 80 = true := radBlock_to_block 54 x54 480 80 (by decide +kernel)
theorem xr54_7 : block (radChecks 54 x54) 560 80 = true := radBlock_to_block 54 x54 560 80 (by decide +kernel)
theorem xr54_8 : block (radChecks 54 x54) 640 80 = true := radBlock_to_block 54 x54 640 80 (by decide +kernel)
theorem xr54_9 : block (radChecks 54 x54) 720 80 = true := radBlock_to_block 54 x54 720 80 (by decide +kernel)
theorem xr54_10 : block (radChecks 54 x54) 800 80 = true := radBlock_to_block 54 x54 800 80 (by decide +kernel)
theorem xr54_11 : block (radChecks 54 x54) 880 80 = true := radBlock_to_block 54 x54 880 80 (by decide +kernel)
theorem xr54_12 : block (radChecks 54 x54) 960 65 = true := radBlock_to_block 54 x54 960 65 (by decide +kernel)
theorem xr54 : radialOK (xcell 54) (read x54) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr54_0 xr54_1 rfl rfl) xr54_2 rfl rfl) xr54_3 rfl rfl) xr54_4 rfl rfl) xr54_5 rfl rfl) xr54_6 rfl rfl) xr54_7 rfl rfl) xr54_8 rfl rfl) xr54_9 rfl rfl) xr54_10 rfl rfl) xr54_11 rfl rfl) xr54_12 rfl rfl) (by decide +kernel)

def xv54 : PackedRows := xPacked 54
theorem xt54_0 : block (taylorOK (evenRows (read x54)) xv54) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 0 65 (by decide +kernel)
theorem xt54_1 : block (taylorOK (evenRows (read x54)) xv54) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 65 65 (by decide +kernel)
theorem xt54_2 : block (taylorOK (evenRows (read x54)) xv54) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 130 65 (by decide +kernel)
theorem xt54_3 : block (taylorOK (evenRows (read x54)) xv54) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 195 65 (by decide +kernel)
theorem xt54_4 : block (taylorOK (evenRows (read x54)) xv54) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 260 65 (by decide +kernel)
theorem xt54_5 : block (taylorOK (evenRows (read x54)) xv54) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 325 65 (by decide +kernel)
theorem xt54_6 : block (taylorOK (evenRows (read x54)) xv54) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 390 65 (by decide +kernel)
theorem xt54_7 : block (taylorOK (evenRows (read x54)) xv54) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x54 xv54 455 59 (by decide +kernel)
theorem xt54 : every (taylorOK (evenRows (read x54)) xv54) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt54_0 xt54_1 rfl rfl) xt54_2 rfl rfl) xt54_3 rfl rfl) xt54_4 rfl rfl) xt54_5 rfl rfl) xt54_6 rfl rfl) xt54_7 rfl rfl)
theorem xc54_0 : block (columnOK false false xv54 ws radial54) 0 1 = true := by decide +kernel
theorem xc54_1 : block (columnOK false false xv54 ws radial54) 1 1 = true := by decide +kernel
theorem xc54_2 : block (columnOK false false xv54 ws radial54) 2 1 = true := by decide +kernel
theorem xc54_3 : block (columnOK false false xv54 ws radial54) 3 1 = true := by decide +kernel
theorem xc54_4 : block (columnOK false false xv54 ws radial54) 4 1 = true := by decide +kernel
theorem xc54_5 : block (columnOK false false xv54 ws radial54) 5 1 = true := by decide +kernel
theorem xc54_6 : block (columnOK false false xv54 ws radial54) 6 1 = true := by decide +kernel
theorem xc54_7 : block (columnOK false false xv54 ws radial54) 7 1 = true := by decide +kernel
theorem xc54_8 : block (columnOK false false xv54 ws radial54) 8 1 = true := by decide +kernel
theorem xc54_9 : block (columnOK false false xv54 ws radial54) 9 1 = true := by decide +kernel
theorem xc54_10 : block (columnOK false false xv54 ws radial54) 10 1 = true := by decide +kernel
theorem xc54_11 : block (columnOK false false xv54 ws radial54) 11 1 = true := by decide +kernel
theorem xc54_12 : block (columnOK false false xv54 ws radial54) 12 1 = true := by decide +kernel
theorem xc54_13 : block (columnOK false false xv54 ws radial54) 13 1 = true := by decide +kernel
theorem xc54_14 : block (columnOK false false xv54 ws radial54) 14 1 = true := by decide +kernel
theorem xc54_15 : block (columnOK false false xv54 ws radial54) 15 1 = true := by decide +kernel
theorem xc54_16 : block (columnOK false false xv54 ws radial54) 16 1 = true := by decide +kernel
theorem xc54_17 : block (columnOK false false xv54 ws radial54) 17 1 = true := by decide +kernel
theorem xc54_18 : block (columnOK false false xv54 ws radial54) 18 1 = true := by decide +kernel
theorem xc54_19 : block (columnOK false false xv54 ws radial54) 19 1 = true := by decide +kernel
theorem xc54_20 : block (columnOK false false xv54 ws radial54) 20 1 = true := by decide +kernel
theorem xc54_21 : block (columnOK false false xv54 ws radial54) 21 1 = true := by decide +kernel
theorem xc54_22 : block (columnOK false false xv54 ws radial54) 22 1 = true := by decide +kernel
theorem xc54_23 : block (columnOK false false xv54 ws radial54) 23 1 = true := by decide +kernel
theorem xc54_24 : block (columnOK false false xv54 ws radial54) 24 1 = true := by decide +kernel
theorem xc54_25 : block (columnOK false false xv54 ws radial54) 25 1 = true := by decide +kernel
theorem xc54_26 : block (columnOK false false xv54 ws radial54) 26 1 = true := by decide +kernel
theorem xc54_27 : block (columnOK false false xv54 ws radial54) 27 1 = true := by decide +kernel
theorem xc54_28 : block (columnOK false false xv54 ws radial54) 28 1 = true := by decide +kernel
theorem xc54_29 : block (columnOK false false xv54 ws radial54) 29 1 = true := by decide +kernel
theorem xc54_30 : block (columnOK false false xv54 ws radial54) 30 1 = true := by decide +kernel
theorem xc54_31 : block (columnOK false false xv54 ws radial54) 31 1 = true := by decide +kernel
theorem xc54_32 : block (columnOK false false xv54 ws radial54) 32 1 = true := by decide +kernel
theorem xc54_33 : block (columnOK false false xv54 ws radial54) 33 1 = true := by decide +kernel
theorem xc54_34 : block (columnOK false false xv54 ws radial54) 34 1 = true := by decide +kernel
theorem xc54_35 : block (columnOK false false xv54 ws radial54) 35 1 = true := by decide +kernel
theorem xc54_36 : block (columnOK false false xv54 ws radial54) 36 1 = true := by decide +kernel
theorem xc54_37 : block (columnOK false false xv54 ws radial54) 37 1 = true := by decide +kernel
theorem xc54_38 : block (columnOK false false xv54 ws radial54) 38 1 = true := by decide +kernel
theorem xc54_39 : block (columnOK false false xv54 ws radial54) 39 1 = true := by decide +kernel
theorem xc54_40 : block (columnOK false false xv54 ws radial54) 40 1 = true := by decide +kernel
theorem xc54_41 : block (columnOK false false xv54 ws radial54) 41 1 = true := by decide +kernel
theorem xc54_42 : block (columnOK false false xv54 ws radial54) 42 1 = true := by decide +kernel
theorem xc54_43 : block (columnOK false false xv54 ws radial54) 43 1 = true := by decide +kernel
theorem xc54_44 : block (columnOK false false xv54 ws radial54) 44 1 = true := by decide +kernel
theorem xc54_45 : block (columnOK false false xv54 ws radial54) 45 1 = true := by decide +kernel
theorem xc54_46 : block (columnOK false false xv54 ws radial54) 46 1 = true := by decide +kernel
theorem xc54_47 : block (columnOK false false xv54 ws radial54) 47 1 = true := by decide +kernel
theorem xc54_48 : block (columnOK false false xv54 ws radial54) 48 1 = true := by decide +kernel
theorem xc54_49 : block (columnOK false false xv54 ws radial54) 49 1 = true := by decide +kernel
theorem xc54_50 : block (columnOK false false xv54 ws radial54) 50 1 = true := by decide +kernel
theorem xc54_51 : block (columnOK false false xv54 ws radial54) 51 1 = true := by decide +kernel
theorem xc54_52 : block (columnOK false false xv54 ws radial54) 52 1 = true := by decide +kernel
theorem xc54_53 : block (columnOK false false xv54 ws radial54) 53 1 = true := by decide +kernel
theorem xc54_54 : block (columnOK false false xv54 ws radial54) 54 1 = true := by decide +kernel
theorem xc54_55 : block (columnOK false false xv54 ws radial54) 55 1 = true := by decide +kernel
theorem xc54_56 : block (columnOK false false xv54 ws radial54) 56 1 = true := by decide +kernel
theorem xc54_57 : block (columnOK false false xv54 ws radial54) 57 1 = true := by decide +kernel
theorem xc54_58 : block (columnOK false false xv54 ws radial54) 58 1 = true := by decide +kernel
theorem xc54_59 : block (columnOK false false xv54 ws radial54) 59 1 = true := by decide +kernel
theorem xc54_60 : block (columnOK false false xv54 ws radial54) 60 1 = true := by decide +kernel
theorem xc54 : every (columnOK false false xv54 ws radial54) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc54_0 xc54_1 rfl rfl) xc54_2 rfl rfl) xc54_3 rfl rfl) xc54_4 rfl rfl) xc54_5 rfl rfl) xc54_6 rfl rfl) xc54_7 rfl rfl) xc54_8 rfl rfl) xc54_9 rfl rfl) xc54_10 rfl rfl) xc54_11 rfl rfl) xc54_12 rfl rfl) xc54_13 rfl rfl) xc54_14 rfl rfl) xc54_15 rfl rfl) xc54_16 rfl rfl) xc54_17 rfl rfl) xc54_18 rfl rfl) xc54_19 rfl rfl) xc54_20 rfl rfl) xc54_21 rfl rfl) xc54_22 rfl rfl) xc54_23 rfl rfl) xc54_24 rfl rfl) xc54_25 rfl rfl) xc54_26 rfl rfl) xc54_27 rfl rfl) xc54_28 rfl rfl) xc54_29 rfl rfl) xc54_30 rfl rfl) xc54_31 rfl rfl) xc54_32 rfl rfl) xc54_33 rfl rfl) xc54_34 rfl rfl) xc54_35 rfl rfl) xc54_36 rfl rfl) xc54_37 rfl rfl) xc54_38 rfl rfl) xc54_39 rfl rfl) xc54_40 rfl rfl) xc54_41 rfl rfl) xc54_42 rfl rfl) xc54_43 rfl rfl) xc54_44 rfl rfl) xc54_45 rfl rfl) xc54_46 rfl rfl) xc54_47 rfl rfl) xc54_48 rfl rfl) xc54_49 rfl rfl) xc54_50 rfl rfl) xc54_51 rfl rfl) xc54_52 rfl rfl) xc54_53 rfl rfl) xc54_54 rfl rfl) xc54_55 rfl rfl) xc54_56 rfl rfl) xc54_57 rfl rfl) xc54_58 rfl rfl) xc54_59 rfl rfl) xc54_60 rfl rfl)
theorem xl54 : link 514 false false (evenRows (read x54)) xv54 ws radial54 = true :=
  linkFull xt54 xc54 (by decide +kernel)
