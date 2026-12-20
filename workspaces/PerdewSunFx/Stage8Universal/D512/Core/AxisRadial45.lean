import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x45 : Data := xTaylor 45
theorem xr45_0 : block (radChecks 45 x45) 0 80 = true := radBlock_to_block 45 x45 0 80 (by decide +kernel)
theorem xr45_1 : block (radChecks 45 x45) 80 80 = true := radBlock_to_block 45 x45 80 80 (by decide +kernel)
theorem xr45_2 : block (radChecks 45 x45) 160 80 = true := radBlock_to_block 45 x45 160 80 (by decide +kernel)
theorem xr45_3 : block (radChecks 45 x45) 240 80 = true := radBlock_to_block 45 x45 240 80 (by decide +kernel)
theorem xr45_4 : block (radChecks 45 x45) 320 80 = true := radBlock_to_block 45 x45 320 80 (by decide +kernel)
theorem xr45_5 : block (radChecks 45 x45) 400 80 = true := radBlock_to_block 45 x45 400 80 (by decide +kernel)
theorem xr45_6 : block (radChecks 45 x45) 480 80 = true := radBlock_to_block 45 x45 480 80 (by decide +kernel)
theorem xr45_7 : block (radChecks 45 x45) 560 80 = true := radBlock_to_block 45 x45 560 80 (by decide +kernel)
theorem xr45_8 : block (radChecks 45 x45) 640 80 = true := radBlock_to_block 45 x45 640 80 (by decide +kernel)
theorem xr45_9 : block (radChecks 45 x45) 720 80 = true := radBlock_to_block 45 x45 720 80 (by decide +kernel)
theorem xr45_10 : block (radChecks 45 x45) 800 80 = true := radBlock_to_block 45 x45 800 80 (by decide +kernel)
theorem xr45_11 : block (radChecks 45 x45) 880 80 = true := radBlock_to_block 45 x45 880 80 (by decide +kernel)
theorem xr45_12 : block (radChecks 45 x45) 960 65 = true := radBlock_to_block 45 x45 960 65 (by decide +kernel)
theorem xr45 : radialOK (xcell 45) (read x45) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr45_0 xr45_1 rfl rfl) xr45_2 rfl rfl) xr45_3 rfl rfl) xr45_4 rfl rfl) xr45_5 rfl rfl) xr45_6 rfl rfl) xr45_7 rfl rfl) xr45_8 rfl rfl) xr45_9 rfl rfl) xr45_10 rfl rfl) xr45_11 rfl rfl) xr45_12 rfl rfl) (by decide +kernel)

def xv45 : PackedRows := xPacked 45
theorem xt45_0 : block (taylorOK (evenRows (read x45)) xv45) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 0 65 (by decide +kernel)
theorem xt45_1 : block (taylorOK (evenRows (read x45)) xv45) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 65 65 (by decide +kernel)
theorem xt45_2 : block (taylorOK (evenRows (read x45)) xv45) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 130 65 (by decide +kernel)
theorem xt45_3 : block (taylorOK (evenRows (read x45)) xv45) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 195 65 (by decide +kernel)
theorem xt45_4 : block (taylorOK (evenRows (read x45)) xv45) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 260 65 (by decide +kernel)
theorem xt45_5 : block (taylorOK (evenRows (read x45)) xv45) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 325 65 (by decide +kernel)
theorem xt45_6 : block (taylorOK (evenRows (read x45)) xv45) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 390 65 (by decide +kernel)
theorem xt45_7 : block (taylorOK (evenRows (read x45)) xv45) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x45 xv45 455 59 (by decide +kernel)
theorem xt45 : every (taylorOK (evenRows (read x45)) xv45) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt45_0 xt45_1 rfl rfl) xt45_2 rfl rfl) xt45_3 rfl rfl) xt45_4 rfl rfl) xt45_5 rfl rfl) xt45_6 rfl rfl) xt45_7 rfl rfl)
theorem xc45_0 : block (columnOK false false xv45 ws radial45) 0 1 = true := by decide +kernel
theorem xc45_1 : block (columnOK false false xv45 ws radial45) 1 1 = true := by decide +kernel
theorem xc45_2 : block (columnOK false false xv45 ws radial45) 2 1 = true := by decide +kernel
theorem xc45_3 : block (columnOK false false xv45 ws radial45) 3 1 = true := by decide +kernel
theorem xc45_4 : block (columnOK false false xv45 ws radial45) 4 1 = true := by decide +kernel
theorem xc45_5 : block (columnOK false false xv45 ws radial45) 5 1 = true := by decide +kernel
theorem xc45_6 : block (columnOK false false xv45 ws radial45) 6 1 = true := by decide +kernel
theorem xc45_7 : block (columnOK false false xv45 ws radial45) 7 1 = true := by decide +kernel
theorem xc45_8 : block (columnOK false false xv45 ws radial45) 8 1 = true := by decide +kernel
theorem xc45_9 : block (columnOK false false xv45 ws radial45) 9 1 = true := by decide +kernel
theorem xc45_10 : block (columnOK false false xv45 ws radial45) 10 1 = true := by decide +kernel
theorem xc45_11 : block (columnOK false false xv45 ws radial45) 11 1 = true := by decide +kernel
theorem xc45_12 : block (columnOK false false xv45 ws radial45) 12 1 = true := by decide +kernel
theorem xc45_13 : block (columnOK false false xv45 ws radial45) 13 1 = true := by decide +kernel
theorem xc45_14 : block (columnOK false false xv45 ws radial45) 14 1 = true := by decide +kernel
theorem xc45_15 : block (columnOK false false xv45 ws radial45) 15 1 = true := by decide +kernel
theorem xc45_16 : block (columnOK false false xv45 ws radial45) 16 1 = true := by decide +kernel
theorem xc45_17 : block (columnOK false false xv45 ws radial45) 17 1 = true := by decide +kernel
theorem xc45_18 : block (columnOK false false xv45 ws radial45) 18 1 = true := by decide +kernel
theorem xc45_19 : block (columnOK false false xv45 ws radial45) 19 1 = true := by decide +kernel
theorem xc45_20 : block (columnOK false false xv45 ws radial45) 20 1 = true := by decide +kernel
theorem xc45_21 : block (columnOK false false xv45 ws radial45) 21 1 = true := by decide +kernel
theorem xc45_22 : block (columnOK false false xv45 ws radial45) 22 1 = true := by decide +kernel
theorem xc45_23 : block (columnOK false false xv45 ws radial45) 23 1 = true := by decide +kernel
theorem xc45_24 : block (columnOK false false xv45 ws radial45) 24 1 = true := by decide +kernel
theorem xc45_25 : block (columnOK false false xv45 ws radial45) 25 1 = true := by decide +kernel
theorem xc45_26 : block (columnOK false false xv45 ws radial45) 26 1 = true := by decide +kernel
theorem xc45_27 : block (columnOK false false xv45 ws radial45) 27 1 = true := by decide +kernel
theorem xc45_28 : block (columnOK false false xv45 ws radial45) 28 1 = true := by decide +kernel
theorem xc45_29 : block (columnOK false false xv45 ws radial45) 29 1 = true := by decide +kernel
theorem xc45_30 : block (columnOK false false xv45 ws radial45) 30 1 = true := by decide +kernel
theorem xc45_31 : block (columnOK false false xv45 ws radial45) 31 1 = true := by decide +kernel
theorem xc45_32 : block (columnOK false false xv45 ws radial45) 32 1 = true := by decide +kernel
theorem xc45_33 : block (columnOK false false xv45 ws radial45) 33 1 = true := by decide +kernel
theorem xc45_34 : block (columnOK false false xv45 ws radial45) 34 1 = true := by decide +kernel
theorem xc45_35 : block (columnOK false false xv45 ws radial45) 35 1 = true := by decide +kernel
theorem xc45_36 : block (columnOK false false xv45 ws radial45) 36 1 = true := by decide +kernel
theorem xc45_37 : block (columnOK false false xv45 ws radial45) 37 1 = true := by decide +kernel
theorem xc45_38 : block (columnOK false false xv45 ws radial45) 38 1 = true := by decide +kernel
theorem xc45_39 : block (columnOK false false xv45 ws radial45) 39 1 = true := by decide +kernel
theorem xc45_40 : block (columnOK false false xv45 ws radial45) 40 1 = true := by decide +kernel
theorem xc45_41 : block (columnOK false false xv45 ws radial45) 41 1 = true := by decide +kernel
theorem xc45_42 : block (columnOK false false xv45 ws radial45) 42 1 = true := by decide +kernel
theorem xc45_43 : block (columnOK false false xv45 ws radial45) 43 1 = true := by decide +kernel
theorem xc45_44 : block (columnOK false false xv45 ws radial45) 44 1 = true := by decide +kernel
theorem xc45_45 : block (columnOK false false xv45 ws radial45) 45 1 = true := by decide +kernel
theorem xc45_46 : block (columnOK false false xv45 ws radial45) 46 1 = true := by decide +kernel
theorem xc45_47 : block (columnOK false false xv45 ws radial45) 47 1 = true := by decide +kernel
theorem xc45_48 : block (columnOK false false xv45 ws radial45) 48 1 = true := by decide +kernel
theorem xc45_49 : block (columnOK false false xv45 ws radial45) 49 1 = true := by decide +kernel
theorem xc45_50 : block (columnOK false false xv45 ws radial45) 50 1 = true := by decide +kernel
theorem xc45_51 : block (columnOK false false xv45 ws radial45) 51 1 = true := by decide +kernel
theorem xc45_52 : block (columnOK false false xv45 ws radial45) 52 1 = true := by decide +kernel
theorem xc45_53 : block (columnOK false false xv45 ws radial45) 53 1 = true := by decide +kernel
theorem xc45_54 : block (columnOK false false xv45 ws radial45) 54 1 = true := by decide +kernel
theorem xc45_55 : block (columnOK false false xv45 ws radial45) 55 1 = true := by decide +kernel
theorem xc45_56 : block (columnOK false false xv45 ws radial45) 56 1 = true := by decide +kernel
theorem xc45_57 : block (columnOK false false xv45 ws radial45) 57 1 = true := by decide +kernel
theorem xc45_58 : block (columnOK false false xv45 ws radial45) 58 1 = true := by decide +kernel
theorem xc45_59 : block (columnOK false false xv45 ws radial45) 59 1 = true := by decide +kernel
theorem xc45_60 : block (columnOK false false xv45 ws radial45) 60 1 = true := by decide +kernel
theorem xc45 : every (columnOK false false xv45 ws radial45) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc45_0 xc45_1 rfl rfl) xc45_2 rfl rfl) xc45_3 rfl rfl) xc45_4 rfl rfl) xc45_5 rfl rfl) xc45_6 rfl rfl) xc45_7 rfl rfl) xc45_8 rfl rfl) xc45_9 rfl rfl) xc45_10 rfl rfl) xc45_11 rfl rfl) xc45_12 rfl rfl) xc45_13 rfl rfl) xc45_14 rfl rfl) xc45_15 rfl rfl) xc45_16 rfl rfl) xc45_17 rfl rfl) xc45_18 rfl rfl) xc45_19 rfl rfl) xc45_20 rfl rfl) xc45_21 rfl rfl) xc45_22 rfl rfl) xc45_23 rfl rfl) xc45_24 rfl rfl) xc45_25 rfl rfl) xc45_26 rfl rfl) xc45_27 rfl rfl) xc45_28 rfl rfl) xc45_29 rfl rfl) xc45_30 rfl rfl) xc45_31 rfl rfl) xc45_32 rfl rfl) xc45_33 rfl rfl) xc45_34 rfl rfl) xc45_35 rfl rfl) xc45_36 rfl rfl) xc45_37 rfl rfl) xc45_38 rfl rfl) xc45_39 rfl rfl) xc45_40 rfl rfl) xc45_41 rfl rfl) xc45_42 rfl rfl) xc45_43 rfl rfl) xc45_44 rfl rfl) xc45_45 rfl rfl) xc45_46 rfl rfl) xc45_47 rfl rfl) xc45_48 rfl rfl) xc45_49 rfl rfl) xc45_50 rfl rfl) xc45_51 rfl rfl) xc45_52 rfl rfl) xc45_53 rfl rfl) xc45_54 rfl rfl) xc45_55 rfl rfl) xc45_56 rfl rfl) xc45_57 rfl rfl) xc45_58 rfl rfl) xc45_59 rfl rfl) xc45_60 rfl rfl)
theorem xl45 : link 514 false false (evenRows (read x45)) xv45 ws radial45 = true :=
  linkFull xt45 xc45 (by decide +kernel)
