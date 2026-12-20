import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x40 : Data := xTaylor 40
theorem xr40_0 : block (radChecks 40 x40) 0 80 = true := radBlock_to_block 40 x40 0 80 (by decide +kernel)
theorem xr40_1 : block (radChecks 40 x40) 80 80 = true := radBlock_to_block 40 x40 80 80 (by decide +kernel)
theorem xr40_2 : block (radChecks 40 x40) 160 80 = true := radBlock_to_block 40 x40 160 80 (by decide +kernel)
theorem xr40_3 : block (radChecks 40 x40) 240 80 = true := radBlock_to_block 40 x40 240 80 (by decide +kernel)
theorem xr40_4 : block (radChecks 40 x40) 320 80 = true := radBlock_to_block 40 x40 320 80 (by decide +kernel)
theorem xr40_5 : block (radChecks 40 x40) 400 80 = true := radBlock_to_block 40 x40 400 80 (by decide +kernel)
theorem xr40_6 : block (radChecks 40 x40) 480 80 = true := radBlock_to_block 40 x40 480 80 (by decide +kernel)
theorem xr40_7 : block (radChecks 40 x40) 560 80 = true := radBlock_to_block 40 x40 560 80 (by decide +kernel)
theorem xr40_8 : block (radChecks 40 x40) 640 80 = true := radBlock_to_block 40 x40 640 80 (by decide +kernel)
theorem xr40_9 : block (radChecks 40 x40) 720 80 = true := radBlock_to_block 40 x40 720 80 (by decide +kernel)
theorem xr40_10 : block (radChecks 40 x40) 800 80 = true := radBlock_to_block 40 x40 800 80 (by decide +kernel)
theorem xr40_11 : block (radChecks 40 x40) 880 80 = true := radBlock_to_block 40 x40 880 80 (by decide +kernel)
theorem xr40_12 : block (radChecks 40 x40) 960 65 = true := radBlock_to_block 40 x40 960 65 (by decide +kernel)
theorem xr40 : radialOK (xcell 40) (read x40) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr40_0 xr40_1 rfl rfl) xr40_2 rfl rfl) xr40_3 rfl rfl) xr40_4 rfl rfl) xr40_5 rfl rfl) xr40_6 rfl rfl) xr40_7 rfl rfl) xr40_8 rfl rfl) xr40_9 rfl rfl) xr40_10 rfl rfl) xr40_11 rfl rfl) xr40_12 rfl rfl) (by decide +kernel)

def xv40 : PackedRows := xPacked 40
theorem xt40_0 : block (taylorOK (evenRows (read x40)) xv40) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 0 65 (by decide +kernel)
theorem xt40_1 : block (taylorOK (evenRows (read x40)) xv40) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 65 65 (by decide +kernel)
theorem xt40_2 : block (taylorOK (evenRows (read x40)) xv40) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 130 65 (by decide +kernel)
theorem xt40_3 : block (taylorOK (evenRows (read x40)) xv40) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 195 65 (by decide +kernel)
theorem xt40_4 : block (taylorOK (evenRows (read x40)) xv40) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 260 65 (by decide +kernel)
theorem xt40_5 : block (taylorOK (evenRows (read x40)) xv40) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 325 65 (by decide +kernel)
theorem xt40_6 : block (taylorOK (evenRows (read x40)) xv40) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 390 65 (by decide +kernel)
theorem xt40_7 : block (taylorOK (evenRows (read x40)) xv40) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x40 xv40 455 59 (by decide +kernel)
theorem xt40 : every (taylorOK (evenRows (read x40)) xv40) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt40_0 xt40_1 rfl rfl) xt40_2 rfl rfl) xt40_3 rfl rfl) xt40_4 rfl rfl) xt40_5 rfl rfl) xt40_6 rfl rfl) xt40_7 rfl rfl)
theorem xc40_0 : block (columnOK false false xv40 ws radial40) 0 1 = true := by decide +kernel
theorem xc40_1 : block (columnOK false false xv40 ws radial40) 1 1 = true := by decide +kernel
theorem xc40_2 : block (columnOK false false xv40 ws radial40) 2 1 = true := by decide +kernel
theorem xc40_3 : block (columnOK false false xv40 ws radial40) 3 1 = true := by decide +kernel
theorem xc40_4 : block (columnOK false false xv40 ws radial40) 4 1 = true := by decide +kernel
theorem xc40_5 : block (columnOK false false xv40 ws radial40) 5 1 = true := by decide +kernel
theorem xc40_6 : block (columnOK false false xv40 ws radial40) 6 1 = true := by decide +kernel
theorem xc40_7 : block (columnOK false false xv40 ws radial40) 7 1 = true := by decide +kernel
theorem xc40_8 : block (columnOK false false xv40 ws radial40) 8 1 = true := by decide +kernel
theorem xc40_9 : block (columnOK false false xv40 ws radial40) 9 1 = true := by decide +kernel
theorem xc40_10 : block (columnOK false false xv40 ws radial40) 10 1 = true := by decide +kernel
theorem xc40_11 : block (columnOK false false xv40 ws radial40) 11 1 = true := by decide +kernel
theorem xc40_12 : block (columnOK false false xv40 ws radial40) 12 1 = true := by decide +kernel
theorem xc40_13 : block (columnOK false false xv40 ws radial40) 13 1 = true := by decide +kernel
theorem xc40_14 : block (columnOK false false xv40 ws radial40) 14 1 = true := by decide +kernel
theorem xc40_15 : block (columnOK false false xv40 ws radial40) 15 1 = true := by decide +kernel
theorem xc40_16 : block (columnOK false false xv40 ws radial40) 16 1 = true := by decide +kernel
theorem xc40_17 : block (columnOK false false xv40 ws radial40) 17 1 = true := by decide +kernel
theorem xc40_18 : block (columnOK false false xv40 ws radial40) 18 1 = true := by decide +kernel
theorem xc40_19 : block (columnOK false false xv40 ws radial40) 19 1 = true := by decide +kernel
theorem xc40_20 : block (columnOK false false xv40 ws radial40) 20 1 = true := by decide +kernel
theorem xc40_21 : block (columnOK false false xv40 ws radial40) 21 1 = true := by decide +kernel
theorem xc40_22 : block (columnOK false false xv40 ws radial40) 22 1 = true := by decide +kernel
theorem xc40_23 : block (columnOK false false xv40 ws radial40) 23 1 = true := by decide +kernel
theorem xc40_24 : block (columnOK false false xv40 ws radial40) 24 1 = true := by decide +kernel
theorem xc40_25 : block (columnOK false false xv40 ws radial40) 25 1 = true := by decide +kernel
theorem xc40_26 : block (columnOK false false xv40 ws radial40) 26 1 = true := by decide +kernel
theorem xc40_27 : block (columnOK false false xv40 ws radial40) 27 1 = true := by decide +kernel
theorem xc40_28 : block (columnOK false false xv40 ws radial40) 28 1 = true := by decide +kernel
theorem xc40_29 : block (columnOK false false xv40 ws radial40) 29 1 = true := by decide +kernel
theorem xc40_30 : block (columnOK false false xv40 ws radial40) 30 1 = true := by decide +kernel
theorem xc40_31 : block (columnOK false false xv40 ws radial40) 31 1 = true := by decide +kernel
theorem xc40_32 : block (columnOK false false xv40 ws radial40) 32 1 = true := by decide +kernel
theorem xc40_33 : block (columnOK false false xv40 ws radial40) 33 1 = true := by decide +kernel
theorem xc40_34 : block (columnOK false false xv40 ws radial40) 34 1 = true := by decide +kernel
theorem xc40_35 : block (columnOK false false xv40 ws radial40) 35 1 = true := by decide +kernel
theorem xc40_36 : block (columnOK false false xv40 ws radial40) 36 1 = true := by decide +kernel
theorem xc40_37 : block (columnOK false false xv40 ws radial40) 37 1 = true := by decide +kernel
theorem xc40_38 : block (columnOK false false xv40 ws radial40) 38 1 = true := by decide +kernel
theorem xc40_39 : block (columnOK false false xv40 ws radial40) 39 1 = true := by decide +kernel
theorem xc40_40 : block (columnOK false false xv40 ws radial40) 40 1 = true := by decide +kernel
theorem xc40_41 : block (columnOK false false xv40 ws radial40) 41 1 = true := by decide +kernel
theorem xc40_42 : block (columnOK false false xv40 ws radial40) 42 1 = true := by decide +kernel
theorem xc40_43 : block (columnOK false false xv40 ws radial40) 43 1 = true := by decide +kernel
theorem xc40_44 : block (columnOK false false xv40 ws radial40) 44 1 = true := by decide +kernel
theorem xc40_45 : block (columnOK false false xv40 ws radial40) 45 1 = true := by decide +kernel
theorem xc40_46 : block (columnOK false false xv40 ws radial40) 46 1 = true := by decide +kernel
theorem xc40_47 : block (columnOK false false xv40 ws radial40) 47 1 = true := by decide +kernel
theorem xc40_48 : block (columnOK false false xv40 ws radial40) 48 1 = true := by decide +kernel
theorem xc40_49 : block (columnOK false false xv40 ws radial40) 49 1 = true := by decide +kernel
theorem xc40_50 : block (columnOK false false xv40 ws radial40) 50 1 = true := by decide +kernel
theorem xc40_51 : block (columnOK false false xv40 ws radial40) 51 1 = true := by decide +kernel
theorem xc40_52 : block (columnOK false false xv40 ws radial40) 52 1 = true := by decide +kernel
theorem xc40_53 : block (columnOK false false xv40 ws radial40) 53 1 = true := by decide +kernel
theorem xc40_54 : block (columnOK false false xv40 ws radial40) 54 1 = true := by decide +kernel
theorem xc40_55 : block (columnOK false false xv40 ws radial40) 55 1 = true := by decide +kernel
theorem xc40_56 : block (columnOK false false xv40 ws radial40) 56 1 = true := by decide +kernel
theorem xc40_57 : block (columnOK false false xv40 ws radial40) 57 1 = true := by decide +kernel
theorem xc40_58 : block (columnOK false false xv40 ws radial40) 58 1 = true := by decide +kernel
theorem xc40_59 : block (columnOK false false xv40 ws radial40) 59 1 = true := by decide +kernel
theorem xc40_60 : block (columnOK false false xv40 ws radial40) 60 1 = true := by decide +kernel
theorem xc40 : every (columnOK false false xv40 ws radial40) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc40_0 xc40_1 rfl rfl) xc40_2 rfl rfl) xc40_3 rfl rfl) xc40_4 rfl rfl) xc40_5 rfl rfl) xc40_6 rfl rfl) xc40_7 rfl rfl) xc40_8 rfl rfl) xc40_9 rfl rfl) xc40_10 rfl rfl) xc40_11 rfl rfl) xc40_12 rfl rfl) xc40_13 rfl rfl) xc40_14 rfl rfl) xc40_15 rfl rfl) xc40_16 rfl rfl) xc40_17 rfl rfl) xc40_18 rfl rfl) xc40_19 rfl rfl) xc40_20 rfl rfl) xc40_21 rfl rfl) xc40_22 rfl rfl) xc40_23 rfl rfl) xc40_24 rfl rfl) xc40_25 rfl rfl) xc40_26 rfl rfl) xc40_27 rfl rfl) xc40_28 rfl rfl) xc40_29 rfl rfl) xc40_30 rfl rfl) xc40_31 rfl rfl) xc40_32 rfl rfl) xc40_33 rfl rfl) xc40_34 rfl rfl) xc40_35 rfl rfl) xc40_36 rfl rfl) xc40_37 rfl rfl) xc40_38 rfl rfl) xc40_39 rfl rfl) xc40_40 rfl rfl) xc40_41 rfl rfl) xc40_42 rfl rfl) xc40_43 rfl rfl) xc40_44 rfl rfl) xc40_45 rfl rfl) xc40_46 rfl rfl) xc40_47 rfl rfl) xc40_48 rfl rfl) xc40_49 rfl rfl) xc40_50 rfl rfl) xc40_51 rfl rfl) xc40_52 rfl rfl) xc40_53 rfl rfl) xc40_54 rfl rfl) xc40_55 rfl rfl) xc40_56 rfl rfl) xc40_57 rfl rfl) xc40_58 rfl rfl) xc40_59 rfl rfl) xc40_60 rfl rfl)
theorem xl40 : link 514 false false (evenRows (read x40)) xv40 ws radial40 = true :=
  linkFull xt40 xc40 (by decide +kernel)
