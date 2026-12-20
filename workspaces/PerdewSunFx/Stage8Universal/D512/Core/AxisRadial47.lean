import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x47 : Data := xTaylor 47
theorem xr47_0 : block (radChecks 47 x47) 0 80 = true := radBlock_to_block 47 x47 0 80 (by decide +kernel)
theorem xr47_1 : block (radChecks 47 x47) 80 80 = true := radBlock_to_block 47 x47 80 80 (by decide +kernel)
theorem xr47_2 : block (radChecks 47 x47) 160 80 = true := radBlock_to_block 47 x47 160 80 (by decide +kernel)
theorem xr47_3 : block (radChecks 47 x47) 240 80 = true := radBlock_to_block 47 x47 240 80 (by decide +kernel)
theorem xr47_4 : block (radChecks 47 x47) 320 80 = true := radBlock_to_block 47 x47 320 80 (by decide +kernel)
theorem xr47_5 : block (radChecks 47 x47) 400 80 = true := radBlock_to_block 47 x47 400 80 (by decide +kernel)
theorem xr47_6 : block (radChecks 47 x47) 480 80 = true := radBlock_to_block 47 x47 480 80 (by decide +kernel)
theorem xr47_7 : block (radChecks 47 x47) 560 80 = true := radBlock_to_block 47 x47 560 80 (by decide +kernel)
theorem xr47_8 : block (radChecks 47 x47) 640 80 = true := radBlock_to_block 47 x47 640 80 (by decide +kernel)
theorem xr47_9 : block (radChecks 47 x47) 720 80 = true := radBlock_to_block 47 x47 720 80 (by decide +kernel)
theorem xr47_10 : block (radChecks 47 x47) 800 80 = true := radBlock_to_block 47 x47 800 80 (by decide +kernel)
theorem xr47_11 : block (radChecks 47 x47) 880 80 = true := radBlock_to_block 47 x47 880 80 (by decide +kernel)
theorem xr47_12 : block (radChecks 47 x47) 960 65 = true := radBlock_to_block 47 x47 960 65 (by decide +kernel)
theorem xr47 : radialOK (xcell 47) (read x47) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr47_0 xr47_1 rfl rfl) xr47_2 rfl rfl) xr47_3 rfl rfl) xr47_4 rfl rfl) xr47_5 rfl rfl) xr47_6 rfl rfl) xr47_7 rfl rfl) xr47_8 rfl rfl) xr47_9 rfl rfl) xr47_10 rfl rfl) xr47_11 rfl rfl) xr47_12 rfl rfl) (by decide +kernel)

def xv47 : PackedRows := xPacked 47
theorem xt47_0 : block (taylorOK (evenRows (read x47)) xv47) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 0 65 (by decide +kernel)
theorem xt47_1 : block (taylorOK (evenRows (read x47)) xv47) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 65 65 (by decide +kernel)
theorem xt47_2 : block (taylorOK (evenRows (read x47)) xv47) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 130 65 (by decide +kernel)
theorem xt47_3 : block (taylorOK (evenRows (read x47)) xv47) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 195 65 (by decide +kernel)
theorem xt47_4 : block (taylorOK (evenRows (read x47)) xv47) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 260 65 (by decide +kernel)
theorem xt47_5 : block (taylorOK (evenRows (read x47)) xv47) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 325 65 (by decide +kernel)
theorem xt47_6 : block (taylorOK (evenRows (read x47)) xv47) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 390 65 (by decide +kernel)
theorem xt47_7 : block (taylorOK (evenRows (read x47)) xv47) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x47 xv47 455 59 (by decide +kernel)
theorem xt47 : every (taylorOK (evenRows (read x47)) xv47) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt47_0 xt47_1 rfl rfl) xt47_2 rfl rfl) xt47_3 rfl rfl) xt47_4 rfl rfl) xt47_5 rfl rfl) xt47_6 rfl rfl) xt47_7 rfl rfl)
theorem xc47_0 : block (columnOK false false xv47 ws radial47) 0 1 = true := by decide +kernel
theorem xc47_1 : block (columnOK false false xv47 ws radial47) 1 1 = true := by decide +kernel
theorem xc47_2 : block (columnOK false false xv47 ws radial47) 2 1 = true := by decide +kernel
theorem xc47_3 : block (columnOK false false xv47 ws radial47) 3 1 = true := by decide +kernel
theorem xc47_4 : block (columnOK false false xv47 ws radial47) 4 1 = true := by decide +kernel
theorem xc47_5 : block (columnOK false false xv47 ws radial47) 5 1 = true := by decide +kernel
theorem xc47_6 : block (columnOK false false xv47 ws radial47) 6 1 = true := by decide +kernel
theorem xc47_7 : block (columnOK false false xv47 ws radial47) 7 1 = true := by decide +kernel
theorem xc47_8 : block (columnOK false false xv47 ws radial47) 8 1 = true := by decide +kernel
theorem xc47_9 : block (columnOK false false xv47 ws radial47) 9 1 = true := by decide +kernel
theorem xc47_10 : block (columnOK false false xv47 ws radial47) 10 1 = true := by decide +kernel
theorem xc47_11 : block (columnOK false false xv47 ws radial47) 11 1 = true := by decide +kernel
theorem xc47_12 : block (columnOK false false xv47 ws radial47) 12 1 = true := by decide +kernel
theorem xc47_13 : block (columnOK false false xv47 ws radial47) 13 1 = true := by decide +kernel
theorem xc47_14 : block (columnOK false false xv47 ws radial47) 14 1 = true := by decide +kernel
theorem xc47_15 : block (columnOK false false xv47 ws radial47) 15 1 = true := by decide +kernel
theorem xc47_16 : block (columnOK false false xv47 ws radial47) 16 1 = true := by decide +kernel
theorem xc47_17 : block (columnOK false false xv47 ws radial47) 17 1 = true := by decide +kernel
theorem xc47_18 : block (columnOK false false xv47 ws radial47) 18 1 = true := by decide +kernel
theorem xc47_19 : block (columnOK false false xv47 ws radial47) 19 1 = true := by decide +kernel
theorem xc47_20 : block (columnOK false false xv47 ws radial47) 20 1 = true := by decide +kernel
theorem xc47_21 : block (columnOK false false xv47 ws radial47) 21 1 = true := by decide +kernel
theorem xc47_22 : block (columnOK false false xv47 ws radial47) 22 1 = true := by decide +kernel
theorem xc47_23 : block (columnOK false false xv47 ws radial47) 23 1 = true := by decide +kernel
theorem xc47_24 : block (columnOK false false xv47 ws radial47) 24 1 = true := by decide +kernel
theorem xc47_25 : block (columnOK false false xv47 ws radial47) 25 1 = true := by decide +kernel
theorem xc47_26 : block (columnOK false false xv47 ws radial47) 26 1 = true := by decide +kernel
theorem xc47_27 : block (columnOK false false xv47 ws radial47) 27 1 = true := by decide +kernel
theorem xc47_28 : block (columnOK false false xv47 ws radial47) 28 1 = true := by decide +kernel
theorem xc47_29 : block (columnOK false false xv47 ws radial47) 29 1 = true := by decide +kernel
theorem xc47_30 : block (columnOK false false xv47 ws radial47) 30 1 = true := by decide +kernel
theorem xc47_31 : block (columnOK false false xv47 ws radial47) 31 1 = true := by decide +kernel
theorem xc47_32 : block (columnOK false false xv47 ws radial47) 32 1 = true := by decide +kernel
theorem xc47_33 : block (columnOK false false xv47 ws radial47) 33 1 = true := by decide +kernel
theorem xc47_34 : block (columnOK false false xv47 ws radial47) 34 1 = true := by decide +kernel
theorem xc47_35 : block (columnOK false false xv47 ws radial47) 35 1 = true := by decide +kernel
theorem xc47_36 : block (columnOK false false xv47 ws radial47) 36 1 = true := by decide +kernel
theorem xc47_37 : block (columnOK false false xv47 ws radial47) 37 1 = true := by decide +kernel
theorem xc47_38 : block (columnOK false false xv47 ws radial47) 38 1 = true := by decide +kernel
theorem xc47_39 : block (columnOK false false xv47 ws radial47) 39 1 = true := by decide +kernel
theorem xc47_40 : block (columnOK false false xv47 ws radial47) 40 1 = true := by decide +kernel
theorem xc47_41 : block (columnOK false false xv47 ws radial47) 41 1 = true := by decide +kernel
theorem xc47_42 : block (columnOK false false xv47 ws radial47) 42 1 = true := by decide +kernel
theorem xc47_43 : block (columnOK false false xv47 ws radial47) 43 1 = true := by decide +kernel
theorem xc47_44 : block (columnOK false false xv47 ws radial47) 44 1 = true := by decide +kernel
theorem xc47_45 : block (columnOK false false xv47 ws radial47) 45 1 = true := by decide +kernel
theorem xc47_46 : block (columnOK false false xv47 ws radial47) 46 1 = true := by decide +kernel
theorem xc47_47 : block (columnOK false false xv47 ws radial47) 47 1 = true := by decide +kernel
theorem xc47_48 : block (columnOK false false xv47 ws radial47) 48 1 = true := by decide +kernel
theorem xc47_49 : block (columnOK false false xv47 ws radial47) 49 1 = true := by decide +kernel
theorem xc47_50 : block (columnOK false false xv47 ws radial47) 50 1 = true := by decide +kernel
theorem xc47_51 : block (columnOK false false xv47 ws radial47) 51 1 = true := by decide +kernel
theorem xc47_52 : block (columnOK false false xv47 ws radial47) 52 1 = true := by decide +kernel
theorem xc47_53 : block (columnOK false false xv47 ws radial47) 53 1 = true := by decide +kernel
theorem xc47_54 : block (columnOK false false xv47 ws radial47) 54 1 = true := by decide +kernel
theorem xc47_55 : block (columnOK false false xv47 ws radial47) 55 1 = true := by decide +kernel
theorem xc47_56 : block (columnOK false false xv47 ws radial47) 56 1 = true := by decide +kernel
theorem xc47_57 : block (columnOK false false xv47 ws radial47) 57 1 = true := by decide +kernel
theorem xc47_58 : block (columnOK false false xv47 ws radial47) 58 1 = true := by decide +kernel
theorem xc47_59 : block (columnOK false false xv47 ws radial47) 59 1 = true := by decide +kernel
theorem xc47_60 : block (columnOK false false xv47 ws radial47) 60 1 = true := by decide +kernel
theorem xc47 : every (columnOK false false xv47 ws radial47) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc47_0 xc47_1 rfl rfl) xc47_2 rfl rfl) xc47_3 rfl rfl) xc47_4 rfl rfl) xc47_5 rfl rfl) xc47_6 rfl rfl) xc47_7 rfl rfl) xc47_8 rfl rfl) xc47_9 rfl rfl) xc47_10 rfl rfl) xc47_11 rfl rfl) xc47_12 rfl rfl) xc47_13 rfl rfl) xc47_14 rfl rfl) xc47_15 rfl rfl) xc47_16 rfl rfl) xc47_17 rfl rfl) xc47_18 rfl rfl) xc47_19 rfl rfl) xc47_20 rfl rfl) xc47_21 rfl rfl) xc47_22 rfl rfl) xc47_23 rfl rfl) xc47_24 rfl rfl) xc47_25 rfl rfl) xc47_26 rfl rfl) xc47_27 rfl rfl) xc47_28 rfl rfl) xc47_29 rfl rfl) xc47_30 rfl rfl) xc47_31 rfl rfl) xc47_32 rfl rfl) xc47_33 rfl rfl) xc47_34 rfl rfl) xc47_35 rfl rfl) xc47_36 rfl rfl) xc47_37 rfl rfl) xc47_38 rfl rfl) xc47_39 rfl rfl) xc47_40 rfl rfl) xc47_41 rfl rfl) xc47_42 rfl rfl) xc47_43 rfl rfl) xc47_44 rfl rfl) xc47_45 rfl rfl) xc47_46 rfl rfl) xc47_47 rfl rfl) xc47_48 rfl rfl) xc47_49 rfl rfl) xc47_50 rfl rfl) xc47_51 rfl rfl) xc47_52 rfl rfl) xc47_53 rfl rfl) xc47_54 rfl rfl) xc47_55 rfl rfl) xc47_56 rfl rfl) xc47_57 rfl rfl) xc47_58 rfl rfl) xc47_59 rfl rfl) xc47_60 rfl rfl)
theorem xl47 : link 514 false false (evenRows (read x47)) xv47 ws radial47 = true :=
  linkFull xt47 xc47 (by decide +kernel)
