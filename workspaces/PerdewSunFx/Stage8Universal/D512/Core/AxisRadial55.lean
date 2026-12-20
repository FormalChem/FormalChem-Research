import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x55 : Data := xTaylor 55
theorem xr55_0 : block (radChecks 55 x55) 0 80 = true := radBlock_to_block 55 x55 0 80 (by decide +kernel)
theorem xr55_1 : block (radChecks 55 x55) 80 80 = true := radBlock_to_block 55 x55 80 80 (by decide +kernel)
theorem xr55_2 : block (radChecks 55 x55) 160 80 = true := radBlock_to_block 55 x55 160 80 (by decide +kernel)
theorem xr55_3 : block (radChecks 55 x55) 240 80 = true := radBlock_to_block 55 x55 240 80 (by decide +kernel)
theorem xr55_4 : block (radChecks 55 x55) 320 80 = true := radBlock_to_block 55 x55 320 80 (by decide +kernel)
theorem xr55_5 : block (radChecks 55 x55) 400 80 = true := radBlock_to_block 55 x55 400 80 (by decide +kernel)
theorem xr55_6 : block (radChecks 55 x55) 480 80 = true := radBlock_to_block 55 x55 480 80 (by decide +kernel)
theorem xr55_7 : block (radChecks 55 x55) 560 80 = true := radBlock_to_block 55 x55 560 80 (by decide +kernel)
theorem xr55_8 : block (radChecks 55 x55) 640 80 = true := radBlock_to_block 55 x55 640 80 (by decide +kernel)
theorem xr55_9 : block (radChecks 55 x55) 720 80 = true := radBlock_to_block 55 x55 720 80 (by decide +kernel)
theorem xr55_10 : block (radChecks 55 x55) 800 80 = true := radBlock_to_block 55 x55 800 80 (by decide +kernel)
theorem xr55_11 : block (radChecks 55 x55) 880 80 = true := radBlock_to_block 55 x55 880 80 (by decide +kernel)
theorem xr55_12 : block (radChecks 55 x55) 960 65 = true := radBlock_to_block 55 x55 960 65 (by decide +kernel)
theorem xr55 : radialOK (xcell 55) (read x55) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr55_0 xr55_1 rfl rfl) xr55_2 rfl rfl) xr55_3 rfl rfl) xr55_4 rfl rfl) xr55_5 rfl rfl) xr55_6 rfl rfl) xr55_7 rfl rfl) xr55_8 rfl rfl) xr55_9 rfl rfl) xr55_10 rfl rfl) xr55_11 rfl rfl) xr55_12 rfl rfl) (by decide +kernel)

def xv55 : PackedRows := xPacked 55
theorem xt55_0 : block (taylorOK (evenRows (read x55)) xv55) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 0 65 (by decide +kernel)
theorem xt55_1 : block (taylorOK (evenRows (read x55)) xv55) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 65 65 (by decide +kernel)
theorem xt55_2 : block (taylorOK (evenRows (read x55)) xv55) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 130 65 (by decide +kernel)
theorem xt55_3 : block (taylorOK (evenRows (read x55)) xv55) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 195 65 (by decide +kernel)
theorem xt55_4 : block (taylorOK (evenRows (read x55)) xv55) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 260 65 (by decide +kernel)
theorem xt55_5 : block (taylorOK (evenRows (read x55)) xv55) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 325 65 (by decide +kernel)
theorem xt55_6 : block (taylorOK (evenRows (read x55)) xv55) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 390 65 (by decide +kernel)
theorem xt55_7 : block (taylorOK (evenRows (read x55)) xv55) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x55 xv55 455 59 (by decide +kernel)
theorem xt55 : every (taylorOK (evenRows (read x55)) xv55) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt55_0 xt55_1 rfl rfl) xt55_2 rfl rfl) xt55_3 rfl rfl) xt55_4 rfl rfl) xt55_5 rfl rfl) xt55_6 rfl rfl) xt55_7 rfl rfl)
theorem xc55_0 : block (columnOK false false xv55 ws radial55) 0 1 = true := by decide +kernel
theorem xc55_1 : block (columnOK false false xv55 ws radial55) 1 1 = true := by decide +kernel
theorem xc55_2 : block (columnOK false false xv55 ws radial55) 2 1 = true := by decide +kernel
theorem xc55_3 : block (columnOK false false xv55 ws radial55) 3 1 = true := by decide +kernel
theorem xc55_4 : block (columnOK false false xv55 ws radial55) 4 1 = true := by decide +kernel
theorem xc55_5 : block (columnOK false false xv55 ws radial55) 5 1 = true := by decide +kernel
theorem xc55_6 : block (columnOK false false xv55 ws radial55) 6 1 = true := by decide +kernel
theorem xc55_7 : block (columnOK false false xv55 ws radial55) 7 1 = true := by decide +kernel
theorem xc55_8 : block (columnOK false false xv55 ws radial55) 8 1 = true := by decide +kernel
theorem xc55_9 : block (columnOK false false xv55 ws radial55) 9 1 = true := by decide +kernel
theorem xc55_10 : block (columnOK false false xv55 ws radial55) 10 1 = true := by decide +kernel
theorem xc55_11 : block (columnOK false false xv55 ws radial55) 11 1 = true := by decide +kernel
theorem xc55_12 : block (columnOK false false xv55 ws radial55) 12 1 = true := by decide +kernel
theorem xc55_13 : block (columnOK false false xv55 ws radial55) 13 1 = true := by decide +kernel
theorem xc55_14 : block (columnOK false false xv55 ws radial55) 14 1 = true := by decide +kernel
theorem xc55_15 : block (columnOK false false xv55 ws radial55) 15 1 = true := by decide +kernel
theorem xc55_16 : block (columnOK false false xv55 ws radial55) 16 1 = true := by decide +kernel
theorem xc55_17 : block (columnOK false false xv55 ws radial55) 17 1 = true := by decide +kernel
theorem xc55_18 : block (columnOK false false xv55 ws radial55) 18 1 = true := by decide +kernel
theorem xc55_19 : block (columnOK false false xv55 ws radial55) 19 1 = true := by decide +kernel
theorem xc55_20 : block (columnOK false false xv55 ws radial55) 20 1 = true := by decide +kernel
theorem xc55_21 : block (columnOK false false xv55 ws radial55) 21 1 = true := by decide +kernel
theorem xc55_22 : block (columnOK false false xv55 ws radial55) 22 1 = true := by decide +kernel
theorem xc55_23 : block (columnOK false false xv55 ws radial55) 23 1 = true := by decide +kernel
theorem xc55_24 : block (columnOK false false xv55 ws radial55) 24 1 = true := by decide +kernel
theorem xc55_25 : block (columnOK false false xv55 ws radial55) 25 1 = true := by decide +kernel
theorem xc55_26 : block (columnOK false false xv55 ws radial55) 26 1 = true := by decide +kernel
theorem xc55_27 : block (columnOK false false xv55 ws radial55) 27 1 = true := by decide +kernel
theorem xc55_28 : block (columnOK false false xv55 ws radial55) 28 1 = true := by decide +kernel
theorem xc55_29 : block (columnOK false false xv55 ws radial55) 29 1 = true := by decide +kernel
theorem xc55_30 : block (columnOK false false xv55 ws radial55) 30 1 = true := by decide +kernel
theorem xc55_31 : block (columnOK false false xv55 ws radial55) 31 1 = true := by decide +kernel
theorem xc55_32 : block (columnOK false false xv55 ws radial55) 32 1 = true := by decide +kernel
theorem xc55_33 : block (columnOK false false xv55 ws radial55) 33 1 = true := by decide +kernel
theorem xc55_34 : block (columnOK false false xv55 ws radial55) 34 1 = true := by decide +kernel
theorem xc55_35 : block (columnOK false false xv55 ws radial55) 35 1 = true := by decide +kernel
theorem xc55_36 : block (columnOK false false xv55 ws radial55) 36 1 = true := by decide +kernel
theorem xc55_37 : block (columnOK false false xv55 ws radial55) 37 1 = true := by decide +kernel
theorem xc55_38 : block (columnOK false false xv55 ws radial55) 38 1 = true := by decide +kernel
theorem xc55_39 : block (columnOK false false xv55 ws radial55) 39 1 = true := by decide +kernel
theorem xc55_40 : block (columnOK false false xv55 ws radial55) 40 1 = true := by decide +kernel
theorem xc55_41 : block (columnOK false false xv55 ws radial55) 41 1 = true := by decide +kernel
theorem xc55_42 : block (columnOK false false xv55 ws radial55) 42 1 = true := by decide +kernel
theorem xc55_43 : block (columnOK false false xv55 ws radial55) 43 1 = true := by decide +kernel
theorem xc55_44 : block (columnOK false false xv55 ws radial55) 44 1 = true := by decide +kernel
theorem xc55_45 : block (columnOK false false xv55 ws radial55) 45 1 = true := by decide +kernel
theorem xc55_46 : block (columnOK false false xv55 ws radial55) 46 1 = true := by decide +kernel
theorem xc55_47 : block (columnOK false false xv55 ws radial55) 47 1 = true := by decide +kernel
theorem xc55_48 : block (columnOK false false xv55 ws radial55) 48 1 = true := by decide +kernel
theorem xc55_49 : block (columnOK false false xv55 ws radial55) 49 1 = true := by decide +kernel
theorem xc55_50 : block (columnOK false false xv55 ws radial55) 50 1 = true := by decide +kernel
theorem xc55_51 : block (columnOK false false xv55 ws radial55) 51 1 = true := by decide +kernel
theorem xc55_52 : block (columnOK false false xv55 ws radial55) 52 1 = true := by decide +kernel
theorem xc55_53 : block (columnOK false false xv55 ws radial55) 53 1 = true := by decide +kernel
theorem xc55_54 : block (columnOK false false xv55 ws radial55) 54 1 = true := by decide +kernel
theorem xc55_55 : block (columnOK false false xv55 ws radial55) 55 1 = true := by decide +kernel
theorem xc55_56 : block (columnOK false false xv55 ws radial55) 56 1 = true := by decide +kernel
theorem xc55_57 : block (columnOK false false xv55 ws radial55) 57 1 = true := by decide +kernel
theorem xc55_58 : block (columnOK false false xv55 ws radial55) 58 1 = true := by decide +kernel
theorem xc55_59 : block (columnOK false false xv55 ws radial55) 59 1 = true := by decide +kernel
theorem xc55_60 : block (columnOK false false xv55 ws radial55) 60 1 = true := by decide +kernel
theorem xc55 : every (columnOK false false xv55 ws radial55) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc55_0 xc55_1 rfl rfl) xc55_2 rfl rfl) xc55_3 rfl rfl) xc55_4 rfl rfl) xc55_5 rfl rfl) xc55_6 rfl rfl) xc55_7 rfl rfl) xc55_8 rfl rfl) xc55_9 rfl rfl) xc55_10 rfl rfl) xc55_11 rfl rfl) xc55_12 rfl rfl) xc55_13 rfl rfl) xc55_14 rfl rfl) xc55_15 rfl rfl) xc55_16 rfl rfl) xc55_17 rfl rfl) xc55_18 rfl rfl) xc55_19 rfl rfl) xc55_20 rfl rfl) xc55_21 rfl rfl) xc55_22 rfl rfl) xc55_23 rfl rfl) xc55_24 rfl rfl) xc55_25 rfl rfl) xc55_26 rfl rfl) xc55_27 rfl rfl) xc55_28 rfl rfl) xc55_29 rfl rfl) xc55_30 rfl rfl) xc55_31 rfl rfl) xc55_32 rfl rfl) xc55_33 rfl rfl) xc55_34 rfl rfl) xc55_35 rfl rfl) xc55_36 rfl rfl) xc55_37 rfl rfl) xc55_38 rfl rfl) xc55_39 rfl rfl) xc55_40 rfl rfl) xc55_41 rfl rfl) xc55_42 rfl rfl) xc55_43 rfl rfl) xc55_44 rfl rfl) xc55_45 rfl rfl) xc55_46 rfl rfl) xc55_47 rfl rfl) xc55_48 rfl rfl) xc55_49 rfl rfl) xc55_50 rfl rfl) xc55_51 rfl rfl) xc55_52 rfl rfl) xc55_53 rfl rfl) xc55_54 rfl rfl) xc55_55 rfl rfl) xc55_56 rfl rfl) xc55_57 rfl rfl) xc55_58 rfl rfl) xc55_59 rfl rfl) xc55_60 rfl rfl)
theorem xl55 : link 514 false false (evenRows (read x55)) xv55 ws radial55 = true :=
  linkFull xt55 xc55 (by decide +kernel)
