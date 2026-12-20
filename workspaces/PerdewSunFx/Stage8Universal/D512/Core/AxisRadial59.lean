import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x59 : Data := xTaylor 59
theorem xr59_0 : block (radChecks 59 x59) 0 80 = true := radBlock_to_block 59 x59 0 80 (by decide +kernel)
theorem xr59_1 : block (radChecks 59 x59) 80 80 = true := radBlock_to_block 59 x59 80 80 (by decide +kernel)
theorem xr59_2 : block (radChecks 59 x59) 160 80 = true := radBlock_to_block 59 x59 160 80 (by decide +kernel)
theorem xr59_3 : block (radChecks 59 x59) 240 80 = true := radBlock_to_block 59 x59 240 80 (by decide +kernel)
theorem xr59_4 : block (radChecks 59 x59) 320 80 = true := radBlock_to_block 59 x59 320 80 (by decide +kernel)
theorem xr59_5 : block (radChecks 59 x59) 400 80 = true := radBlock_to_block 59 x59 400 80 (by decide +kernel)
theorem xr59_6 : block (radChecks 59 x59) 480 80 = true := radBlock_to_block 59 x59 480 80 (by decide +kernel)
theorem xr59_7 : block (radChecks 59 x59) 560 80 = true := radBlock_to_block 59 x59 560 80 (by decide +kernel)
theorem xr59_8 : block (radChecks 59 x59) 640 80 = true := radBlock_to_block 59 x59 640 80 (by decide +kernel)
theorem xr59_9 : block (radChecks 59 x59) 720 80 = true := radBlock_to_block 59 x59 720 80 (by decide +kernel)
theorem xr59_10 : block (radChecks 59 x59) 800 80 = true := radBlock_to_block 59 x59 800 80 (by decide +kernel)
theorem xr59_11 : block (radChecks 59 x59) 880 80 = true := radBlock_to_block 59 x59 880 80 (by decide +kernel)
theorem xr59_12 : block (radChecks 59 x59) 960 65 = true := radBlock_to_block 59 x59 960 65 (by decide +kernel)
theorem xr59 : radialOK (xcell 59) (read x59) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr59_0 xr59_1 rfl rfl) xr59_2 rfl rfl) xr59_3 rfl rfl) xr59_4 rfl rfl) xr59_5 rfl rfl) xr59_6 rfl rfl) xr59_7 rfl rfl) xr59_8 rfl rfl) xr59_9 rfl rfl) xr59_10 rfl rfl) xr59_11 rfl rfl) xr59_12 rfl rfl) (by decide +kernel)

def xv59 : PackedRows := xPacked 59
theorem xt59_0 : block (taylorOK (evenRows (read x59)) xv59) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 0 65 (by decide +kernel)
theorem xt59_1 : block (taylorOK (evenRows (read x59)) xv59) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 65 65 (by decide +kernel)
theorem xt59_2 : block (taylorOK (evenRows (read x59)) xv59) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 130 65 (by decide +kernel)
theorem xt59_3 : block (taylorOK (evenRows (read x59)) xv59) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 195 65 (by decide +kernel)
theorem xt59_4 : block (taylorOK (evenRows (read x59)) xv59) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 260 65 (by decide +kernel)
theorem xt59_5 : block (taylorOK (evenRows (read x59)) xv59) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 325 65 (by decide +kernel)
theorem xt59_6 : block (taylorOK (evenRows (read x59)) xv59) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 390 65 (by decide +kernel)
theorem xt59_7 : block (taylorOK (evenRows (read x59)) xv59) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x59 xv59 455 59 (by decide +kernel)
theorem xt59 : every (taylorOK (evenRows (read x59)) xv59) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt59_0 xt59_1 rfl rfl) xt59_2 rfl rfl) xt59_3 rfl rfl) xt59_4 rfl rfl) xt59_5 rfl rfl) xt59_6 rfl rfl) xt59_7 rfl rfl)
theorem xc59_0 : block (columnOK false false xv59 ws radial59) 0 1 = true := by decide +kernel
theorem xc59_1 : block (columnOK false false xv59 ws radial59) 1 1 = true := by decide +kernel
theorem xc59_2 : block (columnOK false false xv59 ws radial59) 2 1 = true := by decide +kernel
theorem xc59_3 : block (columnOK false false xv59 ws radial59) 3 1 = true := by decide +kernel
theorem xc59_4 : block (columnOK false false xv59 ws radial59) 4 1 = true := by decide +kernel
theorem xc59_5 : block (columnOK false false xv59 ws radial59) 5 1 = true := by decide +kernel
theorem xc59_6 : block (columnOK false false xv59 ws radial59) 6 1 = true := by decide +kernel
theorem xc59_7 : block (columnOK false false xv59 ws radial59) 7 1 = true := by decide +kernel
theorem xc59_8 : block (columnOK false false xv59 ws radial59) 8 1 = true := by decide +kernel
theorem xc59_9 : block (columnOK false false xv59 ws radial59) 9 1 = true := by decide +kernel
theorem xc59_10 : block (columnOK false false xv59 ws radial59) 10 1 = true := by decide +kernel
theorem xc59_11 : block (columnOK false false xv59 ws radial59) 11 1 = true := by decide +kernel
theorem xc59_12 : block (columnOK false false xv59 ws radial59) 12 1 = true := by decide +kernel
theorem xc59_13 : block (columnOK false false xv59 ws radial59) 13 1 = true := by decide +kernel
theorem xc59_14 : block (columnOK false false xv59 ws radial59) 14 1 = true := by decide +kernel
theorem xc59_15 : block (columnOK false false xv59 ws radial59) 15 1 = true := by decide +kernel
theorem xc59_16 : block (columnOK false false xv59 ws radial59) 16 1 = true := by decide +kernel
theorem xc59_17 : block (columnOK false false xv59 ws radial59) 17 1 = true := by decide +kernel
theorem xc59_18 : block (columnOK false false xv59 ws radial59) 18 1 = true := by decide +kernel
theorem xc59_19 : block (columnOK false false xv59 ws radial59) 19 1 = true := by decide +kernel
theorem xc59_20 : block (columnOK false false xv59 ws radial59) 20 1 = true := by decide +kernel
theorem xc59_21 : block (columnOK false false xv59 ws radial59) 21 1 = true := by decide +kernel
theorem xc59_22 : block (columnOK false false xv59 ws radial59) 22 1 = true := by decide +kernel
theorem xc59_23 : block (columnOK false false xv59 ws radial59) 23 1 = true := by decide +kernel
theorem xc59_24 : block (columnOK false false xv59 ws radial59) 24 1 = true := by decide +kernel
theorem xc59_25 : block (columnOK false false xv59 ws radial59) 25 1 = true := by decide +kernel
theorem xc59_26 : block (columnOK false false xv59 ws radial59) 26 1 = true := by decide +kernel
theorem xc59_27 : block (columnOK false false xv59 ws radial59) 27 1 = true := by decide +kernel
theorem xc59_28 : block (columnOK false false xv59 ws radial59) 28 1 = true := by decide +kernel
theorem xc59_29 : block (columnOK false false xv59 ws radial59) 29 1 = true := by decide +kernel
theorem xc59_30 : block (columnOK false false xv59 ws radial59) 30 1 = true := by decide +kernel
theorem xc59_31 : block (columnOK false false xv59 ws radial59) 31 1 = true := by decide +kernel
theorem xc59_32 : block (columnOK false false xv59 ws radial59) 32 1 = true := by decide +kernel
theorem xc59_33 : block (columnOK false false xv59 ws radial59) 33 1 = true := by decide +kernel
theorem xc59_34 : block (columnOK false false xv59 ws radial59) 34 1 = true := by decide +kernel
theorem xc59_35 : block (columnOK false false xv59 ws radial59) 35 1 = true := by decide +kernel
theorem xc59_36 : block (columnOK false false xv59 ws radial59) 36 1 = true := by decide +kernel
theorem xc59_37 : block (columnOK false false xv59 ws radial59) 37 1 = true := by decide +kernel
theorem xc59_38 : block (columnOK false false xv59 ws radial59) 38 1 = true := by decide +kernel
theorem xc59_39 : block (columnOK false false xv59 ws radial59) 39 1 = true := by decide +kernel
theorem xc59_40 : block (columnOK false false xv59 ws radial59) 40 1 = true := by decide +kernel
theorem xc59_41 : block (columnOK false false xv59 ws radial59) 41 1 = true := by decide +kernel
theorem xc59_42 : block (columnOK false false xv59 ws radial59) 42 1 = true := by decide +kernel
theorem xc59_43 : block (columnOK false false xv59 ws radial59) 43 1 = true := by decide +kernel
theorem xc59_44 : block (columnOK false false xv59 ws radial59) 44 1 = true := by decide +kernel
theorem xc59_45 : block (columnOK false false xv59 ws radial59) 45 1 = true := by decide +kernel
theorem xc59_46 : block (columnOK false false xv59 ws radial59) 46 1 = true := by decide +kernel
theorem xc59_47 : block (columnOK false false xv59 ws radial59) 47 1 = true := by decide +kernel
theorem xc59_48 : block (columnOK false false xv59 ws radial59) 48 1 = true := by decide +kernel
theorem xc59_49 : block (columnOK false false xv59 ws radial59) 49 1 = true := by decide +kernel
theorem xc59_50 : block (columnOK false false xv59 ws radial59) 50 1 = true := by decide +kernel
theorem xc59_51 : block (columnOK false false xv59 ws radial59) 51 1 = true := by decide +kernel
theorem xc59_52 : block (columnOK false false xv59 ws radial59) 52 1 = true := by decide +kernel
theorem xc59_53 : block (columnOK false false xv59 ws radial59) 53 1 = true := by decide +kernel
theorem xc59_54 : block (columnOK false false xv59 ws radial59) 54 1 = true := by decide +kernel
theorem xc59_55 : block (columnOK false false xv59 ws radial59) 55 1 = true := by decide +kernel
theorem xc59_56 : block (columnOK false false xv59 ws radial59) 56 1 = true := by decide +kernel
theorem xc59_57 : block (columnOK false false xv59 ws radial59) 57 1 = true := by decide +kernel
theorem xc59_58 : block (columnOK false false xv59 ws radial59) 58 1 = true := by decide +kernel
theorem xc59_59 : block (columnOK false false xv59 ws radial59) 59 1 = true := by decide +kernel
theorem xc59_60 : block (columnOK false false xv59 ws radial59) 60 1 = true := by decide +kernel
theorem xc59 : every (columnOK false false xv59 ws radial59) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc59_0 xc59_1 rfl rfl) xc59_2 rfl rfl) xc59_3 rfl rfl) xc59_4 rfl rfl) xc59_5 rfl rfl) xc59_6 rfl rfl) xc59_7 rfl rfl) xc59_8 rfl rfl) xc59_9 rfl rfl) xc59_10 rfl rfl) xc59_11 rfl rfl) xc59_12 rfl rfl) xc59_13 rfl rfl) xc59_14 rfl rfl) xc59_15 rfl rfl) xc59_16 rfl rfl) xc59_17 rfl rfl) xc59_18 rfl rfl) xc59_19 rfl rfl) xc59_20 rfl rfl) xc59_21 rfl rfl) xc59_22 rfl rfl) xc59_23 rfl rfl) xc59_24 rfl rfl) xc59_25 rfl rfl) xc59_26 rfl rfl) xc59_27 rfl rfl) xc59_28 rfl rfl) xc59_29 rfl rfl) xc59_30 rfl rfl) xc59_31 rfl rfl) xc59_32 rfl rfl) xc59_33 rfl rfl) xc59_34 rfl rfl) xc59_35 rfl rfl) xc59_36 rfl rfl) xc59_37 rfl rfl) xc59_38 rfl rfl) xc59_39 rfl rfl) xc59_40 rfl rfl) xc59_41 rfl rfl) xc59_42 rfl rfl) xc59_43 rfl rfl) xc59_44 rfl rfl) xc59_45 rfl rfl) xc59_46 rfl rfl) xc59_47 rfl rfl) xc59_48 rfl rfl) xc59_49 rfl rfl) xc59_50 rfl rfl) xc59_51 rfl rfl) xc59_52 rfl rfl) xc59_53 rfl rfl) xc59_54 rfl rfl) xc59_55 rfl rfl) xc59_56 rfl rfl) xc59_57 rfl rfl) xc59_58 rfl rfl) xc59_59 rfl rfl) xc59_60 rfl rfl)
theorem xl59 : link 514 false false (evenRows (read x59)) xv59 ws radial59 = true :=
  linkFull xt59 xc59 (by decide +kernel)
