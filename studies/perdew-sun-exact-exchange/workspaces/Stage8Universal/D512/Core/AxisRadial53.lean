import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x53 : Data := xTaylor 53
theorem xr53_0 : block (radChecks 53 x53) 0 80 = true := radBlock_to_block 53 x53 0 80 (by decide +kernel)
theorem xr53_1 : block (radChecks 53 x53) 80 80 = true := radBlock_to_block 53 x53 80 80 (by decide +kernel)
theorem xr53_2 : block (radChecks 53 x53) 160 80 = true := radBlock_to_block 53 x53 160 80 (by decide +kernel)
theorem xr53_3 : block (radChecks 53 x53) 240 80 = true := radBlock_to_block 53 x53 240 80 (by decide +kernel)
theorem xr53_4 : block (radChecks 53 x53) 320 80 = true := radBlock_to_block 53 x53 320 80 (by decide +kernel)
theorem xr53_5 : block (radChecks 53 x53) 400 80 = true := radBlock_to_block 53 x53 400 80 (by decide +kernel)
theorem xr53_6 : block (radChecks 53 x53) 480 80 = true := radBlock_to_block 53 x53 480 80 (by decide +kernel)
theorem xr53_7 : block (radChecks 53 x53) 560 80 = true := radBlock_to_block 53 x53 560 80 (by decide +kernel)
theorem xr53_8 : block (radChecks 53 x53) 640 80 = true := radBlock_to_block 53 x53 640 80 (by decide +kernel)
theorem xr53_9 : block (radChecks 53 x53) 720 80 = true := radBlock_to_block 53 x53 720 80 (by decide +kernel)
theorem xr53_10 : block (radChecks 53 x53) 800 80 = true := radBlock_to_block 53 x53 800 80 (by decide +kernel)
theorem xr53_11 : block (radChecks 53 x53) 880 80 = true := radBlock_to_block 53 x53 880 80 (by decide +kernel)
theorem xr53_12 : block (radChecks 53 x53) 960 65 = true := radBlock_to_block 53 x53 960 65 (by decide +kernel)
theorem xr53 : radialOK (xcell 53) (read x53) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr53_0 xr53_1 rfl rfl) xr53_2 rfl rfl) xr53_3 rfl rfl) xr53_4 rfl rfl) xr53_5 rfl rfl) xr53_6 rfl rfl) xr53_7 rfl rfl) xr53_8 rfl rfl) xr53_9 rfl rfl) xr53_10 rfl rfl) xr53_11 rfl rfl) xr53_12 rfl rfl) (by decide +kernel)

def xv53 : PackedRows := xPacked 53
theorem xt53_0 : block (taylorOK (evenRows (read x53)) xv53) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 0 65 (by decide +kernel)
theorem xt53_1 : block (taylorOK (evenRows (read x53)) xv53) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 65 65 (by decide +kernel)
theorem xt53_2 : block (taylorOK (evenRows (read x53)) xv53) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 130 65 (by decide +kernel)
theorem xt53_3 : block (taylorOK (evenRows (read x53)) xv53) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 195 65 (by decide +kernel)
theorem xt53_4 : block (taylorOK (evenRows (read x53)) xv53) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 260 65 (by decide +kernel)
theorem xt53_5 : block (taylorOK (evenRows (read x53)) xv53) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 325 65 (by decide +kernel)
theorem xt53_6 : block (taylorOK (evenRows (read x53)) xv53) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 390 65 (by decide +kernel)
theorem xt53_7 : block (taylorOK (evenRows (read x53)) xv53) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x53 xv53 455 59 (by decide +kernel)
theorem xt53 : every (taylorOK (evenRows (read x53)) xv53) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt53_0 xt53_1 rfl rfl) xt53_2 rfl rfl) xt53_3 rfl rfl) xt53_4 rfl rfl) xt53_5 rfl rfl) xt53_6 rfl rfl) xt53_7 rfl rfl)
theorem xc53_0 : block (columnOK false false xv53 ws radial53) 0 1 = true := by decide +kernel
theorem xc53_1 : block (columnOK false false xv53 ws radial53) 1 1 = true := by decide +kernel
theorem xc53_2 : block (columnOK false false xv53 ws radial53) 2 1 = true := by decide +kernel
theorem xc53_3 : block (columnOK false false xv53 ws radial53) 3 1 = true := by decide +kernel
theorem xc53_4 : block (columnOK false false xv53 ws radial53) 4 1 = true := by decide +kernel
theorem xc53_5 : block (columnOK false false xv53 ws radial53) 5 1 = true := by decide +kernel
theorem xc53_6 : block (columnOK false false xv53 ws radial53) 6 1 = true := by decide +kernel
theorem xc53_7 : block (columnOK false false xv53 ws radial53) 7 1 = true := by decide +kernel
theorem xc53_8 : block (columnOK false false xv53 ws radial53) 8 1 = true := by decide +kernel
theorem xc53_9 : block (columnOK false false xv53 ws radial53) 9 1 = true := by decide +kernel
theorem xc53_10 : block (columnOK false false xv53 ws radial53) 10 1 = true := by decide +kernel
theorem xc53_11 : block (columnOK false false xv53 ws radial53) 11 1 = true := by decide +kernel
theorem xc53_12 : block (columnOK false false xv53 ws radial53) 12 1 = true := by decide +kernel
theorem xc53_13 : block (columnOK false false xv53 ws radial53) 13 1 = true := by decide +kernel
theorem xc53_14 : block (columnOK false false xv53 ws radial53) 14 1 = true := by decide +kernel
theorem xc53_15 : block (columnOK false false xv53 ws radial53) 15 1 = true := by decide +kernel
theorem xc53_16 : block (columnOK false false xv53 ws radial53) 16 1 = true := by decide +kernel
theorem xc53_17 : block (columnOK false false xv53 ws radial53) 17 1 = true := by decide +kernel
theorem xc53_18 : block (columnOK false false xv53 ws radial53) 18 1 = true := by decide +kernel
theorem xc53_19 : block (columnOK false false xv53 ws radial53) 19 1 = true := by decide +kernel
theorem xc53_20 : block (columnOK false false xv53 ws radial53) 20 1 = true := by decide +kernel
theorem xc53_21 : block (columnOK false false xv53 ws radial53) 21 1 = true := by decide +kernel
theorem xc53_22 : block (columnOK false false xv53 ws radial53) 22 1 = true := by decide +kernel
theorem xc53_23 : block (columnOK false false xv53 ws radial53) 23 1 = true := by decide +kernel
theorem xc53_24 : block (columnOK false false xv53 ws radial53) 24 1 = true := by decide +kernel
theorem xc53_25 : block (columnOK false false xv53 ws radial53) 25 1 = true := by decide +kernel
theorem xc53_26 : block (columnOK false false xv53 ws radial53) 26 1 = true := by decide +kernel
theorem xc53_27 : block (columnOK false false xv53 ws radial53) 27 1 = true := by decide +kernel
theorem xc53_28 : block (columnOK false false xv53 ws radial53) 28 1 = true := by decide +kernel
theorem xc53_29 : block (columnOK false false xv53 ws radial53) 29 1 = true := by decide +kernel
theorem xc53_30 : block (columnOK false false xv53 ws radial53) 30 1 = true := by decide +kernel
theorem xc53_31 : block (columnOK false false xv53 ws radial53) 31 1 = true := by decide +kernel
theorem xc53_32 : block (columnOK false false xv53 ws radial53) 32 1 = true := by decide +kernel
theorem xc53_33 : block (columnOK false false xv53 ws radial53) 33 1 = true := by decide +kernel
theorem xc53_34 : block (columnOK false false xv53 ws radial53) 34 1 = true := by decide +kernel
theorem xc53_35 : block (columnOK false false xv53 ws radial53) 35 1 = true := by decide +kernel
theorem xc53_36 : block (columnOK false false xv53 ws radial53) 36 1 = true := by decide +kernel
theorem xc53_37 : block (columnOK false false xv53 ws radial53) 37 1 = true := by decide +kernel
theorem xc53_38 : block (columnOK false false xv53 ws radial53) 38 1 = true := by decide +kernel
theorem xc53_39 : block (columnOK false false xv53 ws radial53) 39 1 = true := by decide +kernel
theorem xc53_40 : block (columnOK false false xv53 ws radial53) 40 1 = true := by decide +kernel
theorem xc53_41 : block (columnOK false false xv53 ws radial53) 41 1 = true := by decide +kernel
theorem xc53_42 : block (columnOK false false xv53 ws radial53) 42 1 = true := by decide +kernel
theorem xc53_43 : block (columnOK false false xv53 ws radial53) 43 1 = true := by decide +kernel
theorem xc53_44 : block (columnOK false false xv53 ws radial53) 44 1 = true := by decide +kernel
theorem xc53_45 : block (columnOK false false xv53 ws radial53) 45 1 = true := by decide +kernel
theorem xc53_46 : block (columnOK false false xv53 ws radial53) 46 1 = true := by decide +kernel
theorem xc53_47 : block (columnOK false false xv53 ws radial53) 47 1 = true := by decide +kernel
theorem xc53_48 : block (columnOK false false xv53 ws radial53) 48 1 = true := by decide +kernel
theorem xc53_49 : block (columnOK false false xv53 ws radial53) 49 1 = true := by decide +kernel
theorem xc53_50 : block (columnOK false false xv53 ws radial53) 50 1 = true := by decide +kernel
theorem xc53_51 : block (columnOK false false xv53 ws radial53) 51 1 = true := by decide +kernel
theorem xc53_52 : block (columnOK false false xv53 ws radial53) 52 1 = true := by decide +kernel
theorem xc53_53 : block (columnOK false false xv53 ws radial53) 53 1 = true := by decide +kernel
theorem xc53_54 : block (columnOK false false xv53 ws radial53) 54 1 = true := by decide +kernel
theorem xc53_55 : block (columnOK false false xv53 ws radial53) 55 1 = true := by decide +kernel
theorem xc53_56 : block (columnOK false false xv53 ws radial53) 56 1 = true := by decide +kernel
theorem xc53_57 : block (columnOK false false xv53 ws radial53) 57 1 = true := by decide +kernel
theorem xc53_58 : block (columnOK false false xv53 ws radial53) 58 1 = true := by decide +kernel
theorem xc53_59 : block (columnOK false false xv53 ws radial53) 59 1 = true := by decide +kernel
theorem xc53_60 : block (columnOK false false xv53 ws radial53) 60 1 = true := by decide +kernel
theorem xc53 : every (columnOK false false xv53 ws radial53) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc53_0 xc53_1 rfl rfl) xc53_2 rfl rfl) xc53_3 rfl rfl) xc53_4 rfl rfl) xc53_5 rfl rfl) xc53_6 rfl rfl) xc53_7 rfl rfl) xc53_8 rfl rfl) xc53_9 rfl rfl) xc53_10 rfl rfl) xc53_11 rfl rfl) xc53_12 rfl rfl) xc53_13 rfl rfl) xc53_14 rfl rfl) xc53_15 rfl rfl) xc53_16 rfl rfl) xc53_17 rfl rfl) xc53_18 rfl rfl) xc53_19 rfl rfl) xc53_20 rfl rfl) xc53_21 rfl rfl) xc53_22 rfl rfl) xc53_23 rfl rfl) xc53_24 rfl rfl) xc53_25 rfl rfl) xc53_26 rfl rfl) xc53_27 rfl rfl) xc53_28 rfl rfl) xc53_29 rfl rfl) xc53_30 rfl rfl) xc53_31 rfl rfl) xc53_32 rfl rfl) xc53_33 rfl rfl) xc53_34 rfl rfl) xc53_35 rfl rfl) xc53_36 rfl rfl) xc53_37 rfl rfl) xc53_38 rfl rfl) xc53_39 rfl rfl) xc53_40 rfl rfl) xc53_41 rfl rfl) xc53_42 rfl rfl) xc53_43 rfl rfl) xc53_44 rfl rfl) xc53_45 rfl rfl) xc53_46 rfl rfl) xc53_47 rfl rfl) xc53_48 rfl rfl) xc53_49 rfl rfl) xc53_50 rfl rfl) xc53_51 rfl rfl) xc53_52 rfl rfl) xc53_53 rfl rfl) xc53_54 rfl rfl) xc53_55 rfl rfl) xc53_56 rfl rfl) xc53_57 rfl rfl) xc53_58 rfl rfl) xc53_59 rfl rfl) xc53_60 rfl rfl)
theorem xl53 : link 514 false false (evenRows (read x53)) xv53 ws radial53 = true :=
  linkFull xt53 xc53 (by decide +kernel)
