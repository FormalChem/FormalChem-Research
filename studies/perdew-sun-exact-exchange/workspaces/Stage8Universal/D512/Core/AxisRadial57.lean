import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x57 : Data := xTaylor 57
theorem xr57_0 : block (radChecks 57 x57) 0 80 = true := radBlock_to_block 57 x57 0 80 (by decide +kernel)
theorem xr57_1 : block (radChecks 57 x57) 80 80 = true := radBlock_to_block 57 x57 80 80 (by decide +kernel)
theorem xr57_2 : block (radChecks 57 x57) 160 80 = true := radBlock_to_block 57 x57 160 80 (by decide +kernel)
theorem xr57_3 : block (radChecks 57 x57) 240 80 = true := radBlock_to_block 57 x57 240 80 (by decide +kernel)
theorem xr57_4 : block (radChecks 57 x57) 320 80 = true := radBlock_to_block 57 x57 320 80 (by decide +kernel)
theorem xr57_5 : block (radChecks 57 x57) 400 80 = true := radBlock_to_block 57 x57 400 80 (by decide +kernel)
theorem xr57_6 : block (radChecks 57 x57) 480 80 = true := radBlock_to_block 57 x57 480 80 (by decide +kernel)
theorem xr57_7 : block (radChecks 57 x57) 560 80 = true := radBlock_to_block 57 x57 560 80 (by decide +kernel)
theorem xr57_8 : block (radChecks 57 x57) 640 80 = true := radBlock_to_block 57 x57 640 80 (by decide +kernel)
theorem xr57_9 : block (radChecks 57 x57) 720 80 = true := radBlock_to_block 57 x57 720 80 (by decide +kernel)
theorem xr57_10 : block (radChecks 57 x57) 800 80 = true := radBlock_to_block 57 x57 800 80 (by decide +kernel)
theorem xr57_11 : block (radChecks 57 x57) 880 80 = true := radBlock_to_block 57 x57 880 80 (by decide +kernel)
theorem xr57_12 : block (radChecks 57 x57) 960 65 = true := radBlock_to_block 57 x57 960 65 (by decide +kernel)
theorem xr57 : radialOK (xcell 57) (read x57) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr57_0 xr57_1 rfl rfl) xr57_2 rfl rfl) xr57_3 rfl rfl) xr57_4 rfl rfl) xr57_5 rfl rfl) xr57_6 rfl rfl) xr57_7 rfl rfl) xr57_8 rfl rfl) xr57_9 rfl rfl) xr57_10 rfl rfl) xr57_11 rfl rfl) xr57_12 rfl rfl) (by decide +kernel)

def xv57 : PackedRows := xPacked 57
theorem xt57_0 : block (taylorOK (evenRows (read x57)) xv57) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 0 65 (by decide +kernel)
theorem xt57_1 : block (taylorOK (evenRows (read x57)) xv57) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 65 65 (by decide +kernel)
theorem xt57_2 : block (taylorOK (evenRows (read x57)) xv57) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 130 65 (by decide +kernel)
theorem xt57_3 : block (taylorOK (evenRows (read x57)) xv57) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 195 65 (by decide +kernel)
theorem xt57_4 : block (taylorOK (evenRows (read x57)) xv57) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 260 65 (by decide +kernel)
theorem xt57_5 : block (taylorOK (evenRows (read x57)) xv57) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 325 65 (by decide +kernel)
theorem xt57_6 : block (taylorOK (evenRows (read x57)) xv57) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 390 65 (by decide +kernel)
theorem xt57_7 : block (taylorOK (evenRows (read x57)) xv57) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x57 xv57 455 59 (by decide +kernel)
theorem xt57 : every (taylorOK (evenRows (read x57)) xv57) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt57_0 xt57_1 rfl rfl) xt57_2 rfl rfl) xt57_3 rfl rfl) xt57_4 rfl rfl) xt57_5 rfl rfl) xt57_6 rfl rfl) xt57_7 rfl rfl)
theorem xc57_0 : block (columnOK false false xv57 ws radial57) 0 1 = true := by decide +kernel
theorem xc57_1 : block (columnOK false false xv57 ws radial57) 1 1 = true := by decide +kernel
theorem xc57_2 : block (columnOK false false xv57 ws radial57) 2 1 = true := by decide +kernel
theorem xc57_3 : block (columnOK false false xv57 ws radial57) 3 1 = true := by decide +kernel
theorem xc57_4 : block (columnOK false false xv57 ws radial57) 4 1 = true := by decide +kernel
theorem xc57_5 : block (columnOK false false xv57 ws radial57) 5 1 = true := by decide +kernel
theorem xc57_6 : block (columnOK false false xv57 ws radial57) 6 1 = true := by decide +kernel
theorem xc57_7 : block (columnOK false false xv57 ws radial57) 7 1 = true := by decide +kernel
theorem xc57_8 : block (columnOK false false xv57 ws radial57) 8 1 = true := by decide +kernel
theorem xc57_9 : block (columnOK false false xv57 ws radial57) 9 1 = true := by decide +kernel
theorem xc57_10 : block (columnOK false false xv57 ws radial57) 10 1 = true := by decide +kernel
theorem xc57_11 : block (columnOK false false xv57 ws radial57) 11 1 = true := by decide +kernel
theorem xc57_12 : block (columnOK false false xv57 ws radial57) 12 1 = true := by decide +kernel
theorem xc57_13 : block (columnOK false false xv57 ws radial57) 13 1 = true := by decide +kernel
theorem xc57_14 : block (columnOK false false xv57 ws radial57) 14 1 = true := by decide +kernel
theorem xc57_15 : block (columnOK false false xv57 ws radial57) 15 1 = true := by decide +kernel
theorem xc57_16 : block (columnOK false false xv57 ws radial57) 16 1 = true := by decide +kernel
theorem xc57_17 : block (columnOK false false xv57 ws radial57) 17 1 = true := by decide +kernel
theorem xc57_18 : block (columnOK false false xv57 ws radial57) 18 1 = true := by decide +kernel
theorem xc57_19 : block (columnOK false false xv57 ws radial57) 19 1 = true := by decide +kernel
theorem xc57_20 : block (columnOK false false xv57 ws radial57) 20 1 = true := by decide +kernel
theorem xc57_21 : block (columnOK false false xv57 ws radial57) 21 1 = true := by decide +kernel
theorem xc57_22 : block (columnOK false false xv57 ws radial57) 22 1 = true := by decide +kernel
theorem xc57_23 : block (columnOK false false xv57 ws radial57) 23 1 = true := by decide +kernel
theorem xc57_24 : block (columnOK false false xv57 ws radial57) 24 1 = true := by decide +kernel
theorem xc57_25 : block (columnOK false false xv57 ws radial57) 25 1 = true := by decide +kernel
theorem xc57_26 : block (columnOK false false xv57 ws radial57) 26 1 = true := by decide +kernel
theorem xc57_27 : block (columnOK false false xv57 ws radial57) 27 1 = true := by decide +kernel
theorem xc57_28 : block (columnOK false false xv57 ws radial57) 28 1 = true := by decide +kernel
theorem xc57_29 : block (columnOK false false xv57 ws radial57) 29 1 = true := by decide +kernel
theorem xc57_30 : block (columnOK false false xv57 ws radial57) 30 1 = true := by decide +kernel
theorem xc57_31 : block (columnOK false false xv57 ws radial57) 31 1 = true := by decide +kernel
theorem xc57_32 : block (columnOK false false xv57 ws radial57) 32 1 = true := by decide +kernel
theorem xc57_33 : block (columnOK false false xv57 ws radial57) 33 1 = true := by decide +kernel
theorem xc57_34 : block (columnOK false false xv57 ws radial57) 34 1 = true := by decide +kernel
theorem xc57_35 : block (columnOK false false xv57 ws radial57) 35 1 = true := by decide +kernel
theorem xc57_36 : block (columnOK false false xv57 ws radial57) 36 1 = true := by decide +kernel
theorem xc57_37 : block (columnOK false false xv57 ws radial57) 37 1 = true := by decide +kernel
theorem xc57_38 : block (columnOK false false xv57 ws radial57) 38 1 = true := by decide +kernel
theorem xc57_39 : block (columnOK false false xv57 ws radial57) 39 1 = true := by decide +kernel
theorem xc57_40 : block (columnOK false false xv57 ws radial57) 40 1 = true := by decide +kernel
theorem xc57_41 : block (columnOK false false xv57 ws radial57) 41 1 = true := by decide +kernel
theorem xc57_42 : block (columnOK false false xv57 ws radial57) 42 1 = true := by decide +kernel
theorem xc57_43 : block (columnOK false false xv57 ws radial57) 43 1 = true := by decide +kernel
theorem xc57_44 : block (columnOK false false xv57 ws radial57) 44 1 = true := by decide +kernel
theorem xc57_45 : block (columnOK false false xv57 ws radial57) 45 1 = true := by decide +kernel
theorem xc57_46 : block (columnOK false false xv57 ws radial57) 46 1 = true := by decide +kernel
theorem xc57_47 : block (columnOK false false xv57 ws radial57) 47 1 = true := by decide +kernel
theorem xc57_48 : block (columnOK false false xv57 ws radial57) 48 1 = true := by decide +kernel
theorem xc57_49 : block (columnOK false false xv57 ws radial57) 49 1 = true := by decide +kernel
theorem xc57_50 : block (columnOK false false xv57 ws radial57) 50 1 = true := by decide +kernel
theorem xc57_51 : block (columnOK false false xv57 ws radial57) 51 1 = true := by decide +kernel
theorem xc57_52 : block (columnOK false false xv57 ws radial57) 52 1 = true := by decide +kernel
theorem xc57_53 : block (columnOK false false xv57 ws radial57) 53 1 = true := by decide +kernel
theorem xc57_54 : block (columnOK false false xv57 ws radial57) 54 1 = true := by decide +kernel
theorem xc57_55 : block (columnOK false false xv57 ws radial57) 55 1 = true := by decide +kernel
theorem xc57_56 : block (columnOK false false xv57 ws radial57) 56 1 = true := by decide +kernel
theorem xc57_57 : block (columnOK false false xv57 ws radial57) 57 1 = true := by decide +kernel
theorem xc57_58 : block (columnOK false false xv57 ws radial57) 58 1 = true := by decide +kernel
theorem xc57_59 : block (columnOK false false xv57 ws radial57) 59 1 = true := by decide +kernel
theorem xc57_60 : block (columnOK false false xv57 ws radial57) 60 1 = true := by decide +kernel
theorem xc57 : every (columnOK false false xv57 ws radial57) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc57_0 xc57_1 rfl rfl) xc57_2 rfl rfl) xc57_3 rfl rfl) xc57_4 rfl rfl) xc57_5 rfl rfl) xc57_6 rfl rfl) xc57_7 rfl rfl) xc57_8 rfl rfl) xc57_9 rfl rfl) xc57_10 rfl rfl) xc57_11 rfl rfl) xc57_12 rfl rfl) xc57_13 rfl rfl) xc57_14 rfl rfl) xc57_15 rfl rfl) xc57_16 rfl rfl) xc57_17 rfl rfl) xc57_18 rfl rfl) xc57_19 rfl rfl) xc57_20 rfl rfl) xc57_21 rfl rfl) xc57_22 rfl rfl) xc57_23 rfl rfl) xc57_24 rfl rfl) xc57_25 rfl rfl) xc57_26 rfl rfl) xc57_27 rfl rfl) xc57_28 rfl rfl) xc57_29 rfl rfl) xc57_30 rfl rfl) xc57_31 rfl rfl) xc57_32 rfl rfl) xc57_33 rfl rfl) xc57_34 rfl rfl) xc57_35 rfl rfl) xc57_36 rfl rfl) xc57_37 rfl rfl) xc57_38 rfl rfl) xc57_39 rfl rfl) xc57_40 rfl rfl) xc57_41 rfl rfl) xc57_42 rfl rfl) xc57_43 rfl rfl) xc57_44 rfl rfl) xc57_45 rfl rfl) xc57_46 rfl rfl) xc57_47 rfl rfl) xc57_48 rfl rfl) xc57_49 rfl rfl) xc57_50 rfl rfl) xc57_51 rfl rfl) xc57_52 rfl rfl) xc57_53 rfl rfl) xc57_54 rfl rfl) xc57_55 rfl rfl) xc57_56 rfl rfl) xc57_57 rfl rfl) xc57_58 rfl rfl) xc57_59 rfl rfl) xc57_60 rfl rfl)
theorem xl57 : link 514 false false (evenRows (read x57)) xv57 ws radial57 = true :=
  linkFull xt57 xc57 (by decide +kernel)
