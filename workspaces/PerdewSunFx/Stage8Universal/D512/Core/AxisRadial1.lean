import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x1 : Data := xTaylor 1
theorem xr1_0 : block (radChecks 1 x1) 0 80 = true := radBlock_to_block 1 x1 0 80 (by decide +kernel)
theorem xr1_1 : block (radChecks 1 x1) 80 80 = true := radBlock_to_block 1 x1 80 80 (by decide +kernel)
theorem xr1_2 : block (radChecks 1 x1) 160 80 = true := radBlock_to_block 1 x1 160 80 (by decide +kernel)
theorem xr1_3 : block (radChecks 1 x1) 240 80 = true := radBlock_to_block 1 x1 240 80 (by decide +kernel)
theorem xr1_4 : block (radChecks 1 x1) 320 80 = true := radBlock_to_block 1 x1 320 80 (by decide +kernel)
theorem xr1_5 : block (radChecks 1 x1) 400 80 = true := radBlock_to_block 1 x1 400 80 (by decide +kernel)
theorem xr1_6 : block (radChecks 1 x1) 480 80 = true := radBlock_to_block 1 x1 480 80 (by decide +kernel)
theorem xr1_7 : block (radChecks 1 x1) 560 80 = true := radBlock_to_block 1 x1 560 80 (by decide +kernel)
theorem xr1_8 : block (radChecks 1 x1) 640 80 = true := radBlock_to_block 1 x1 640 80 (by decide +kernel)
theorem xr1_9 : block (radChecks 1 x1) 720 80 = true := radBlock_to_block 1 x1 720 80 (by decide +kernel)
theorem xr1_10 : block (radChecks 1 x1) 800 80 = true := radBlock_to_block 1 x1 800 80 (by decide +kernel)
theorem xr1_11 : block (radChecks 1 x1) 880 80 = true := radBlock_to_block 1 x1 880 80 (by decide +kernel)
theorem xr1_12 : block (radChecks 1 x1) 960 65 = true := radBlock_to_block 1 x1 960 65 (by decide +kernel)
theorem xr1 : radialOK (xcell 1) (read x1) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr1_0 xr1_1 rfl rfl) xr1_2 rfl rfl) xr1_3 rfl rfl) xr1_4 rfl rfl) xr1_5 rfl rfl) xr1_6 rfl rfl) xr1_7 rfl rfl) xr1_8 rfl rfl) xr1_9 rfl rfl) xr1_10 rfl rfl) xr1_11 rfl rfl) xr1_12 rfl rfl) (by decide +kernel)

def xv1 : PackedRows := xPacked 1
theorem xt1_0 : block (taylorOK (evenRows (read x1)) xv1) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 0 65 (by decide +kernel)
theorem xt1_1 : block (taylorOK (evenRows (read x1)) xv1) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 65 65 (by decide +kernel)
theorem xt1_2 : block (taylorOK (evenRows (read x1)) xv1) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 130 65 (by decide +kernel)
theorem xt1_3 : block (taylorOK (evenRows (read x1)) xv1) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 195 65 (by decide +kernel)
theorem xt1_4 : block (taylorOK (evenRows (read x1)) xv1) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 260 65 (by decide +kernel)
theorem xt1_5 : block (taylorOK (evenRows (read x1)) xv1) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 325 65 (by decide +kernel)
theorem xt1_6 : block (taylorOK (evenRows (read x1)) xv1) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 390 65 (by decide +kernel)
theorem xt1_7 : block (taylorOK (evenRows (read x1)) xv1) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x1 xv1 455 59 (by decide +kernel)
theorem xt1 : every (taylorOK (evenRows (read x1)) xv1) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt1_0 xt1_1 rfl rfl) xt1_2 rfl rfl) xt1_3 rfl rfl) xt1_4 rfl rfl) xt1_5 rfl rfl) xt1_6 rfl rfl) xt1_7 rfl rfl)
theorem xc1_0 : block (columnOK false false xv1 ws radial1) 0 1 = true := by decide +kernel
theorem xc1_1 : block (columnOK false false xv1 ws radial1) 1 1 = true := by decide +kernel
theorem xc1_2 : block (columnOK false false xv1 ws radial1) 2 1 = true := by decide +kernel
theorem xc1_3 : block (columnOK false false xv1 ws radial1) 3 1 = true := by decide +kernel
theorem xc1_4 : block (columnOK false false xv1 ws radial1) 4 1 = true := by decide +kernel
theorem xc1_5 : block (columnOK false false xv1 ws radial1) 5 1 = true := by decide +kernel
theorem xc1_6 : block (columnOK false false xv1 ws radial1) 6 1 = true := by decide +kernel
theorem xc1_7 : block (columnOK false false xv1 ws radial1) 7 1 = true := by decide +kernel
theorem xc1_8 : block (columnOK false false xv1 ws radial1) 8 1 = true := by decide +kernel
theorem xc1_9 : block (columnOK false false xv1 ws radial1) 9 1 = true := by decide +kernel
theorem xc1_10 : block (columnOK false false xv1 ws radial1) 10 1 = true := by decide +kernel
theorem xc1_11 : block (columnOK false false xv1 ws radial1) 11 1 = true := by decide +kernel
theorem xc1_12 : block (columnOK false false xv1 ws radial1) 12 1 = true := by decide +kernel
theorem xc1_13 : block (columnOK false false xv1 ws radial1) 13 1 = true := by decide +kernel
theorem xc1_14 : block (columnOK false false xv1 ws radial1) 14 1 = true := by decide +kernel
theorem xc1_15 : block (columnOK false false xv1 ws radial1) 15 1 = true := by decide +kernel
theorem xc1_16 : block (columnOK false false xv1 ws radial1) 16 1 = true := by decide +kernel
theorem xc1_17 : block (columnOK false false xv1 ws radial1) 17 1 = true := by decide +kernel
theorem xc1_18 : block (columnOK false false xv1 ws radial1) 18 1 = true := by decide +kernel
theorem xc1_19 : block (columnOK false false xv1 ws radial1) 19 1 = true := by decide +kernel
theorem xc1_20 : block (columnOK false false xv1 ws radial1) 20 1 = true := by decide +kernel
theorem xc1_21 : block (columnOK false false xv1 ws radial1) 21 1 = true := by decide +kernel
theorem xc1_22 : block (columnOK false false xv1 ws radial1) 22 1 = true := by decide +kernel
theorem xc1_23 : block (columnOK false false xv1 ws radial1) 23 1 = true := by decide +kernel
theorem xc1_24 : block (columnOK false false xv1 ws radial1) 24 1 = true := by decide +kernel
theorem xc1_25 : block (columnOK false false xv1 ws radial1) 25 1 = true := by decide +kernel
theorem xc1_26 : block (columnOK false false xv1 ws radial1) 26 1 = true := by decide +kernel
theorem xc1_27 : block (columnOK false false xv1 ws radial1) 27 1 = true := by decide +kernel
theorem xc1_28 : block (columnOK false false xv1 ws radial1) 28 1 = true := by decide +kernel
theorem xc1_29 : block (columnOK false false xv1 ws radial1) 29 1 = true := by decide +kernel
theorem xc1_30 : block (columnOK false false xv1 ws radial1) 30 1 = true := by decide +kernel
theorem xc1_31 : block (columnOK false false xv1 ws radial1) 31 1 = true := by decide +kernel
theorem xc1_32 : block (columnOK false false xv1 ws radial1) 32 1 = true := by decide +kernel
theorem xc1_33 : block (columnOK false false xv1 ws radial1) 33 1 = true := by decide +kernel
theorem xc1_34 : block (columnOK false false xv1 ws radial1) 34 1 = true := by decide +kernel
theorem xc1_35 : block (columnOK false false xv1 ws radial1) 35 1 = true := by decide +kernel
theorem xc1_36 : block (columnOK false false xv1 ws radial1) 36 1 = true := by decide +kernel
theorem xc1_37 : block (columnOK false false xv1 ws radial1) 37 1 = true := by decide +kernel
theorem xc1_38 : block (columnOK false false xv1 ws radial1) 38 1 = true := by decide +kernel
theorem xc1_39 : block (columnOK false false xv1 ws radial1) 39 1 = true := by decide +kernel
theorem xc1_40 : block (columnOK false false xv1 ws radial1) 40 1 = true := by decide +kernel
theorem xc1_41 : block (columnOK false false xv1 ws radial1) 41 1 = true := by decide +kernel
theorem xc1_42 : block (columnOK false false xv1 ws radial1) 42 1 = true := by decide +kernel
theorem xc1_43 : block (columnOK false false xv1 ws radial1) 43 1 = true := by decide +kernel
theorem xc1_44 : block (columnOK false false xv1 ws radial1) 44 1 = true := by decide +kernel
theorem xc1_45 : block (columnOK false false xv1 ws radial1) 45 1 = true := by decide +kernel
theorem xc1_46 : block (columnOK false false xv1 ws radial1) 46 1 = true := by decide +kernel
theorem xc1_47 : block (columnOK false false xv1 ws radial1) 47 1 = true := by decide +kernel
theorem xc1_48 : block (columnOK false false xv1 ws radial1) 48 1 = true := by decide +kernel
theorem xc1_49 : block (columnOK false false xv1 ws radial1) 49 1 = true := by decide +kernel
theorem xc1_50 : block (columnOK false false xv1 ws radial1) 50 1 = true := by decide +kernel
theorem xc1_51 : block (columnOK false false xv1 ws radial1) 51 1 = true := by decide +kernel
theorem xc1_52 : block (columnOK false false xv1 ws radial1) 52 1 = true := by decide +kernel
theorem xc1_53 : block (columnOK false false xv1 ws radial1) 53 1 = true := by decide +kernel
theorem xc1_54 : block (columnOK false false xv1 ws radial1) 54 1 = true := by decide +kernel
theorem xc1_55 : block (columnOK false false xv1 ws radial1) 55 1 = true := by decide +kernel
theorem xc1_56 : block (columnOK false false xv1 ws radial1) 56 1 = true := by decide +kernel
theorem xc1_57 : block (columnOK false false xv1 ws radial1) 57 1 = true := by decide +kernel
theorem xc1_58 : block (columnOK false false xv1 ws radial1) 58 1 = true := by decide +kernel
theorem xc1_59 : block (columnOK false false xv1 ws radial1) 59 1 = true := by decide +kernel
theorem xc1_60 : block (columnOK false false xv1 ws radial1) 60 1 = true := by decide +kernel
theorem xc1 : every (columnOK false false xv1 ws radial1) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc1_0 xc1_1 rfl rfl) xc1_2 rfl rfl) xc1_3 rfl rfl) xc1_4 rfl rfl) xc1_5 rfl rfl) xc1_6 rfl rfl) xc1_7 rfl rfl) xc1_8 rfl rfl) xc1_9 rfl rfl) xc1_10 rfl rfl) xc1_11 rfl rfl) xc1_12 rfl rfl) xc1_13 rfl rfl) xc1_14 rfl rfl) xc1_15 rfl rfl) xc1_16 rfl rfl) xc1_17 rfl rfl) xc1_18 rfl rfl) xc1_19 rfl rfl) xc1_20 rfl rfl) xc1_21 rfl rfl) xc1_22 rfl rfl) xc1_23 rfl rfl) xc1_24 rfl rfl) xc1_25 rfl rfl) xc1_26 rfl rfl) xc1_27 rfl rfl) xc1_28 rfl rfl) xc1_29 rfl rfl) xc1_30 rfl rfl) xc1_31 rfl rfl) xc1_32 rfl rfl) xc1_33 rfl rfl) xc1_34 rfl rfl) xc1_35 rfl rfl) xc1_36 rfl rfl) xc1_37 rfl rfl) xc1_38 rfl rfl) xc1_39 rfl rfl) xc1_40 rfl rfl) xc1_41 rfl rfl) xc1_42 rfl rfl) xc1_43 rfl rfl) xc1_44 rfl rfl) xc1_45 rfl rfl) xc1_46 rfl rfl) xc1_47 rfl rfl) xc1_48 rfl rfl) xc1_49 rfl rfl) xc1_50 rfl rfl) xc1_51 rfl rfl) xc1_52 rfl rfl) xc1_53 rfl rfl) xc1_54 rfl rfl) xc1_55 rfl rfl) xc1_56 rfl rfl) xc1_57 rfl rfl) xc1_58 rfl rfl) xc1_59 rfl rfl) xc1_60 rfl rfl)
theorem xl1 : link 514 false false (evenRows (read x1)) xv1 ws radial1 = true :=
  linkFull xt1 xc1 (by decide +kernel)
