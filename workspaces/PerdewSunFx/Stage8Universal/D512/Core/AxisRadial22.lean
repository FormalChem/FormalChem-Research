import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x22 : Data := xTaylor 22
theorem xr22_0 : block (radChecks 22 x22) 0 80 = true := radBlock_to_block 22 x22 0 80 (by decide +kernel)
theorem xr22_1 : block (radChecks 22 x22) 80 80 = true := radBlock_to_block 22 x22 80 80 (by decide +kernel)
theorem xr22_2 : block (radChecks 22 x22) 160 80 = true := radBlock_to_block 22 x22 160 80 (by decide +kernel)
theorem xr22_3 : block (radChecks 22 x22) 240 80 = true := radBlock_to_block 22 x22 240 80 (by decide +kernel)
theorem xr22_4 : block (radChecks 22 x22) 320 80 = true := radBlock_to_block 22 x22 320 80 (by decide +kernel)
theorem xr22_5 : block (radChecks 22 x22) 400 80 = true := radBlock_to_block 22 x22 400 80 (by decide +kernel)
theorem xr22_6 : block (radChecks 22 x22) 480 80 = true := radBlock_to_block 22 x22 480 80 (by decide +kernel)
theorem xr22_7 : block (radChecks 22 x22) 560 80 = true := radBlock_to_block 22 x22 560 80 (by decide +kernel)
theorem xr22_8 : block (radChecks 22 x22) 640 80 = true := radBlock_to_block 22 x22 640 80 (by decide +kernel)
theorem xr22_9 : block (radChecks 22 x22) 720 80 = true := radBlock_to_block 22 x22 720 80 (by decide +kernel)
theorem xr22_10 : block (radChecks 22 x22) 800 80 = true := radBlock_to_block 22 x22 800 80 (by decide +kernel)
theorem xr22_11 : block (radChecks 22 x22) 880 80 = true := radBlock_to_block 22 x22 880 80 (by decide +kernel)
theorem xr22_12 : block (radChecks 22 x22) 960 65 = true := radBlock_to_block 22 x22 960 65 (by decide +kernel)
theorem xr22 : radialOK (xcell 22) (read x22) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr22_0 xr22_1 rfl rfl) xr22_2 rfl rfl) xr22_3 rfl rfl) xr22_4 rfl rfl) xr22_5 rfl rfl) xr22_6 rfl rfl) xr22_7 rfl rfl) xr22_8 rfl rfl) xr22_9 rfl rfl) xr22_10 rfl rfl) xr22_11 rfl rfl) xr22_12 rfl rfl) (by decide +kernel)

def xv22 : PackedRows := xPacked 22
theorem xt22_0 : block (taylorOK (evenRows (read x22)) xv22) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 0 65 (by decide +kernel)
theorem xt22_1 : block (taylorOK (evenRows (read x22)) xv22) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 65 65 (by decide +kernel)
theorem xt22_2 : block (taylorOK (evenRows (read x22)) xv22) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 130 65 (by decide +kernel)
theorem xt22_3 : block (taylorOK (evenRows (read x22)) xv22) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 195 65 (by decide +kernel)
theorem xt22_4 : block (taylorOK (evenRows (read x22)) xv22) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 260 65 (by decide +kernel)
theorem xt22_5 : block (taylorOK (evenRows (read x22)) xv22) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 325 65 (by decide +kernel)
theorem xt22_6 : block (taylorOK (evenRows (read x22)) xv22) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 390 65 (by decide +kernel)
theorem xt22_7 : block (taylorOK (evenRows (read x22)) xv22) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x22 xv22 455 59 (by decide +kernel)
theorem xt22 : every (taylorOK (evenRows (read x22)) xv22) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt22_0 xt22_1 rfl rfl) xt22_2 rfl rfl) xt22_3 rfl rfl) xt22_4 rfl rfl) xt22_5 rfl rfl) xt22_6 rfl rfl) xt22_7 rfl rfl)
theorem xc22_0 : block (columnOK false false xv22 ws radial22) 0 1 = true := by decide +kernel
theorem xc22_1 : block (columnOK false false xv22 ws radial22) 1 1 = true := by decide +kernel
theorem xc22_2 : block (columnOK false false xv22 ws radial22) 2 1 = true := by decide +kernel
theorem xc22_3 : block (columnOK false false xv22 ws radial22) 3 1 = true := by decide +kernel
theorem xc22_4 : block (columnOK false false xv22 ws radial22) 4 1 = true := by decide +kernel
theorem xc22_5 : block (columnOK false false xv22 ws radial22) 5 1 = true := by decide +kernel
theorem xc22_6 : block (columnOK false false xv22 ws radial22) 6 1 = true := by decide +kernel
theorem xc22_7 : block (columnOK false false xv22 ws radial22) 7 1 = true := by decide +kernel
theorem xc22_8 : block (columnOK false false xv22 ws radial22) 8 1 = true := by decide +kernel
theorem xc22_9 : block (columnOK false false xv22 ws radial22) 9 1 = true := by decide +kernel
theorem xc22_10 : block (columnOK false false xv22 ws radial22) 10 1 = true := by decide +kernel
theorem xc22_11 : block (columnOK false false xv22 ws radial22) 11 1 = true := by decide +kernel
theorem xc22_12 : block (columnOK false false xv22 ws radial22) 12 1 = true := by decide +kernel
theorem xc22_13 : block (columnOK false false xv22 ws radial22) 13 1 = true := by decide +kernel
theorem xc22_14 : block (columnOK false false xv22 ws radial22) 14 1 = true := by decide +kernel
theorem xc22_15 : block (columnOK false false xv22 ws radial22) 15 1 = true := by decide +kernel
theorem xc22_16 : block (columnOK false false xv22 ws radial22) 16 1 = true := by decide +kernel
theorem xc22_17 : block (columnOK false false xv22 ws radial22) 17 1 = true := by decide +kernel
theorem xc22_18 : block (columnOK false false xv22 ws radial22) 18 1 = true := by decide +kernel
theorem xc22_19 : block (columnOK false false xv22 ws radial22) 19 1 = true := by decide +kernel
theorem xc22_20 : block (columnOK false false xv22 ws radial22) 20 1 = true := by decide +kernel
theorem xc22_21 : block (columnOK false false xv22 ws radial22) 21 1 = true := by decide +kernel
theorem xc22_22 : block (columnOK false false xv22 ws radial22) 22 1 = true := by decide +kernel
theorem xc22_23 : block (columnOK false false xv22 ws radial22) 23 1 = true := by decide +kernel
theorem xc22_24 : block (columnOK false false xv22 ws radial22) 24 1 = true := by decide +kernel
theorem xc22_25 : block (columnOK false false xv22 ws radial22) 25 1 = true := by decide +kernel
theorem xc22_26 : block (columnOK false false xv22 ws radial22) 26 1 = true := by decide +kernel
theorem xc22_27 : block (columnOK false false xv22 ws radial22) 27 1 = true := by decide +kernel
theorem xc22_28 : block (columnOK false false xv22 ws radial22) 28 1 = true := by decide +kernel
theorem xc22_29 : block (columnOK false false xv22 ws radial22) 29 1 = true := by decide +kernel
theorem xc22_30 : block (columnOK false false xv22 ws radial22) 30 1 = true := by decide +kernel
theorem xc22_31 : block (columnOK false false xv22 ws radial22) 31 1 = true := by decide +kernel
theorem xc22_32 : block (columnOK false false xv22 ws radial22) 32 1 = true := by decide +kernel
theorem xc22_33 : block (columnOK false false xv22 ws radial22) 33 1 = true := by decide +kernel
theorem xc22_34 : block (columnOK false false xv22 ws radial22) 34 1 = true := by decide +kernel
theorem xc22_35 : block (columnOK false false xv22 ws radial22) 35 1 = true := by decide +kernel
theorem xc22_36 : block (columnOK false false xv22 ws radial22) 36 1 = true := by decide +kernel
theorem xc22_37 : block (columnOK false false xv22 ws radial22) 37 1 = true := by decide +kernel
theorem xc22_38 : block (columnOK false false xv22 ws radial22) 38 1 = true := by decide +kernel
theorem xc22_39 : block (columnOK false false xv22 ws radial22) 39 1 = true := by decide +kernel
theorem xc22_40 : block (columnOK false false xv22 ws radial22) 40 1 = true := by decide +kernel
theorem xc22_41 : block (columnOK false false xv22 ws radial22) 41 1 = true := by decide +kernel
theorem xc22_42 : block (columnOK false false xv22 ws radial22) 42 1 = true := by decide +kernel
theorem xc22_43 : block (columnOK false false xv22 ws radial22) 43 1 = true := by decide +kernel
theorem xc22_44 : block (columnOK false false xv22 ws radial22) 44 1 = true := by decide +kernel
theorem xc22_45 : block (columnOK false false xv22 ws radial22) 45 1 = true := by decide +kernel
theorem xc22_46 : block (columnOK false false xv22 ws radial22) 46 1 = true := by decide +kernel
theorem xc22_47 : block (columnOK false false xv22 ws radial22) 47 1 = true := by decide +kernel
theorem xc22_48 : block (columnOK false false xv22 ws radial22) 48 1 = true := by decide +kernel
theorem xc22_49 : block (columnOK false false xv22 ws radial22) 49 1 = true := by decide +kernel
theorem xc22_50 : block (columnOK false false xv22 ws radial22) 50 1 = true := by decide +kernel
theorem xc22_51 : block (columnOK false false xv22 ws radial22) 51 1 = true := by decide +kernel
theorem xc22_52 : block (columnOK false false xv22 ws radial22) 52 1 = true := by decide +kernel
theorem xc22_53 : block (columnOK false false xv22 ws radial22) 53 1 = true := by decide +kernel
theorem xc22_54 : block (columnOK false false xv22 ws radial22) 54 1 = true := by decide +kernel
theorem xc22_55 : block (columnOK false false xv22 ws radial22) 55 1 = true := by decide +kernel
theorem xc22_56 : block (columnOK false false xv22 ws radial22) 56 1 = true := by decide +kernel
theorem xc22_57 : block (columnOK false false xv22 ws radial22) 57 1 = true := by decide +kernel
theorem xc22_58 : block (columnOK false false xv22 ws radial22) 58 1 = true := by decide +kernel
theorem xc22_59 : block (columnOK false false xv22 ws radial22) 59 1 = true := by decide +kernel
theorem xc22_60 : block (columnOK false false xv22 ws radial22) 60 1 = true := by decide +kernel
theorem xc22 : every (columnOK false false xv22 ws radial22) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc22_0 xc22_1 rfl rfl) xc22_2 rfl rfl) xc22_3 rfl rfl) xc22_4 rfl rfl) xc22_5 rfl rfl) xc22_6 rfl rfl) xc22_7 rfl rfl) xc22_8 rfl rfl) xc22_9 rfl rfl) xc22_10 rfl rfl) xc22_11 rfl rfl) xc22_12 rfl rfl) xc22_13 rfl rfl) xc22_14 rfl rfl) xc22_15 rfl rfl) xc22_16 rfl rfl) xc22_17 rfl rfl) xc22_18 rfl rfl) xc22_19 rfl rfl) xc22_20 rfl rfl) xc22_21 rfl rfl) xc22_22 rfl rfl) xc22_23 rfl rfl) xc22_24 rfl rfl) xc22_25 rfl rfl) xc22_26 rfl rfl) xc22_27 rfl rfl) xc22_28 rfl rfl) xc22_29 rfl rfl) xc22_30 rfl rfl) xc22_31 rfl rfl) xc22_32 rfl rfl) xc22_33 rfl rfl) xc22_34 rfl rfl) xc22_35 rfl rfl) xc22_36 rfl rfl) xc22_37 rfl rfl) xc22_38 rfl rfl) xc22_39 rfl rfl) xc22_40 rfl rfl) xc22_41 rfl rfl) xc22_42 rfl rfl) xc22_43 rfl rfl) xc22_44 rfl rfl) xc22_45 rfl rfl) xc22_46 rfl rfl) xc22_47 rfl rfl) xc22_48 rfl rfl) xc22_49 rfl rfl) xc22_50 rfl rfl) xc22_51 rfl rfl) xc22_52 rfl rfl) xc22_53 rfl rfl) xc22_54 rfl rfl) xc22_55 rfl rfl) xc22_56 rfl rfl) xc22_57 rfl rfl) xc22_58 rfl rfl) xc22_59 rfl rfl) xc22_60 rfl rfl)
theorem xl22 : link 514 false false (evenRows (read x22)) xv22 ws radial22 = true :=
  linkFull xt22 xc22 (by decide +kernel)
