import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x23 : Data := xTaylor 23
theorem xr23_0 : block (radChecks 23 x23) 0 80 = true := radBlock_to_block 23 x23 0 80 (by decide +kernel)
theorem xr23_1 : block (radChecks 23 x23) 80 80 = true := radBlock_to_block 23 x23 80 80 (by decide +kernel)
theorem xr23_2 : block (radChecks 23 x23) 160 80 = true := radBlock_to_block 23 x23 160 80 (by decide +kernel)
theorem xr23_3 : block (radChecks 23 x23) 240 80 = true := radBlock_to_block 23 x23 240 80 (by decide +kernel)
theorem xr23_4 : block (radChecks 23 x23) 320 80 = true := radBlock_to_block 23 x23 320 80 (by decide +kernel)
theorem xr23_5 : block (radChecks 23 x23) 400 80 = true := radBlock_to_block 23 x23 400 80 (by decide +kernel)
theorem xr23_6 : block (radChecks 23 x23) 480 80 = true := radBlock_to_block 23 x23 480 80 (by decide +kernel)
theorem xr23_7 : block (radChecks 23 x23) 560 80 = true := radBlock_to_block 23 x23 560 80 (by decide +kernel)
theorem xr23_8 : block (radChecks 23 x23) 640 80 = true := radBlock_to_block 23 x23 640 80 (by decide +kernel)
theorem xr23_9 : block (radChecks 23 x23) 720 80 = true := radBlock_to_block 23 x23 720 80 (by decide +kernel)
theorem xr23_10 : block (radChecks 23 x23) 800 80 = true := radBlock_to_block 23 x23 800 80 (by decide +kernel)
theorem xr23_11 : block (radChecks 23 x23) 880 80 = true := radBlock_to_block 23 x23 880 80 (by decide +kernel)
theorem xr23_12 : block (radChecks 23 x23) 960 65 = true := radBlock_to_block 23 x23 960 65 (by decide +kernel)
theorem xr23 : radialOK (xcell 23) (read x23) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr23_0 xr23_1 rfl rfl) xr23_2 rfl rfl) xr23_3 rfl rfl) xr23_4 rfl rfl) xr23_5 rfl rfl) xr23_6 rfl rfl) xr23_7 rfl rfl) xr23_8 rfl rfl) xr23_9 rfl rfl) xr23_10 rfl rfl) xr23_11 rfl rfl) xr23_12 rfl rfl) (by decide +kernel)

def xv23 : PackedRows := xPacked 23
theorem xt23_0 : block (taylorOK (evenRows (read x23)) xv23) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 0 65 (by decide +kernel)
theorem xt23_1 : block (taylorOK (evenRows (read x23)) xv23) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 65 65 (by decide +kernel)
theorem xt23_2 : block (taylorOK (evenRows (read x23)) xv23) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 130 65 (by decide +kernel)
theorem xt23_3 : block (taylorOK (evenRows (read x23)) xv23) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 195 65 (by decide +kernel)
theorem xt23_4 : block (taylorOK (evenRows (read x23)) xv23) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 260 65 (by decide +kernel)
theorem xt23_5 : block (taylorOK (evenRows (read x23)) xv23) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 325 65 (by decide +kernel)
theorem xt23_6 : block (taylorOK (evenRows (read x23)) xv23) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 390 65 (by decide +kernel)
theorem xt23_7 : block (taylorOK (evenRows (read x23)) xv23) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x23 xv23 455 59 (by decide +kernel)
theorem xt23 : every (taylorOK (evenRows (read x23)) xv23) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt23_0 xt23_1 rfl rfl) xt23_2 rfl rfl) xt23_3 rfl rfl) xt23_4 rfl rfl) xt23_5 rfl rfl) xt23_6 rfl rfl) xt23_7 rfl rfl)
theorem xc23_0 : block (columnOK false false xv23 ws radial23) 0 1 = true := by decide +kernel
theorem xc23_1 : block (columnOK false false xv23 ws radial23) 1 1 = true := by decide +kernel
theorem xc23_2 : block (columnOK false false xv23 ws radial23) 2 1 = true := by decide +kernel
theorem xc23_3 : block (columnOK false false xv23 ws radial23) 3 1 = true := by decide +kernel
theorem xc23_4 : block (columnOK false false xv23 ws radial23) 4 1 = true := by decide +kernel
theorem xc23_5 : block (columnOK false false xv23 ws radial23) 5 1 = true := by decide +kernel
theorem xc23_6 : block (columnOK false false xv23 ws radial23) 6 1 = true := by decide +kernel
theorem xc23_7 : block (columnOK false false xv23 ws radial23) 7 1 = true := by decide +kernel
theorem xc23_8 : block (columnOK false false xv23 ws radial23) 8 1 = true := by decide +kernel
theorem xc23_9 : block (columnOK false false xv23 ws radial23) 9 1 = true := by decide +kernel
theorem xc23_10 : block (columnOK false false xv23 ws radial23) 10 1 = true := by decide +kernel
theorem xc23_11 : block (columnOK false false xv23 ws radial23) 11 1 = true := by decide +kernel
theorem xc23_12 : block (columnOK false false xv23 ws radial23) 12 1 = true := by decide +kernel
theorem xc23_13 : block (columnOK false false xv23 ws radial23) 13 1 = true := by decide +kernel
theorem xc23_14 : block (columnOK false false xv23 ws radial23) 14 1 = true := by decide +kernel
theorem xc23_15 : block (columnOK false false xv23 ws radial23) 15 1 = true := by decide +kernel
theorem xc23_16 : block (columnOK false false xv23 ws radial23) 16 1 = true := by decide +kernel
theorem xc23_17 : block (columnOK false false xv23 ws radial23) 17 1 = true := by decide +kernel
theorem xc23_18 : block (columnOK false false xv23 ws radial23) 18 1 = true := by decide +kernel
theorem xc23_19 : block (columnOK false false xv23 ws radial23) 19 1 = true := by decide +kernel
theorem xc23_20 : block (columnOK false false xv23 ws radial23) 20 1 = true := by decide +kernel
theorem xc23_21 : block (columnOK false false xv23 ws radial23) 21 1 = true := by decide +kernel
theorem xc23_22 : block (columnOK false false xv23 ws radial23) 22 1 = true := by decide +kernel
theorem xc23_23 : block (columnOK false false xv23 ws radial23) 23 1 = true := by decide +kernel
theorem xc23_24 : block (columnOK false false xv23 ws radial23) 24 1 = true := by decide +kernel
theorem xc23_25 : block (columnOK false false xv23 ws radial23) 25 1 = true := by decide +kernel
theorem xc23_26 : block (columnOK false false xv23 ws radial23) 26 1 = true := by decide +kernel
theorem xc23_27 : block (columnOK false false xv23 ws radial23) 27 1 = true := by decide +kernel
theorem xc23_28 : block (columnOK false false xv23 ws radial23) 28 1 = true := by decide +kernel
theorem xc23_29 : block (columnOK false false xv23 ws radial23) 29 1 = true := by decide +kernel
theorem xc23_30 : block (columnOK false false xv23 ws radial23) 30 1 = true := by decide +kernel
theorem xc23_31 : block (columnOK false false xv23 ws radial23) 31 1 = true := by decide +kernel
theorem xc23_32 : block (columnOK false false xv23 ws radial23) 32 1 = true := by decide +kernel
theorem xc23_33 : block (columnOK false false xv23 ws radial23) 33 1 = true := by decide +kernel
theorem xc23_34 : block (columnOK false false xv23 ws radial23) 34 1 = true := by decide +kernel
theorem xc23_35 : block (columnOK false false xv23 ws radial23) 35 1 = true := by decide +kernel
theorem xc23_36 : block (columnOK false false xv23 ws radial23) 36 1 = true := by decide +kernel
theorem xc23_37 : block (columnOK false false xv23 ws radial23) 37 1 = true := by decide +kernel
theorem xc23_38 : block (columnOK false false xv23 ws radial23) 38 1 = true := by decide +kernel
theorem xc23_39 : block (columnOK false false xv23 ws radial23) 39 1 = true := by decide +kernel
theorem xc23_40 : block (columnOK false false xv23 ws radial23) 40 1 = true := by decide +kernel
theorem xc23_41 : block (columnOK false false xv23 ws radial23) 41 1 = true := by decide +kernel
theorem xc23_42 : block (columnOK false false xv23 ws radial23) 42 1 = true := by decide +kernel
theorem xc23_43 : block (columnOK false false xv23 ws radial23) 43 1 = true := by decide +kernel
theorem xc23_44 : block (columnOK false false xv23 ws radial23) 44 1 = true := by decide +kernel
theorem xc23_45 : block (columnOK false false xv23 ws radial23) 45 1 = true := by decide +kernel
theorem xc23_46 : block (columnOK false false xv23 ws radial23) 46 1 = true := by decide +kernel
theorem xc23_47 : block (columnOK false false xv23 ws radial23) 47 1 = true := by decide +kernel
theorem xc23_48 : block (columnOK false false xv23 ws radial23) 48 1 = true := by decide +kernel
theorem xc23_49 : block (columnOK false false xv23 ws radial23) 49 1 = true := by decide +kernel
theorem xc23_50 : block (columnOK false false xv23 ws radial23) 50 1 = true := by decide +kernel
theorem xc23_51 : block (columnOK false false xv23 ws radial23) 51 1 = true := by decide +kernel
theorem xc23_52 : block (columnOK false false xv23 ws radial23) 52 1 = true := by decide +kernel
theorem xc23_53 : block (columnOK false false xv23 ws radial23) 53 1 = true := by decide +kernel
theorem xc23_54 : block (columnOK false false xv23 ws radial23) 54 1 = true := by decide +kernel
theorem xc23_55 : block (columnOK false false xv23 ws radial23) 55 1 = true := by decide +kernel
theorem xc23_56 : block (columnOK false false xv23 ws radial23) 56 1 = true := by decide +kernel
theorem xc23_57 : block (columnOK false false xv23 ws radial23) 57 1 = true := by decide +kernel
theorem xc23_58 : block (columnOK false false xv23 ws radial23) 58 1 = true := by decide +kernel
theorem xc23_59 : block (columnOK false false xv23 ws radial23) 59 1 = true := by decide +kernel
theorem xc23_60 : block (columnOK false false xv23 ws radial23) 60 1 = true := by decide +kernel
theorem xc23 : every (columnOK false false xv23 ws radial23) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc23_0 xc23_1 rfl rfl) xc23_2 rfl rfl) xc23_3 rfl rfl) xc23_4 rfl rfl) xc23_5 rfl rfl) xc23_6 rfl rfl) xc23_7 rfl rfl) xc23_8 rfl rfl) xc23_9 rfl rfl) xc23_10 rfl rfl) xc23_11 rfl rfl) xc23_12 rfl rfl) xc23_13 rfl rfl) xc23_14 rfl rfl) xc23_15 rfl rfl) xc23_16 rfl rfl) xc23_17 rfl rfl) xc23_18 rfl rfl) xc23_19 rfl rfl) xc23_20 rfl rfl) xc23_21 rfl rfl) xc23_22 rfl rfl) xc23_23 rfl rfl) xc23_24 rfl rfl) xc23_25 rfl rfl) xc23_26 rfl rfl) xc23_27 rfl rfl) xc23_28 rfl rfl) xc23_29 rfl rfl) xc23_30 rfl rfl) xc23_31 rfl rfl) xc23_32 rfl rfl) xc23_33 rfl rfl) xc23_34 rfl rfl) xc23_35 rfl rfl) xc23_36 rfl rfl) xc23_37 rfl rfl) xc23_38 rfl rfl) xc23_39 rfl rfl) xc23_40 rfl rfl) xc23_41 rfl rfl) xc23_42 rfl rfl) xc23_43 rfl rfl) xc23_44 rfl rfl) xc23_45 rfl rfl) xc23_46 rfl rfl) xc23_47 rfl rfl) xc23_48 rfl rfl) xc23_49 rfl rfl) xc23_50 rfl rfl) xc23_51 rfl rfl) xc23_52 rfl rfl) xc23_53 rfl rfl) xc23_54 rfl rfl) xc23_55 rfl rfl) xc23_56 rfl rfl) xc23_57 rfl rfl) xc23_58 rfl rfl) xc23_59 rfl rfl) xc23_60 rfl rfl)
theorem xl23 : link 514 false false (evenRows (read x23)) xv23 ws radial23 = true :=
  linkFull xt23 xc23 (by decide +kernel)
