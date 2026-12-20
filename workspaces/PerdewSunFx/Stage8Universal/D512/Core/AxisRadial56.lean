import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x56 : Data := xTaylor 56
theorem xr56_0 : block (radChecks 56 x56) 0 80 = true := radBlock_to_block 56 x56 0 80 (by decide +kernel)
theorem xr56_1 : block (radChecks 56 x56) 80 80 = true := radBlock_to_block 56 x56 80 80 (by decide +kernel)
theorem xr56_2 : block (radChecks 56 x56) 160 80 = true := radBlock_to_block 56 x56 160 80 (by decide +kernel)
theorem xr56_3 : block (radChecks 56 x56) 240 80 = true := radBlock_to_block 56 x56 240 80 (by decide +kernel)
theorem xr56_4 : block (radChecks 56 x56) 320 80 = true := radBlock_to_block 56 x56 320 80 (by decide +kernel)
theorem xr56_5 : block (radChecks 56 x56) 400 80 = true := radBlock_to_block 56 x56 400 80 (by decide +kernel)
theorem xr56_6 : block (radChecks 56 x56) 480 80 = true := radBlock_to_block 56 x56 480 80 (by decide +kernel)
theorem xr56_7 : block (radChecks 56 x56) 560 80 = true := radBlock_to_block 56 x56 560 80 (by decide +kernel)
theorem xr56_8 : block (radChecks 56 x56) 640 80 = true := radBlock_to_block 56 x56 640 80 (by decide +kernel)
theorem xr56_9 : block (radChecks 56 x56) 720 80 = true := radBlock_to_block 56 x56 720 80 (by decide +kernel)
theorem xr56_10 : block (radChecks 56 x56) 800 80 = true := radBlock_to_block 56 x56 800 80 (by decide +kernel)
theorem xr56_11 : block (radChecks 56 x56) 880 80 = true := radBlock_to_block 56 x56 880 80 (by decide +kernel)
theorem xr56_12 : block (radChecks 56 x56) 960 65 = true := radBlock_to_block 56 x56 960 65 (by decide +kernel)
theorem xr56 : radialOK (xcell 56) (read x56) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr56_0 xr56_1 rfl rfl) xr56_2 rfl rfl) xr56_3 rfl rfl) xr56_4 rfl rfl) xr56_5 rfl rfl) xr56_6 rfl rfl) xr56_7 rfl rfl) xr56_8 rfl rfl) xr56_9 rfl rfl) xr56_10 rfl rfl) xr56_11 rfl rfl) xr56_12 rfl rfl) (by decide +kernel)

def xv56 : PackedRows := xPacked 56
theorem xt56_0 : block (taylorOK (evenRows (read x56)) xv56) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 0 65 (by decide +kernel)
theorem xt56_1 : block (taylorOK (evenRows (read x56)) xv56) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 65 65 (by decide +kernel)
theorem xt56_2 : block (taylorOK (evenRows (read x56)) xv56) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 130 65 (by decide +kernel)
theorem xt56_3 : block (taylorOK (evenRows (read x56)) xv56) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 195 65 (by decide +kernel)
theorem xt56_4 : block (taylorOK (evenRows (read x56)) xv56) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 260 65 (by decide +kernel)
theorem xt56_5 : block (taylorOK (evenRows (read x56)) xv56) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 325 65 (by decide +kernel)
theorem xt56_6 : block (taylorOK (evenRows (read x56)) xv56) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 390 65 (by decide +kernel)
theorem xt56_7 : block (taylorOK (evenRows (read x56)) xv56) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x56 xv56 455 59 (by decide +kernel)
theorem xt56 : every (taylorOK (evenRows (read x56)) xv56) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt56_0 xt56_1 rfl rfl) xt56_2 rfl rfl) xt56_3 rfl rfl) xt56_4 rfl rfl) xt56_5 rfl rfl) xt56_6 rfl rfl) xt56_7 rfl rfl)
theorem xc56_0 : block (columnOK false false xv56 ws radial56) 0 1 = true := by decide +kernel
theorem xc56_1 : block (columnOK false false xv56 ws radial56) 1 1 = true := by decide +kernel
theorem xc56_2 : block (columnOK false false xv56 ws radial56) 2 1 = true := by decide +kernel
theorem xc56_3 : block (columnOK false false xv56 ws radial56) 3 1 = true := by decide +kernel
theorem xc56_4 : block (columnOK false false xv56 ws radial56) 4 1 = true := by decide +kernel
theorem xc56_5 : block (columnOK false false xv56 ws radial56) 5 1 = true := by decide +kernel
theorem xc56_6 : block (columnOK false false xv56 ws radial56) 6 1 = true := by decide +kernel
theorem xc56_7 : block (columnOK false false xv56 ws radial56) 7 1 = true := by decide +kernel
theorem xc56_8 : block (columnOK false false xv56 ws radial56) 8 1 = true := by decide +kernel
theorem xc56_9 : block (columnOK false false xv56 ws radial56) 9 1 = true := by decide +kernel
theorem xc56_10 : block (columnOK false false xv56 ws radial56) 10 1 = true := by decide +kernel
theorem xc56_11 : block (columnOK false false xv56 ws radial56) 11 1 = true := by decide +kernel
theorem xc56_12 : block (columnOK false false xv56 ws radial56) 12 1 = true := by decide +kernel
theorem xc56_13 : block (columnOK false false xv56 ws radial56) 13 1 = true := by decide +kernel
theorem xc56_14 : block (columnOK false false xv56 ws radial56) 14 1 = true := by decide +kernel
theorem xc56_15 : block (columnOK false false xv56 ws radial56) 15 1 = true := by decide +kernel
theorem xc56_16 : block (columnOK false false xv56 ws radial56) 16 1 = true := by decide +kernel
theorem xc56_17 : block (columnOK false false xv56 ws radial56) 17 1 = true := by decide +kernel
theorem xc56_18 : block (columnOK false false xv56 ws radial56) 18 1 = true := by decide +kernel
theorem xc56_19 : block (columnOK false false xv56 ws radial56) 19 1 = true := by decide +kernel
theorem xc56_20 : block (columnOK false false xv56 ws radial56) 20 1 = true := by decide +kernel
theorem xc56_21 : block (columnOK false false xv56 ws radial56) 21 1 = true := by decide +kernel
theorem xc56_22 : block (columnOK false false xv56 ws radial56) 22 1 = true := by decide +kernel
theorem xc56_23 : block (columnOK false false xv56 ws radial56) 23 1 = true := by decide +kernel
theorem xc56_24 : block (columnOK false false xv56 ws radial56) 24 1 = true := by decide +kernel
theorem xc56_25 : block (columnOK false false xv56 ws radial56) 25 1 = true := by decide +kernel
theorem xc56_26 : block (columnOK false false xv56 ws radial56) 26 1 = true := by decide +kernel
theorem xc56_27 : block (columnOK false false xv56 ws radial56) 27 1 = true := by decide +kernel
theorem xc56_28 : block (columnOK false false xv56 ws radial56) 28 1 = true := by decide +kernel
theorem xc56_29 : block (columnOK false false xv56 ws radial56) 29 1 = true := by decide +kernel
theorem xc56_30 : block (columnOK false false xv56 ws radial56) 30 1 = true := by decide +kernel
theorem xc56_31 : block (columnOK false false xv56 ws radial56) 31 1 = true := by decide +kernel
theorem xc56_32 : block (columnOK false false xv56 ws radial56) 32 1 = true := by decide +kernel
theorem xc56_33 : block (columnOK false false xv56 ws radial56) 33 1 = true := by decide +kernel
theorem xc56_34 : block (columnOK false false xv56 ws radial56) 34 1 = true := by decide +kernel
theorem xc56_35 : block (columnOK false false xv56 ws radial56) 35 1 = true := by decide +kernel
theorem xc56_36 : block (columnOK false false xv56 ws radial56) 36 1 = true := by decide +kernel
theorem xc56_37 : block (columnOK false false xv56 ws radial56) 37 1 = true := by decide +kernel
theorem xc56_38 : block (columnOK false false xv56 ws radial56) 38 1 = true := by decide +kernel
theorem xc56_39 : block (columnOK false false xv56 ws radial56) 39 1 = true := by decide +kernel
theorem xc56_40 : block (columnOK false false xv56 ws radial56) 40 1 = true := by decide +kernel
theorem xc56_41 : block (columnOK false false xv56 ws radial56) 41 1 = true := by decide +kernel
theorem xc56_42 : block (columnOK false false xv56 ws radial56) 42 1 = true := by decide +kernel
theorem xc56_43 : block (columnOK false false xv56 ws radial56) 43 1 = true := by decide +kernel
theorem xc56_44 : block (columnOK false false xv56 ws radial56) 44 1 = true := by decide +kernel
theorem xc56_45 : block (columnOK false false xv56 ws radial56) 45 1 = true := by decide +kernel
theorem xc56_46 : block (columnOK false false xv56 ws radial56) 46 1 = true := by decide +kernel
theorem xc56_47 : block (columnOK false false xv56 ws radial56) 47 1 = true := by decide +kernel
theorem xc56_48 : block (columnOK false false xv56 ws radial56) 48 1 = true := by decide +kernel
theorem xc56_49 : block (columnOK false false xv56 ws radial56) 49 1 = true := by decide +kernel
theorem xc56_50 : block (columnOK false false xv56 ws radial56) 50 1 = true := by decide +kernel
theorem xc56_51 : block (columnOK false false xv56 ws radial56) 51 1 = true := by decide +kernel
theorem xc56_52 : block (columnOK false false xv56 ws radial56) 52 1 = true := by decide +kernel
theorem xc56_53 : block (columnOK false false xv56 ws radial56) 53 1 = true := by decide +kernel
theorem xc56_54 : block (columnOK false false xv56 ws radial56) 54 1 = true := by decide +kernel
theorem xc56_55 : block (columnOK false false xv56 ws radial56) 55 1 = true := by decide +kernel
theorem xc56_56 : block (columnOK false false xv56 ws radial56) 56 1 = true := by decide +kernel
theorem xc56_57 : block (columnOK false false xv56 ws radial56) 57 1 = true := by decide +kernel
theorem xc56_58 : block (columnOK false false xv56 ws radial56) 58 1 = true := by decide +kernel
theorem xc56_59 : block (columnOK false false xv56 ws radial56) 59 1 = true := by decide +kernel
theorem xc56_60 : block (columnOK false false xv56 ws radial56) 60 1 = true := by decide +kernel
theorem xc56 : every (columnOK false false xv56 ws radial56) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc56_0 xc56_1 rfl rfl) xc56_2 rfl rfl) xc56_3 rfl rfl) xc56_4 rfl rfl) xc56_5 rfl rfl) xc56_6 rfl rfl) xc56_7 rfl rfl) xc56_8 rfl rfl) xc56_9 rfl rfl) xc56_10 rfl rfl) xc56_11 rfl rfl) xc56_12 rfl rfl) xc56_13 rfl rfl) xc56_14 rfl rfl) xc56_15 rfl rfl) xc56_16 rfl rfl) xc56_17 rfl rfl) xc56_18 rfl rfl) xc56_19 rfl rfl) xc56_20 rfl rfl) xc56_21 rfl rfl) xc56_22 rfl rfl) xc56_23 rfl rfl) xc56_24 rfl rfl) xc56_25 rfl rfl) xc56_26 rfl rfl) xc56_27 rfl rfl) xc56_28 rfl rfl) xc56_29 rfl rfl) xc56_30 rfl rfl) xc56_31 rfl rfl) xc56_32 rfl rfl) xc56_33 rfl rfl) xc56_34 rfl rfl) xc56_35 rfl rfl) xc56_36 rfl rfl) xc56_37 rfl rfl) xc56_38 rfl rfl) xc56_39 rfl rfl) xc56_40 rfl rfl) xc56_41 rfl rfl) xc56_42 rfl rfl) xc56_43 rfl rfl) xc56_44 rfl rfl) xc56_45 rfl rfl) xc56_46 rfl rfl) xc56_47 rfl rfl) xc56_48 rfl rfl) xc56_49 rfl rfl) xc56_50 rfl rfl) xc56_51 rfl rfl) xc56_52 rfl rfl) xc56_53 rfl rfl) xc56_54 rfl rfl) xc56_55 rfl rfl) xc56_56 rfl rfl) xc56_57 rfl rfl) xc56_58 rfl rfl) xc56_59 rfl rfl) xc56_60 rfl rfl)
theorem xl56 : link 514 false false (evenRows (read x56)) xv56 ws radial56 = true :=
  linkFull xt56 xc56 (by decide +kernel)
