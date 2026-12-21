import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x49 : Data := xTaylor 49
theorem xr49_0 : block (radChecks 49 x49) 0 80 = true := radBlock_to_block 49 x49 0 80 (by decide +kernel)
theorem xr49_1 : block (radChecks 49 x49) 80 80 = true := radBlock_to_block 49 x49 80 80 (by decide +kernel)
theorem xr49_2 : block (radChecks 49 x49) 160 80 = true := radBlock_to_block 49 x49 160 80 (by decide +kernel)
theorem xr49_3 : block (radChecks 49 x49) 240 80 = true := radBlock_to_block 49 x49 240 80 (by decide +kernel)
theorem xr49_4 : block (radChecks 49 x49) 320 80 = true := radBlock_to_block 49 x49 320 80 (by decide +kernel)
theorem xr49_5 : block (radChecks 49 x49) 400 80 = true := radBlock_to_block 49 x49 400 80 (by decide +kernel)
theorem xr49_6 : block (radChecks 49 x49) 480 80 = true := radBlock_to_block 49 x49 480 80 (by decide +kernel)
theorem xr49_7 : block (radChecks 49 x49) 560 80 = true := radBlock_to_block 49 x49 560 80 (by decide +kernel)
theorem xr49_8 : block (radChecks 49 x49) 640 80 = true := radBlock_to_block 49 x49 640 80 (by decide +kernel)
theorem xr49_9 : block (radChecks 49 x49) 720 80 = true := radBlock_to_block 49 x49 720 80 (by decide +kernel)
theorem xr49_10 : block (radChecks 49 x49) 800 80 = true := radBlock_to_block 49 x49 800 80 (by decide +kernel)
theorem xr49_11 : block (radChecks 49 x49) 880 80 = true := radBlock_to_block 49 x49 880 80 (by decide +kernel)
theorem xr49_12 : block (radChecks 49 x49) 960 65 = true := radBlock_to_block 49 x49 960 65 (by decide +kernel)
theorem xr49 : radialOK (xcell 49) (read x49) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr49_0 xr49_1 rfl rfl) xr49_2 rfl rfl) xr49_3 rfl rfl) xr49_4 rfl rfl) xr49_5 rfl rfl) xr49_6 rfl rfl) xr49_7 rfl rfl) xr49_8 rfl rfl) xr49_9 rfl rfl) xr49_10 rfl rfl) xr49_11 rfl rfl) xr49_12 rfl rfl) (by decide +kernel)

def xv49 : PackedRows := xPacked 49
theorem xt49_0 : block (taylorOK (evenRows (read x49)) xv49) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 0 65 (by decide +kernel)
theorem xt49_1 : block (taylorOK (evenRows (read x49)) xv49) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 65 65 (by decide +kernel)
theorem xt49_2 : block (taylorOK (evenRows (read x49)) xv49) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 130 65 (by decide +kernel)
theorem xt49_3 : block (taylorOK (evenRows (read x49)) xv49) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 195 65 (by decide +kernel)
theorem xt49_4 : block (taylorOK (evenRows (read x49)) xv49) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 260 65 (by decide +kernel)
theorem xt49_5 : block (taylorOK (evenRows (read x49)) xv49) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 325 65 (by decide +kernel)
theorem xt49_6 : block (taylorOK (evenRows (read x49)) xv49) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 390 65 (by decide +kernel)
theorem xt49_7 : block (taylorOK (evenRows (read x49)) xv49) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x49 xv49 455 59 (by decide +kernel)
theorem xt49 : every (taylorOK (evenRows (read x49)) xv49) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt49_0 xt49_1 rfl rfl) xt49_2 rfl rfl) xt49_3 rfl rfl) xt49_4 rfl rfl) xt49_5 rfl rfl) xt49_6 rfl rfl) xt49_7 rfl rfl)
theorem xc49_0 : block (columnOK false false xv49 ws radial49) 0 1 = true := by decide +kernel
theorem xc49_1 : block (columnOK false false xv49 ws radial49) 1 1 = true := by decide +kernel
theorem xc49_2 : block (columnOK false false xv49 ws radial49) 2 1 = true := by decide +kernel
theorem xc49_3 : block (columnOK false false xv49 ws radial49) 3 1 = true := by decide +kernel
theorem xc49_4 : block (columnOK false false xv49 ws radial49) 4 1 = true := by decide +kernel
theorem xc49_5 : block (columnOK false false xv49 ws radial49) 5 1 = true := by decide +kernel
theorem xc49_6 : block (columnOK false false xv49 ws radial49) 6 1 = true := by decide +kernel
theorem xc49_7 : block (columnOK false false xv49 ws radial49) 7 1 = true := by decide +kernel
theorem xc49_8 : block (columnOK false false xv49 ws radial49) 8 1 = true := by decide +kernel
theorem xc49_9 : block (columnOK false false xv49 ws radial49) 9 1 = true := by decide +kernel
theorem xc49_10 : block (columnOK false false xv49 ws radial49) 10 1 = true := by decide +kernel
theorem xc49_11 : block (columnOK false false xv49 ws radial49) 11 1 = true := by decide +kernel
theorem xc49_12 : block (columnOK false false xv49 ws radial49) 12 1 = true := by decide +kernel
theorem xc49_13 : block (columnOK false false xv49 ws radial49) 13 1 = true := by decide +kernel
theorem xc49_14 : block (columnOK false false xv49 ws radial49) 14 1 = true := by decide +kernel
theorem xc49_15 : block (columnOK false false xv49 ws radial49) 15 1 = true := by decide +kernel
theorem xc49_16 : block (columnOK false false xv49 ws radial49) 16 1 = true := by decide +kernel
theorem xc49_17 : block (columnOK false false xv49 ws radial49) 17 1 = true := by decide +kernel
theorem xc49_18 : block (columnOK false false xv49 ws radial49) 18 1 = true := by decide +kernel
theorem xc49_19 : block (columnOK false false xv49 ws radial49) 19 1 = true := by decide +kernel
theorem xc49_20 : block (columnOK false false xv49 ws radial49) 20 1 = true := by decide +kernel
theorem xc49_21 : block (columnOK false false xv49 ws radial49) 21 1 = true := by decide +kernel
theorem xc49_22 : block (columnOK false false xv49 ws radial49) 22 1 = true := by decide +kernel
theorem xc49_23 : block (columnOK false false xv49 ws radial49) 23 1 = true := by decide +kernel
theorem xc49_24 : block (columnOK false false xv49 ws radial49) 24 1 = true := by decide +kernel
theorem xc49_25 : block (columnOK false false xv49 ws radial49) 25 1 = true := by decide +kernel
theorem xc49_26 : block (columnOK false false xv49 ws radial49) 26 1 = true := by decide +kernel
theorem xc49_27 : block (columnOK false false xv49 ws radial49) 27 1 = true := by decide +kernel
theorem xc49_28 : block (columnOK false false xv49 ws radial49) 28 1 = true := by decide +kernel
theorem xc49_29 : block (columnOK false false xv49 ws radial49) 29 1 = true := by decide +kernel
theorem xc49_30 : block (columnOK false false xv49 ws radial49) 30 1 = true := by decide +kernel
theorem xc49_31 : block (columnOK false false xv49 ws radial49) 31 1 = true := by decide +kernel
theorem xc49_32 : block (columnOK false false xv49 ws radial49) 32 1 = true := by decide +kernel
theorem xc49_33 : block (columnOK false false xv49 ws radial49) 33 1 = true := by decide +kernel
theorem xc49_34 : block (columnOK false false xv49 ws radial49) 34 1 = true := by decide +kernel
theorem xc49_35 : block (columnOK false false xv49 ws radial49) 35 1 = true := by decide +kernel
theorem xc49_36 : block (columnOK false false xv49 ws radial49) 36 1 = true := by decide +kernel
theorem xc49_37 : block (columnOK false false xv49 ws radial49) 37 1 = true := by decide +kernel
theorem xc49_38 : block (columnOK false false xv49 ws radial49) 38 1 = true := by decide +kernel
theorem xc49_39 : block (columnOK false false xv49 ws radial49) 39 1 = true := by decide +kernel
theorem xc49_40 : block (columnOK false false xv49 ws radial49) 40 1 = true := by decide +kernel
theorem xc49_41 : block (columnOK false false xv49 ws radial49) 41 1 = true := by decide +kernel
theorem xc49_42 : block (columnOK false false xv49 ws radial49) 42 1 = true := by decide +kernel
theorem xc49_43 : block (columnOK false false xv49 ws radial49) 43 1 = true := by decide +kernel
theorem xc49_44 : block (columnOK false false xv49 ws radial49) 44 1 = true := by decide +kernel
theorem xc49_45 : block (columnOK false false xv49 ws radial49) 45 1 = true := by decide +kernel
theorem xc49_46 : block (columnOK false false xv49 ws radial49) 46 1 = true := by decide +kernel
theorem xc49_47 : block (columnOK false false xv49 ws radial49) 47 1 = true := by decide +kernel
theorem xc49_48 : block (columnOK false false xv49 ws radial49) 48 1 = true := by decide +kernel
theorem xc49_49 : block (columnOK false false xv49 ws radial49) 49 1 = true := by decide +kernel
theorem xc49_50 : block (columnOK false false xv49 ws radial49) 50 1 = true := by decide +kernel
theorem xc49_51 : block (columnOK false false xv49 ws radial49) 51 1 = true := by decide +kernel
theorem xc49_52 : block (columnOK false false xv49 ws radial49) 52 1 = true := by decide +kernel
theorem xc49_53 : block (columnOK false false xv49 ws radial49) 53 1 = true := by decide +kernel
theorem xc49_54 : block (columnOK false false xv49 ws radial49) 54 1 = true := by decide +kernel
theorem xc49_55 : block (columnOK false false xv49 ws radial49) 55 1 = true := by decide +kernel
theorem xc49_56 : block (columnOK false false xv49 ws radial49) 56 1 = true := by decide +kernel
theorem xc49_57 : block (columnOK false false xv49 ws radial49) 57 1 = true := by decide +kernel
theorem xc49_58 : block (columnOK false false xv49 ws radial49) 58 1 = true := by decide +kernel
theorem xc49_59 : block (columnOK false false xv49 ws radial49) 59 1 = true := by decide +kernel
theorem xc49_60 : block (columnOK false false xv49 ws radial49) 60 1 = true := by decide +kernel
theorem xc49 : every (columnOK false false xv49 ws radial49) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc49_0 xc49_1 rfl rfl) xc49_2 rfl rfl) xc49_3 rfl rfl) xc49_4 rfl rfl) xc49_5 rfl rfl) xc49_6 rfl rfl) xc49_7 rfl rfl) xc49_8 rfl rfl) xc49_9 rfl rfl) xc49_10 rfl rfl) xc49_11 rfl rfl) xc49_12 rfl rfl) xc49_13 rfl rfl) xc49_14 rfl rfl) xc49_15 rfl rfl) xc49_16 rfl rfl) xc49_17 rfl rfl) xc49_18 rfl rfl) xc49_19 rfl rfl) xc49_20 rfl rfl) xc49_21 rfl rfl) xc49_22 rfl rfl) xc49_23 rfl rfl) xc49_24 rfl rfl) xc49_25 rfl rfl) xc49_26 rfl rfl) xc49_27 rfl rfl) xc49_28 rfl rfl) xc49_29 rfl rfl) xc49_30 rfl rfl) xc49_31 rfl rfl) xc49_32 rfl rfl) xc49_33 rfl rfl) xc49_34 rfl rfl) xc49_35 rfl rfl) xc49_36 rfl rfl) xc49_37 rfl rfl) xc49_38 rfl rfl) xc49_39 rfl rfl) xc49_40 rfl rfl) xc49_41 rfl rfl) xc49_42 rfl rfl) xc49_43 rfl rfl) xc49_44 rfl rfl) xc49_45 rfl rfl) xc49_46 rfl rfl) xc49_47 rfl rfl) xc49_48 rfl rfl) xc49_49 rfl rfl) xc49_50 rfl rfl) xc49_51 rfl rfl) xc49_52 rfl rfl) xc49_53 rfl rfl) xc49_54 rfl rfl) xc49_55 rfl rfl) xc49_56 rfl rfl) xc49_57 rfl rfl) xc49_58 rfl rfl) xc49_59 rfl rfl) xc49_60 rfl rfl)
theorem xl49 : link 514 false false (evenRows (read x49)) xv49 ws radial49 = true :=
  linkFull xt49 xc49 (by decide +kernel)
