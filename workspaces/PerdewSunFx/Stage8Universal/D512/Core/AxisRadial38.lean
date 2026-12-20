import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x38 : Data := xTaylor 38
theorem xr38_0 : block (radChecks 38 x38) 0 80 = true := radBlock_to_block 38 x38 0 80 (by decide +kernel)
theorem xr38_1 : block (radChecks 38 x38) 80 80 = true := radBlock_to_block 38 x38 80 80 (by decide +kernel)
theorem xr38_2 : block (radChecks 38 x38) 160 80 = true := radBlock_to_block 38 x38 160 80 (by decide +kernel)
theorem xr38_3 : block (radChecks 38 x38) 240 80 = true := radBlock_to_block 38 x38 240 80 (by decide +kernel)
theorem xr38_4 : block (radChecks 38 x38) 320 80 = true := radBlock_to_block 38 x38 320 80 (by decide +kernel)
theorem xr38_5 : block (radChecks 38 x38) 400 80 = true := radBlock_to_block 38 x38 400 80 (by decide +kernel)
theorem xr38_6 : block (radChecks 38 x38) 480 80 = true := radBlock_to_block 38 x38 480 80 (by decide +kernel)
theorem xr38_7 : block (radChecks 38 x38) 560 80 = true := radBlock_to_block 38 x38 560 80 (by decide +kernel)
theorem xr38_8 : block (radChecks 38 x38) 640 80 = true := radBlock_to_block 38 x38 640 80 (by decide +kernel)
theorem xr38_9 : block (radChecks 38 x38) 720 80 = true := radBlock_to_block 38 x38 720 80 (by decide +kernel)
theorem xr38_10 : block (radChecks 38 x38) 800 80 = true := radBlock_to_block 38 x38 800 80 (by decide +kernel)
theorem xr38_11 : block (radChecks 38 x38) 880 80 = true := radBlock_to_block 38 x38 880 80 (by decide +kernel)
theorem xr38_12 : block (radChecks 38 x38) 960 65 = true := radBlock_to_block 38 x38 960 65 (by decide +kernel)
theorem xr38 : radialOK (xcell 38) (read x38) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr38_0 xr38_1 rfl rfl) xr38_2 rfl rfl) xr38_3 rfl rfl) xr38_4 rfl rfl) xr38_5 rfl rfl) xr38_6 rfl rfl) xr38_7 rfl rfl) xr38_8 rfl rfl) xr38_9 rfl rfl) xr38_10 rfl rfl) xr38_11 rfl rfl) xr38_12 rfl rfl) (by decide +kernel)

def xv38 : PackedRows := xPacked 38
theorem xt38_0 : block (taylorOK (evenRows (read x38)) xv38) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 0 65 (by decide +kernel)
theorem xt38_1 : block (taylorOK (evenRows (read x38)) xv38) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 65 65 (by decide +kernel)
theorem xt38_2 : block (taylorOK (evenRows (read x38)) xv38) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 130 65 (by decide +kernel)
theorem xt38_3 : block (taylorOK (evenRows (read x38)) xv38) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 195 65 (by decide +kernel)
theorem xt38_4 : block (taylorOK (evenRows (read x38)) xv38) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 260 65 (by decide +kernel)
theorem xt38_5 : block (taylorOK (evenRows (read x38)) xv38) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 325 65 (by decide +kernel)
theorem xt38_6 : block (taylorOK (evenRows (read x38)) xv38) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 390 65 (by decide +kernel)
theorem xt38_7 : block (taylorOK (evenRows (read x38)) xv38) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x38 xv38 455 59 (by decide +kernel)
theorem xt38 : every (taylorOK (evenRows (read x38)) xv38) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt38_0 xt38_1 rfl rfl) xt38_2 rfl rfl) xt38_3 rfl rfl) xt38_4 rfl rfl) xt38_5 rfl rfl) xt38_6 rfl rfl) xt38_7 rfl rfl)
theorem xc38_0 : block (columnOK false false xv38 ws radial38) 0 1 = true := by decide +kernel
theorem xc38_1 : block (columnOK false false xv38 ws radial38) 1 1 = true := by decide +kernel
theorem xc38_2 : block (columnOK false false xv38 ws radial38) 2 1 = true := by decide +kernel
theorem xc38_3 : block (columnOK false false xv38 ws radial38) 3 1 = true := by decide +kernel
theorem xc38_4 : block (columnOK false false xv38 ws radial38) 4 1 = true := by decide +kernel
theorem xc38_5 : block (columnOK false false xv38 ws radial38) 5 1 = true := by decide +kernel
theorem xc38_6 : block (columnOK false false xv38 ws radial38) 6 1 = true := by decide +kernel
theorem xc38_7 : block (columnOK false false xv38 ws radial38) 7 1 = true := by decide +kernel
theorem xc38_8 : block (columnOK false false xv38 ws radial38) 8 1 = true := by decide +kernel
theorem xc38_9 : block (columnOK false false xv38 ws radial38) 9 1 = true := by decide +kernel
theorem xc38_10 : block (columnOK false false xv38 ws radial38) 10 1 = true := by decide +kernel
theorem xc38_11 : block (columnOK false false xv38 ws radial38) 11 1 = true := by decide +kernel
theorem xc38_12 : block (columnOK false false xv38 ws radial38) 12 1 = true := by decide +kernel
theorem xc38_13 : block (columnOK false false xv38 ws radial38) 13 1 = true := by decide +kernel
theorem xc38_14 : block (columnOK false false xv38 ws radial38) 14 1 = true := by decide +kernel
theorem xc38_15 : block (columnOK false false xv38 ws radial38) 15 1 = true := by decide +kernel
theorem xc38_16 : block (columnOK false false xv38 ws radial38) 16 1 = true := by decide +kernel
theorem xc38_17 : block (columnOK false false xv38 ws radial38) 17 1 = true := by decide +kernel
theorem xc38_18 : block (columnOK false false xv38 ws radial38) 18 1 = true := by decide +kernel
theorem xc38_19 : block (columnOK false false xv38 ws radial38) 19 1 = true := by decide +kernel
theorem xc38_20 : block (columnOK false false xv38 ws radial38) 20 1 = true := by decide +kernel
theorem xc38_21 : block (columnOK false false xv38 ws radial38) 21 1 = true := by decide +kernel
theorem xc38_22 : block (columnOK false false xv38 ws radial38) 22 1 = true := by decide +kernel
theorem xc38_23 : block (columnOK false false xv38 ws radial38) 23 1 = true := by decide +kernel
theorem xc38_24 : block (columnOK false false xv38 ws radial38) 24 1 = true := by decide +kernel
theorem xc38_25 : block (columnOK false false xv38 ws radial38) 25 1 = true := by decide +kernel
theorem xc38_26 : block (columnOK false false xv38 ws radial38) 26 1 = true := by decide +kernel
theorem xc38_27 : block (columnOK false false xv38 ws radial38) 27 1 = true := by decide +kernel
theorem xc38_28 : block (columnOK false false xv38 ws radial38) 28 1 = true := by decide +kernel
theorem xc38_29 : block (columnOK false false xv38 ws radial38) 29 1 = true := by decide +kernel
theorem xc38_30 : block (columnOK false false xv38 ws radial38) 30 1 = true := by decide +kernel
theorem xc38_31 : block (columnOK false false xv38 ws radial38) 31 1 = true := by decide +kernel
theorem xc38_32 : block (columnOK false false xv38 ws radial38) 32 1 = true := by decide +kernel
theorem xc38_33 : block (columnOK false false xv38 ws radial38) 33 1 = true := by decide +kernel
theorem xc38_34 : block (columnOK false false xv38 ws radial38) 34 1 = true := by decide +kernel
theorem xc38_35 : block (columnOK false false xv38 ws radial38) 35 1 = true := by decide +kernel
theorem xc38_36 : block (columnOK false false xv38 ws radial38) 36 1 = true := by decide +kernel
theorem xc38_37 : block (columnOK false false xv38 ws radial38) 37 1 = true := by decide +kernel
theorem xc38_38 : block (columnOK false false xv38 ws radial38) 38 1 = true := by decide +kernel
theorem xc38_39 : block (columnOK false false xv38 ws radial38) 39 1 = true := by decide +kernel
theorem xc38_40 : block (columnOK false false xv38 ws radial38) 40 1 = true := by decide +kernel
theorem xc38_41 : block (columnOK false false xv38 ws radial38) 41 1 = true := by decide +kernel
theorem xc38_42 : block (columnOK false false xv38 ws radial38) 42 1 = true := by decide +kernel
theorem xc38_43 : block (columnOK false false xv38 ws radial38) 43 1 = true := by decide +kernel
theorem xc38_44 : block (columnOK false false xv38 ws radial38) 44 1 = true := by decide +kernel
theorem xc38_45 : block (columnOK false false xv38 ws radial38) 45 1 = true := by decide +kernel
theorem xc38_46 : block (columnOK false false xv38 ws radial38) 46 1 = true := by decide +kernel
theorem xc38_47 : block (columnOK false false xv38 ws radial38) 47 1 = true := by decide +kernel
theorem xc38_48 : block (columnOK false false xv38 ws radial38) 48 1 = true := by decide +kernel
theorem xc38_49 : block (columnOK false false xv38 ws radial38) 49 1 = true := by decide +kernel
theorem xc38_50 : block (columnOK false false xv38 ws radial38) 50 1 = true := by decide +kernel
theorem xc38_51 : block (columnOK false false xv38 ws radial38) 51 1 = true := by decide +kernel
theorem xc38_52 : block (columnOK false false xv38 ws radial38) 52 1 = true := by decide +kernel
theorem xc38_53 : block (columnOK false false xv38 ws radial38) 53 1 = true := by decide +kernel
theorem xc38_54 : block (columnOK false false xv38 ws radial38) 54 1 = true := by decide +kernel
theorem xc38_55 : block (columnOK false false xv38 ws radial38) 55 1 = true := by decide +kernel
theorem xc38_56 : block (columnOK false false xv38 ws radial38) 56 1 = true := by decide +kernel
theorem xc38_57 : block (columnOK false false xv38 ws radial38) 57 1 = true := by decide +kernel
theorem xc38_58 : block (columnOK false false xv38 ws radial38) 58 1 = true := by decide +kernel
theorem xc38_59 : block (columnOK false false xv38 ws radial38) 59 1 = true := by decide +kernel
theorem xc38_60 : block (columnOK false false xv38 ws radial38) 60 1 = true := by decide +kernel
theorem xc38 : every (columnOK false false xv38 ws radial38) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc38_0 xc38_1 rfl rfl) xc38_2 rfl rfl) xc38_3 rfl rfl) xc38_4 rfl rfl) xc38_5 rfl rfl) xc38_6 rfl rfl) xc38_7 rfl rfl) xc38_8 rfl rfl) xc38_9 rfl rfl) xc38_10 rfl rfl) xc38_11 rfl rfl) xc38_12 rfl rfl) xc38_13 rfl rfl) xc38_14 rfl rfl) xc38_15 rfl rfl) xc38_16 rfl rfl) xc38_17 rfl rfl) xc38_18 rfl rfl) xc38_19 rfl rfl) xc38_20 rfl rfl) xc38_21 rfl rfl) xc38_22 rfl rfl) xc38_23 rfl rfl) xc38_24 rfl rfl) xc38_25 rfl rfl) xc38_26 rfl rfl) xc38_27 rfl rfl) xc38_28 rfl rfl) xc38_29 rfl rfl) xc38_30 rfl rfl) xc38_31 rfl rfl) xc38_32 rfl rfl) xc38_33 rfl rfl) xc38_34 rfl rfl) xc38_35 rfl rfl) xc38_36 rfl rfl) xc38_37 rfl rfl) xc38_38 rfl rfl) xc38_39 rfl rfl) xc38_40 rfl rfl) xc38_41 rfl rfl) xc38_42 rfl rfl) xc38_43 rfl rfl) xc38_44 rfl rfl) xc38_45 rfl rfl) xc38_46 rfl rfl) xc38_47 rfl rfl) xc38_48 rfl rfl) xc38_49 rfl rfl) xc38_50 rfl rfl) xc38_51 rfl rfl) xc38_52 rfl rfl) xc38_53 rfl rfl) xc38_54 rfl rfl) xc38_55 rfl rfl) xc38_56 rfl rfl) xc38_57 rfl rfl) xc38_58 rfl rfl) xc38_59 rfl rfl) xc38_60 rfl rfl)
theorem xl38 : link 514 false false (evenRows (read x38)) xv38 ws radial38 = true :=
  linkFull xt38 xc38 (by decide +kernel)
