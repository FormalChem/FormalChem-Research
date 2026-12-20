import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x74 : Data := xTaylor 74
theorem xr74_0 : block (radChecks 74 x74) 0 80 = true := radBlock_to_block 74 x74 0 80 (by decide +kernel)
theorem xr74_1 : block (radChecks 74 x74) 80 80 = true := radBlock_to_block 74 x74 80 80 (by decide +kernel)
theorem xr74_2 : block (radChecks 74 x74) 160 80 = true := radBlock_to_block 74 x74 160 80 (by decide +kernel)
theorem xr74_3 : block (radChecks 74 x74) 240 80 = true := radBlock_to_block 74 x74 240 80 (by decide +kernel)
theorem xr74_4 : block (radChecks 74 x74) 320 80 = true := radBlock_to_block 74 x74 320 80 (by decide +kernel)
theorem xr74_5 : block (radChecks 74 x74) 400 80 = true := radBlock_to_block 74 x74 400 80 (by decide +kernel)
theorem xr74_6 : block (radChecks 74 x74) 480 80 = true := radBlock_to_block 74 x74 480 80 (by decide +kernel)
theorem xr74_7 : block (radChecks 74 x74) 560 80 = true := radBlock_to_block 74 x74 560 80 (by decide +kernel)
theorem xr74_8 : block (radChecks 74 x74) 640 80 = true := radBlock_to_block 74 x74 640 80 (by decide +kernel)
theorem xr74_9 : block (radChecks 74 x74) 720 80 = true := radBlock_to_block 74 x74 720 80 (by decide +kernel)
theorem xr74_10 : block (radChecks 74 x74) 800 80 = true := radBlock_to_block 74 x74 800 80 (by decide +kernel)
theorem xr74_11 : block (radChecks 74 x74) 880 80 = true := radBlock_to_block 74 x74 880 80 (by decide +kernel)
theorem xr74_12 : block (radChecks 74 x74) 960 65 = true := radBlock_to_block 74 x74 960 65 (by decide +kernel)
theorem xr74 : radialOK (xcell 74) (read x74) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr74_0 xr74_1 rfl rfl) xr74_2 rfl rfl) xr74_3 rfl rfl) xr74_4 rfl rfl) xr74_5 rfl rfl) xr74_6 rfl rfl) xr74_7 rfl rfl) xr74_8 rfl rfl) xr74_9 rfl rfl) xr74_10 rfl rfl) xr74_11 rfl rfl) xr74_12 rfl rfl) (by decide +kernel)

def xv74 : PackedRows := xPacked 74
theorem xt74_0 : block (taylorOK (evenRows (read x74)) xv74) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 0 65 (by decide +kernel)
theorem xt74_1 : block (taylorOK (evenRows (read x74)) xv74) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 65 65 (by decide +kernel)
theorem xt74_2 : block (taylorOK (evenRows (read x74)) xv74) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 130 65 (by decide +kernel)
theorem xt74_3 : block (taylorOK (evenRows (read x74)) xv74) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 195 65 (by decide +kernel)
theorem xt74_4 : block (taylorOK (evenRows (read x74)) xv74) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 260 65 (by decide +kernel)
theorem xt74_5 : block (taylorOK (evenRows (read x74)) xv74) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 325 65 (by decide +kernel)
theorem xt74_6 : block (taylorOK (evenRows (read x74)) xv74) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 390 65 (by decide +kernel)
theorem xt74_7 : block (taylorOK (evenRows (read x74)) xv74) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x74 xv74 455 59 (by decide +kernel)
theorem xt74 : every (taylorOK (evenRows (read x74)) xv74) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt74_0 xt74_1 rfl rfl) xt74_2 rfl rfl) xt74_3 rfl rfl) xt74_4 rfl rfl) xt74_5 rfl rfl) xt74_6 rfl rfl) xt74_7 rfl rfl)
theorem xc74_0 : block (columnOK false false xv74 ws radial74) 0 1 = true := by decide +kernel
theorem xc74_1 : block (columnOK false false xv74 ws radial74) 1 1 = true := by decide +kernel
theorem xc74_2 : block (columnOK false false xv74 ws radial74) 2 1 = true := by decide +kernel
theorem xc74_3 : block (columnOK false false xv74 ws radial74) 3 1 = true := by decide +kernel
theorem xc74_4 : block (columnOK false false xv74 ws radial74) 4 1 = true := by decide +kernel
theorem xc74_5 : block (columnOK false false xv74 ws radial74) 5 1 = true := by decide +kernel
theorem xc74_6 : block (columnOK false false xv74 ws radial74) 6 1 = true := by decide +kernel
theorem xc74_7 : block (columnOK false false xv74 ws radial74) 7 1 = true := by decide +kernel
theorem xc74_8 : block (columnOK false false xv74 ws radial74) 8 1 = true := by decide +kernel
theorem xc74_9 : block (columnOK false false xv74 ws radial74) 9 1 = true := by decide +kernel
theorem xc74_10 : block (columnOK false false xv74 ws radial74) 10 1 = true := by decide +kernel
theorem xc74_11 : block (columnOK false false xv74 ws radial74) 11 1 = true := by decide +kernel
theorem xc74_12 : block (columnOK false false xv74 ws radial74) 12 1 = true := by decide +kernel
theorem xc74_13 : block (columnOK false false xv74 ws radial74) 13 1 = true := by decide +kernel
theorem xc74_14 : block (columnOK false false xv74 ws radial74) 14 1 = true := by decide +kernel
theorem xc74_15 : block (columnOK false false xv74 ws radial74) 15 1 = true := by decide +kernel
theorem xc74_16 : block (columnOK false false xv74 ws radial74) 16 1 = true := by decide +kernel
theorem xc74_17 : block (columnOK false false xv74 ws radial74) 17 1 = true := by decide +kernel
theorem xc74_18 : block (columnOK false false xv74 ws radial74) 18 1 = true := by decide +kernel
theorem xc74_19 : block (columnOK false false xv74 ws radial74) 19 1 = true := by decide +kernel
theorem xc74_20 : block (columnOK false false xv74 ws radial74) 20 1 = true := by decide +kernel
theorem xc74_21 : block (columnOK false false xv74 ws radial74) 21 1 = true := by decide +kernel
theorem xc74_22 : block (columnOK false false xv74 ws radial74) 22 1 = true := by decide +kernel
theorem xc74_23 : block (columnOK false false xv74 ws radial74) 23 1 = true := by decide +kernel
theorem xc74_24 : block (columnOK false false xv74 ws radial74) 24 1 = true := by decide +kernel
theorem xc74_25 : block (columnOK false false xv74 ws radial74) 25 1 = true := by decide +kernel
theorem xc74_26 : block (columnOK false false xv74 ws radial74) 26 1 = true := by decide +kernel
theorem xc74_27 : block (columnOK false false xv74 ws radial74) 27 1 = true := by decide +kernel
theorem xc74_28 : block (columnOK false false xv74 ws radial74) 28 1 = true := by decide +kernel
theorem xc74_29 : block (columnOK false false xv74 ws radial74) 29 1 = true := by decide +kernel
theorem xc74_30 : block (columnOK false false xv74 ws radial74) 30 1 = true := by decide +kernel
theorem xc74_31 : block (columnOK false false xv74 ws radial74) 31 1 = true := by decide +kernel
theorem xc74_32 : block (columnOK false false xv74 ws radial74) 32 1 = true := by decide +kernel
theorem xc74_33 : block (columnOK false false xv74 ws radial74) 33 1 = true := by decide +kernel
theorem xc74_34 : block (columnOK false false xv74 ws radial74) 34 1 = true := by decide +kernel
theorem xc74_35 : block (columnOK false false xv74 ws radial74) 35 1 = true := by decide +kernel
theorem xc74_36 : block (columnOK false false xv74 ws radial74) 36 1 = true := by decide +kernel
theorem xc74_37 : block (columnOK false false xv74 ws radial74) 37 1 = true := by decide +kernel
theorem xc74_38 : block (columnOK false false xv74 ws radial74) 38 1 = true := by decide +kernel
theorem xc74_39 : block (columnOK false false xv74 ws radial74) 39 1 = true := by decide +kernel
theorem xc74_40 : block (columnOK false false xv74 ws radial74) 40 1 = true := by decide +kernel
theorem xc74_41 : block (columnOK false false xv74 ws radial74) 41 1 = true := by decide +kernel
theorem xc74_42 : block (columnOK false false xv74 ws radial74) 42 1 = true := by decide +kernel
theorem xc74_43 : block (columnOK false false xv74 ws radial74) 43 1 = true := by decide +kernel
theorem xc74_44 : block (columnOK false false xv74 ws radial74) 44 1 = true := by decide +kernel
theorem xc74_45 : block (columnOK false false xv74 ws radial74) 45 1 = true := by decide +kernel
theorem xc74_46 : block (columnOK false false xv74 ws radial74) 46 1 = true := by decide +kernel
theorem xc74_47 : block (columnOK false false xv74 ws radial74) 47 1 = true := by decide +kernel
theorem xc74_48 : block (columnOK false false xv74 ws radial74) 48 1 = true := by decide +kernel
theorem xc74_49 : block (columnOK false false xv74 ws radial74) 49 1 = true := by decide +kernel
theorem xc74_50 : block (columnOK false false xv74 ws radial74) 50 1 = true := by decide +kernel
theorem xc74_51 : block (columnOK false false xv74 ws radial74) 51 1 = true := by decide +kernel
theorem xc74_52 : block (columnOK false false xv74 ws radial74) 52 1 = true := by decide +kernel
theorem xc74_53 : block (columnOK false false xv74 ws radial74) 53 1 = true := by decide +kernel
theorem xc74_54 : block (columnOK false false xv74 ws radial74) 54 1 = true := by decide +kernel
theorem xc74_55 : block (columnOK false false xv74 ws radial74) 55 1 = true := by decide +kernel
theorem xc74_56 : block (columnOK false false xv74 ws radial74) 56 1 = true := by decide +kernel
theorem xc74_57 : block (columnOK false false xv74 ws radial74) 57 1 = true := by decide +kernel
theorem xc74_58 : block (columnOK false false xv74 ws radial74) 58 1 = true := by decide +kernel
theorem xc74_59 : block (columnOK false false xv74 ws radial74) 59 1 = true := by decide +kernel
theorem xc74_60 : block (columnOK false false xv74 ws radial74) 60 1 = true := by decide +kernel
theorem xc74 : every (columnOK false false xv74 ws radial74) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc74_0 xc74_1 rfl rfl) xc74_2 rfl rfl) xc74_3 rfl rfl) xc74_4 rfl rfl) xc74_5 rfl rfl) xc74_6 rfl rfl) xc74_7 rfl rfl) xc74_8 rfl rfl) xc74_9 rfl rfl) xc74_10 rfl rfl) xc74_11 rfl rfl) xc74_12 rfl rfl) xc74_13 rfl rfl) xc74_14 rfl rfl) xc74_15 rfl rfl) xc74_16 rfl rfl) xc74_17 rfl rfl) xc74_18 rfl rfl) xc74_19 rfl rfl) xc74_20 rfl rfl) xc74_21 rfl rfl) xc74_22 rfl rfl) xc74_23 rfl rfl) xc74_24 rfl rfl) xc74_25 rfl rfl) xc74_26 rfl rfl) xc74_27 rfl rfl) xc74_28 rfl rfl) xc74_29 rfl rfl) xc74_30 rfl rfl) xc74_31 rfl rfl) xc74_32 rfl rfl) xc74_33 rfl rfl) xc74_34 rfl rfl) xc74_35 rfl rfl) xc74_36 rfl rfl) xc74_37 rfl rfl) xc74_38 rfl rfl) xc74_39 rfl rfl) xc74_40 rfl rfl) xc74_41 rfl rfl) xc74_42 rfl rfl) xc74_43 rfl rfl) xc74_44 rfl rfl) xc74_45 rfl rfl) xc74_46 rfl rfl) xc74_47 rfl rfl) xc74_48 rfl rfl) xc74_49 rfl rfl) xc74_50 rfl rfl) xc74_51 rfl rfl) xc74_52 rfl rfl) xc74_53 rfl rfl) xc74_54 rfl rfl) xc74_55 rfl rfl) xc74_56 rfl rfl) xc74_57 rfl rfl) xc74_58 rfl rfl) xc74_59 rfl rfl) xc74_60 rfl rfl)
theorem xl74 : link 514 false false (evenRows (read x74)) xv74 ws radial74 = true :=
  linkFull xt74 xc74 (by decide +kernel)
