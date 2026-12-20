import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x85 : Data := xTaylor 85
theorem xr85_0 : block (radChecks 85 x85) 0 80 = true := radBlock_to_block 85 x85 0 80 (by decide +kernel)
theorem xr85_1 : block (radChecks 85 x85) 80 80 = true := radBlock_to_block 85 x85 80 80 (by decide +kernel)
theorem xr85_2 : block (radChecks 85 x85) 160 80 = true := radBlock_to_block 85 x85 160 80 (by decide +kernel)
theorem xr85_3 : block (radChecks 85 x85) 240 80 = true := radBlock_to_block 85 x85 240 80 (by decide +kernel)
theorem xr85_4 : block (radChecks 85 x85) 320 80 = true := radBlock_to_block 85 x85 320 80 (by decide +kernel)
theorem xr85_5 : block (radChecks 85 x85) 400 80 = true := radBlock_to_block 85 x85 400 80 (by decide +kernel)
theorem xr85_6 : block (radChecks 85 x85) 480 80 = true := radBlock_to_block 85 x85 480 80 (by decide +kernel)
theorem xr85_7 : block (radChecks 85 x85) 560 80 = true := radBlock_to_block 85 x85 560 80 (by decide +kernel)
theorem xr85_8 : block (radChecks 85 x85) 640 80 = true := radBlock_to_block 85 x85 640 80 (by decide +kernel)
theorem xr85_9 : block (radChecks 85 x85) 720 80 = true := radBlock_to_block 85 x85 720 80 (by decide +kernel)
theorem xr85_10 : block (radChecks 85 x85) 800 80 = true := radBlock_to_block 85 x85 800 80 (by decide +kernel)
theorem xr85_11 : block (radChecks 85 x85) 880 80 = true := radBlock_to_block 85 x85 880 80 (by decide +kernel)
theorem xr85_12 : block (radChecks 85 x85) 960 65 = true := radBlock_to_block 85 x85 960 65 (by decide +kernel)
theorem xr85 : radialOK (xcell 85) (read x85) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr85_0 xr85_1 rfl rfl) xr85_2 rfl rfl) xr85_3 rfl rfl) xr85_4 rfl rfl) xr85_5 rfl rfl) xr85_6 rfl rfl) xr85_7 rfl rfl) xr85_8 rfl rfl) xr85_9 rfl rfl) xr85_10 rfl rfl) xr85_11 rfl rfl) xr85_12 rfl rfl) (by decide +kernel)

def xv85 : PackedRows := xPacked 85
theorem xt85_0 : block (taylorOK (evenRows (read x85)) xv85) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 0 65 (by decide +kernel)
theorem xt85_1 : block (taylorOK (evenRows (read x85)) xv85) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 65 65 (by decide +kernel)
theorem xt85_2 : block (taylorOK (evenRows (read x85)) xv85) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 130 65 (by decide +kernel)
theorem xt85_3 : block (taylorOK (evenRows (read x85)) xv85) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 195 65 (by decide +kernel)
theorem xt85_4 : block (taylorOK (evenRows (read x85)) xv85) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 260 65 (by decide +kernel)
theorem xt85_5 : block (taylorOK (evenRows (read x85)) xv85) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 325 65 (by decide +kernel)
theorem xt85_6 : block (taylorOK (evenRows (read x85)) xv85) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 390 65 (by decide +kernel)
theorem xt85_7 : block (taylorOK (evenRows (read x85)) xv85) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x85 xv85 455 59 (by decide +kernel)
theorem xt85 : every (taylorOK (evenRows (read x85)) xv85) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt85_0 xt85_1 rfl rfl) xt85_2 rfl rfl) xt85_3 rfl rfl) xt85_4 rfl rfl) xt85_5 rfl rfl) xt85_6 rfl rfl) xt85_7 rfl rfl)
theorem xc85_0 : block (columnOK false false xv85 ws radial85) 0 1 = true := by decide +kernel
theorem xc85_1 : block (columnOK false false xv85 ws radial85) 1 1 = true := by decide +kernel
theorem xc85_2 : block (columnOK false false xv85 ws radial85) 2 1 = true := by decide +kernel
theorem xc85_3 : block (columnOK false false xv85 ws radial85) 3 1 = true := by decide +kernel
theorem xc85_4 : block (columnOK false false xv85 ws radial85) 4 1 = true := by decide +kernel
theorem xc85_5 : block (columnOK false false xv85 ws radial85) 5 1 = true := by decide +kernel
theorem xc85_6 : block (columnOK false false xv85 ws radial85) 6 1 = true := by decide +kernel
theorem xc85_7 : block (columnOK false false xv85 ws radial85) 7 1 = true := by decide +kernel
theorem xc85_8 : block (columnOK false false xv85 ws radial85) 8 1 = true := by decide +kernel
theorem xc85_9 : block (columnOK false false xv85 ws radial85) 9 1 = true := by decide +kernel
theorem xc85_10 : block (columnOK false false xv85 ws radial85) 10 1 = true := by decide +kernel
theorem xc85_11 : block (columnOK false false xv85 ws radial85) 11 1 = true := by decide +kernel
theorem xc85_12 : block (columnOK false false xv85 ws radial85) 12 1 = true := by decide +kernel
theorem xc85_13 : block (columnOK false false xv85 ws radial85) 13 1 = true := by decide +kernel
theorem xc85_14 : block (columnOK false false xv85 ws radial85) 14 1 = true := by decide +kernel
theorem xc85_15 : block (columnOK false false xv85 ws radial85) 15 1 = true := by decide +kernel
theorem xc85_16 : block (columnOK false false xv85 ws radial85) 16 1 = true := by decide +kernel
theorem xc85_17 : block (columnOK false false xv85 ws radial85) 17 1 = true := by decide +kernel
theorem xc85_18 : block (columnOK false false xv85 ws radial85) 18 1 = true := by decide +kernel
theorem xc85_19 : block (columnOK false false xv85 ws radial85) 19 1 = true := by decide +kernel
theorem xc85_20 : block (columnOK false false xv85 ws radial85) 20 1 = true := by decide +kernel
theorem xc85_21 : block (columnOK false false xv85 ws radial85) 21 1 = true := by decide +kernel
theorem xc85_22 : block (columnOK false false xv85 ws radial85) 22 1 = true := by decide +kernel
theorem xc85_23 : block (columnOK false false xv85 ws radial85) 23 1 = true := by decide +kernel
theorem xc85_24 : block (columnOK false false xv85 ws radial85) 24 1 = true := by decide +kernel
theorem xc85_25 : block (columnOK false false xv85 ws radial85) 25 1 = true := by decide +kernel
theorem xc85_26 : block (columnOK false false xv85 ws radial85) 26 1 = true := by decide +kernel
theorem xc85_27 : block (columnOK false false xv85 ws radial85) 27 1 = true := by decide +kernel
theorem xc85_28 : block (columnOK false false xv85 ws radial85) 28 1 = true := by decide +kernel
theorem xc85_29 : block (columnOK false false xv85 ws radial85) 29 1 = true := by decide +kernel
theorem xc85_30 : block (columnOK false false xv85 ws radial85) 30 1 = true := by decide +kernel
theorem xc85_31 : block (columnOK false false xv85 ws radial85) 31 1 = true := by decide +kernel
theorem xc85_32 : block (columnOK false false xv85 ws radial85) 32 1 = true := by decide +kernel
theorem xc85_33 : block (columnOK false false xv85 ws radial85) 33 1 = true := by decide +kernel
theorem xc85_34 : block (columnOK false false xv85 ws radial85) 34 1 = true := by decide +kernel
theorem xc85_35 : block (columnOK false false xv85 ws radial85) 35 1 = true := by decide +kernel
theorem xc85_36 : block (columnOK false false xv85 ws radial85) 36 1 = true := by decide +kernel
theorem xc85_37 : block (columnOK false false xv85 ws radial85) 37 1 = true := by decide +kernel
theorem xc85_38 : block (columnOK false false xv85 ws radial85) 38 1 = true := by decide +kernel
theorem xc85_39 : block (columnOK false false xv85 ws radial85) 39 1 = true := by decide +kernel
theorem xc85_40 : block (columnOK false false xv85 ws radial85) 40 1 = true := by decide +kernel
theorem xc85_41 : block (columnOK false false xv85 ws radial85) 41 1 = true := by decide +kernel
theorem xc85_42 : block (columnOK false false xv85 ws radial85) 42 1 = true := by decide +kernel
theorem xc85_43 : block (columnOK false false xv85 ws radial85) 43 1 = true := by decide +kernel
theorem xc85_44 : block (columnOK false false xv85 ws radial85) 44 1 = true := by decide +kernel
theorem xc85_45 : block (columnOK false false xv85 ws radial85) 45 1 = true := by decide +kernel
theorem xc85_46 : block (columnOK false false xv85 ws radial85) 46 1 = true := by decide +kernel
theorem xc85_47 : block (columnOK false false xv85 ws radial85) 47 1 = true := by decide +kernel
theorem xc85_48 : block (columnOK false false xv85 ws radial85) 48 1 = true := by decide +kernel
theorem xc85_49 : block (columnOK false false xv85 ws radial85) 49 1 = true := by decide +kernel
theorem xc85_50 : block (columnOK false false xv85 ws radial85) 50 1 = true := by decide +kernel
theorem xc85_51 : block (columnOK false false xv85 ws radial85) 51 1 = true := by decide +kernel
theorem xc85_52 : block (columnOK false false xv85 ws radial85) 52 1 = true := by decide +kernel
theorem xc85_53 : block (columnOK false false xv85 ws radial85) 53 1 = true := by decide +kernel
theorem xc85_54 : block (columnOK false false xv85 ws radial85) 54 1 = true := by decide +kernel
theorem xc85_55 : block (columnOK false false xv85 ws radial85) 55 1 = true := by decide +kernel
theorem xc85_56 : block (columnOK false false xv85 ws radial85) 56 1 = true := by decide +kernel
theorem xc85_57 : block (columnOK false false xv85 ws radial85) 57 1 = true := by decide +kernel
theorem xc85_58 : block (columnOK false false xv85 ws radial85) 58 1 = true := by decide +kernel
theorem xc85_59 : block (columnOK false false xv85 ws radial85) 59 1 = true := by decide +kernel
theorem xc85_60 : block (columnOK false false xv85 ws radial85) 60 1 = true := by decide +kernel
theorem xc85 : every (columnOK false false xv85 ws radial85) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc85_0 xc85_1 rfl rfl) xc85_2 rfl rfl) xc85_3 rfl rfl) xc85_4 rfl rfl) xc85_5 rfl rfl) xc85_6 rfl rfl) xc85_7 rfl rfl) xc85_8 rfl rfl) xc85_9 rfl rfl) xc85_10 rfl rfl) xc85_11 rfl rfl) xc85_12 rfl rfl) xc85_13 rfl rfl) xc85_14 rfl rfl) xc85_15 rfl rfl) xc85_16 rfl rfl) xc85_17 rfl rfl) xc85_18 rfl rfl) xc85_19 rfl rfl) xc85_20 rfl rfl) xc85_21 rfl rfl) xc85_22 rfl rfl) xc85_23 rfl rfl) xc85_24 rfl rfl) xc85_25 rfl rfl) xc85_26 rfl rfl) xc85_27 rfl rfl) xc85_28 rfl rfl) xc85_29 rfl rfl) xc85_30 rfl rfl) xc85_31 rfl rfl) xc85_32 rfl rfl) xc85_33 rfl rfl) xc85_34 rfl rfl) xc85_35 rfl rfl) xc85_36 rfl rfl) xc85_37 rfl rfl) xc85_38 rfl rfl) xc85_39 rfl rfl) xc85_40 rfl rfl) xc85_41 rfl rfl) xc85_42 rfl rfl) xc85_43 rfl rfl) xc85_44 rfl rfl) xc85_45 rfl rfl) xc85_46 rfl rfl) xc85_47 rfl rfl) xc85_48 rfl rfl) xc85_49 rfl rfl) xc85_50 rfl rfl) xc85_51 rfl rfl) xc85_52 rfl rfl) xc85_53 rfl rfl) xc85_54 rfl rfl) xc85_55 rfl rfl) xc85_56 rfl rfl) xc85_57 rfl rfl) xc85_58 rfl rfl) xc85_59 rfl rfl) xc85_60 rfl rfl)
theorem xl85 : link 514 false false (evenRows (read x85)) xv85 ws radial85 = true :=
  linkFull xt85 xc85 (by decide +kernel)
