import Stage8Universal.D512.Core.AxesD512_26
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x26 : Data := xTaylor 26
theorem xr26_0 : block (radChecks 26 x26) 0 80 = true := radBlock_to_block 26 x26 0 80 (by decide +kernel)
theorem xr26_1 : block (radChecks 26 x26) 80 80 = true := radBlock_to_block 26 x26 80 80 (by decide +kernel)
theorem xr26_2 : block (radChecks 26 x26) 160 80 = true := radBlock_to_block 26 x26 160 80 (by decide +kernel)
theorem xr26_3 : block (radChecks 26 x26) 240 80 = true := radBlock_to_block 26 x26 240 80 (by decide +kernel)
theorem xr26_4 : block (radChecks 26 x26) 320 80 = true := radBlock_to_block 26 x26 320 80 (by decide +kernel)
theorem xr26_5 : block (radChecks 26 x26) 400 80 = true := radBlock_to_block 26 x26 400 80 (by decide +kernel)
theorem xr26_6 : block (radChecks 26 x26) 480 80 = true := radBlock_to_block 26 x26 480 80 (by decide +kernel)
theorem xr26_7 : block (radChecks 26 x26) 560 80 = true := radBlock_to_block 26 x26 560 80 (by decide +kernel)
theorem xr26_8 : block (radChecks 26 x26) 640 80 = true := radBlock_to_block 26 x26 640 80 (by decide +kernel)
theorem xr26_9 : block (radChecks 26 x26) 720 80 = true := radBlock_to_block 26 x26 720 80 (by decide +kernel)
theorem xr26_10 : block (radChecks 26 x26) 800 80 = true := radBlock_to_block 26 x26 800 80 (by decide +kernel)
theorem xr26_11 : block (radChecks 26 x26) 880 80 = true := radBlock_to_block 26 x26 880 80 (by decide +kernel)
theorem xr26_12 : block (radChecks 26 x26) 960 65 = true := radBlock_to_block 26 x26 960 65 (by decide +kernel)
theorem xr26 : radialOK (xcell 26) (read x26) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr26_0 xr26_1 rfl rfl) xr26_2 rfl rfl) xr26_3 rfl rfl) xr26_4 rfl rfl) xr26_5 rfl rfl) xr26_6 rfl rfl) xr26_7 rfl rfl) xr26_8 rfl rfl) xr26_9 rfl rfl) xr26_10 rfl rfl) xr26_11 rfl rfl) xr26_12 rfl rfl) (by decide +kernel)

def xv26 : PackedRows := xPacked 26
theorem xt26_0 : block (taylorOK (evenRows (read x26)) xv26) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 0 65 (by decide +kernel)
theorem xt26_1 : block (taylorOK (evenRows (read x26)) xv26) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 65 65 (by decide +kernel)
theorem xt26_2 : block (taylorOK (evenRows (read x26)) xv26) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 130 65 (by decide +kernel)
theorem xt26_3 : block (taylorOK (evenRows (read x26)) xv26) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 195 65 (by decide +kernel)
theorem xt26_4 : block (taylorOK (evenRows (read x26)) xv26) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 260 65 (by decide +kernel)
theorem xt26_5 : block (taylorOK (evenRows (read x26)) xv26) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 325 65 (by decide +kernel)
theorem xt26_6 : block (taylorOK (evenRows (read x26)) xv26) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 390 65 (by decide +kernel)
theorem xt26_7 : block (taylorOK (evenRows (read x26)) xv26) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x26 xv26 455 59 (by decide +kernel)
theorem xt26 : every (taylorOK (evenRows (read x26)) xv26) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt26_0 xt26_1 rfl rfl) xt26_2 rfl rfl) xt26_3 rfl rfl) xt26_4 rfl rfl) xt26_5 rfl rfl) xt26_6 rfl rfl) xt26_7 rfl rfl)
theorem xc26_0 : block (columnOK false false xv26 ws radial26) 0 1 = true := by decide +kernel
theorem xc26_1 : block (columnOK false false xv26 ws radial26) 1 1 = true := by decide +kernel
theorem xc26_2 : block (columnOK false false xv26 ws radial26) 2 1 = true := by decide +kernel
theorem xc26_3 : block (columnOK false false xv26 ws radial26) 3 1 = true := by decide +kernel
theorem xc26_4 : block (columnOK false false xv26 ws radial26) 4 1 = true := by decide +kernel
theorem xc26_5 : block (columnOK false false xv26 ws radial26) 5 1 = true := by decide +kernel
theorem xc26_6 : block (columnOK false false xv26 ws radial26) 6 1 = true := by decide +kernel
theorem xc26_7 : block (columnOK false false xv26 ws radial26) 7 1 = true := by decide +kernel
theorem xc26_8 : block (columnOK false false xv26 ws radial26) 8 1 = true := by decide +kernel
theorem xc26_9 : block (columnOK false false xv26 ws radial26) 9 1 = true := by decide +kernel
theorem xc26_10 : block (columnOK false false xv26 ws radial26) 10 1 = true := by decide +kernel
theorem xc26_11 : block (columnOK false false xv26 ws radial26) 11 1 = true := by decide +kernel
theorem xc26_12 : block (columnOK false false xv26 ws radial26) 12 1 = true := by decide +kernel
theorem xc26_13 : block (columnOK false false xv26 ws radial26) 13 1 = true := by decide +kernel
theorem xc26_14 : block (columnOK false false xv26 ws radial26) 14 1 = true := by decide +kernel
theorem xc26_15 : block (columnOK false false xv26 ws radial26) 15 1 = true := by decide +kernel
theorem xc26_16 : block (columnOK false false xv26 ws radial26) 16 1 = true := by decide +kernel
theorem xc26_17 : block (columnOK false false xv26 ws radial26) 17 1 = true := by decide +kernel
theorem xc26_18 : block (columnOK false false xv26 ws radial26) 18 1 = true := by decide +kernel
theorem xc26_19 : block (columnOK false false xv26 ws radial26) 19 1 = true := by decide +kernel
theorem xc26_20 : block (columnOK false false xv26 ws radial26) 20 1 = true := by decide +kernel
theorem xc26_21 : block (columnOK false false xv26 ws radial26) 21 1 = true := by decide +kernel
theorem xc26_22 : block (columnOK false false xv26 ws radial26) 22 1 = true := by decide +kernel
theorem xc26_23 : block (columnOK false false xv26 ws radial26) 23 1 = true := by decide +kernel
theorem xc26_24 : block (columnOK false false xv26 ws radial26) 24 1 = true := by decide +kernel
theorem xc26_25 : block (columnOK false false xv26 ws radial26) 25 1 = true := by decide +kernel
theorem xc26_26 : block (columnOK false false xv26 ws radial26) 26 1 = true := by decide +kernel
theorem xc26_27 : block (columnOK false false xv26 ws radial26) 27 1 = true := by decide +kernel
theorem xc26_28 : block (columnOK false false xv26 ws radial26) 28 1 = true := by decide +kernel
theorem xc26_29 : block (columnOK false false xv26 ws radial26) 29 1 = true := by decide +kernel
theorem xc26_30 : block (columnOK false false xv26 ws radial26) 30 1 = true := by decide +kernel
theorem xc26_31 : block (columnOK false false xv26 ws radial26) 31 1 = true := by decide +kernel
theorem xc26_32 : block (columnOK false false xv26 ws radial26) 32 1 = true := by decide +kernel
theorem xc26_33 : block (columnOK false false xv26 ws radial26) 33 1 = true := by decide +kernel
theorem xc26_34 : block (columnOK false false xv26 ws radial26) 34 1 = true := by decide +kernel
theorem xc26_35 : block (columnOK false false xv26 ws radial26) 35 1 = true := by decide +kernel
theorem xc26_36 : block (columnOK false false xv26 ws radial26) 36 1 = true := by decide +kernel
theorem xc26_37 : block (columnOK false false xv26 ws radial26) 37 1 = true := by decide +kernel
theorem xc26_38 : block (columnOK false false xv26 ws radial26) 38 1 = true := by decide +kernel
theorem xc26_39 : block (columnOK false false xv26 ws radial26) 39 1 = true := by decide +kernel
theorem xc26_40 : block (columnOK false false xv26 ws radial26) 40 1 = true := by decide +kernel
theorem xc26_41 : block (columnOK false false xv26 ws radial26) 41 1 = true := by decide +kernel
theorem xc26_42 : block (columnOK false false xv26 ws radial26) 42 1 = true := by decide +kernel
theorem xc26_43 : block (columnOK false false xv26 ws radial26) 43 1 = true := by decide +kernel
theorem xc26_44 : block (columnOK false false xv26 ws radial26) 44 1 = true := by decide +kernel
theorem xc26_45 : block (columnOK false false xv26 ws radial26) 45 1 = true := by decide +kernel
theorem xc26_46 : block (columnOK false false xv26 ws radial26) 46 1 = true := by decide +kernel
theorem xc26_47 : block (columnOK false false xv26 ws radial26) 47 1 = true := by decide +kernel
theorem xc26_48 : block (columnOK false false xv26 ws radial26) 48 1 = true := by decide +kernel
theorem xc26_49 : block (columnOK false false xv26 ws radial26) 49 1 = true := by decide +kernel
theorem xc26_50 : block (columnOK false false xv26 ws radial26) 50 1 = true := by decide +kernel
theorem xc26_51 : block (columnOK false false xv26 ws radial26) 51 1 = true := by decide +kernel
theorem xc26_52 : block (columnOK false false xv26 ws radial26) 52 1 = true := by decide +kernel
theorem xc26_53 : block (columnOK false false xv26 ws radial26) 53 1 = true := by decide +kernel
theorem xc26_54 : block (columnOK false false xv26 ws radial26) 54 1 = true := by decide +kernel
theorem xc26_55 : block (columnOK false false xv26 ws radial26) 55 1 = true := by decide +kernel
theorem xc26_56 : block (columnOK false false xv26 ws radial26) 56 1 = true := by decide +kernel
theorem xc26_57 : block (columnOK false false xv26 ws radial26) 57 1 = true := by decide +kernel
theorem xc26_58 : block (columnOK false false xv26 ws radial26) 58 1 = true := by decide +kernel
theorem xc26_59 : block (columnOK false false xv26 ws radial26) 59 1 = true := by decide +kernel
theorem xc26_60 : block (columnOK false false xv26 ws radial26) 60 1 = true := by decide +kernel
theorem xc26 : every (columnOK false false xv26 ws radial26) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc26_0 xc26_1 rfl rfl) xc26_2 rfl rfl) xc26_3 rfl rfl) xc26_4 rfl rfl) xc26_5 rfl rfl) xc26_6 rfl rfl) xc26_7 rfl rfl) xc26_8 rfl rfl) xc26_9 rfl rfl) xc26_10 rfl rfl) xc26_11 rfl rfl) xc26_12 rfl rfl) xc26_13 rfl rfl) xc26_14 rfl rfl) xc26_15 rfl rfl) xc26_16 rfl rfl) xc26_17 rfl rfl) xc26_18 rfl rfl) xc26_19 rfl rfl) xc26_20 rfl rfl) xc26_21 rfl rfl) xc26_22 rfl rfl) xc26_23 rfl rfl) xc26_24 rfl rfl) xc26_25 rfl rfl) xc26_26 rfl rfl) xc26_27 rfl rfl) xc26_28 rfl rfl) xc26_29 rfl rfl) xc26_30 rfl rfl) xc26_31 rfl rfl) xc26_32 rfl rfl) xc26_33 rfl rfl) xc26_34 rfl rfl) xc26_35 rfl rfl) xc26_36 rfl rfl) xc26_37 rfl rfl) xc26_38 rfl rfl) xc26_39 rfl rfl) xc26_40 rfl rfl) xc26_41 rfl rfl) xc26_42 rfl rfl) xc26_43 rfl rfl) xc26_44 rfl rfl) xc26_45 rfl rfl) xc26_46 rfl rfl) xc26_47 rfl rfl) xc26_48 rfl rfl) xc26_49 rfl rfl) xc26_50 rfl rfl) xc26_51 rfl rfl) xc26_52 rfl rfl) xc26_53 rfl rfl) xc26_54 rfl rfl) xc26_55 rfl rfl) xc26_56 rfl rfl) xc26_57 rfl rfl) xc26_58 rfl rfl) xc26_59 rfl rfl) xc26_60 rfl rfl)
theorem xl26 : link 514 false false (evenRows (read x26)) xv26 ws radial26 = true :=
  linkFull xt26 xc26 (by decide +kernel)
