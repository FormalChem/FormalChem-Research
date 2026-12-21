import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x52 : Data := xTaylor 52
theorem xr52_0 : block (radChecks 52 x52) 0 80 = true := radBlock_to_block 52 x52 0 80 (by decide +kernel)
theorem xr52_1 : block (radChecks 52 x52) 80 80 = true := radBlock_to_block 52 x52 80 80 (by decide +kernel)
theorem xr52_2 : block (radChecks 52 x52) 160 80 = true := radBlock_to_block 52 x52 160 80 (by decide +kernel)
theorem xr52_3 : block (radChecks 52 x52) 240 80 = true := radBlock_to_block 52 x52 240 80 (by decide +kernel)
theorem xr52_4 : block (radChecks 52 x52) 320 80 = true := radBlock_to_block 52 x52 320 80 (by decide +kernel)
theorem xr52_5 : block (radChecks 52 x52) 400 80 = true := radBlock_to_block 52 x52 400 80 (by decide +kernel)
theorem xr52_6 : block (radChecks 52 x52) 480 80 = true := radBlock_to_block 52 x52 480 80 (by decide +kernel)
theorem xr52_7 : block (radChecks 52 x52) 560 80 = true := radBlock_to_block 52 x52 560 80 (by decide +kernel)
theorem xr52_8 : block (radChecks 52 x52) 640 80 = true := radBlock_to_block 52 x52 640 80 (by decide +kernel)
theorem xr52_9 : block (radChecks 52 x52) 720 80 = true := radBlock_to_block 52 x52 720 80 (by decide +kernel)
theorem xr52_10 : block (radChecks 52 x52) 800 80 = true := radBlock_to_block 52 x52 800 80 (by decide +kernel)
theorem xr52_11 : block (radChecks 52 x52) 880 80 = true := radBlock_to_block 52 x52 880 80 (by decide +kernel)
theorem xr52_12 : block (radChecks 52 x52) 960 65 = true := radBlock_to_block 52 x52 960 65 (by decide +kernel)
theorem xr52 : radialOK (xcell 52) (read x52) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr52_0 xr52_1 rfl rfl) xr52_2 rfl rfl) xr52_3 rfl rfl) xr52_4 rfl rfl) xr52_5 rfl rfl) xr52_6 rfl rfl) xr52_7 rfl rfl) xr52_8 rfl rfl) xr52_9 rfl rfl) xr52_10 rfl rfl) xr52_11 rfl rfl) xr52_12 rfl rfl) (by decide +kernel)

def xv52 : PackedRows := xPacked 52
theorem xt52_0 : block (taylorOK (evenRows (read x52)) xv52) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 0 65 (by decide +kernel)
theorem xt52_1 : block (taylorOK (evenRows (read x52)) xv52) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 65 65 (by decide +kernel)
theorem xt52_2 : block (taylorOK (evenRows (read x52)) xv52) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 130 65 (by decide +kernel)
theorem xt52_3 : block (taylorOK (evenRows (read x52)) xv52) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 195 65 (by decide +kernel)
theorem xt52_4 : block (taylorOK (evenRows (read x52)) xv52) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 260 65 (by decide +kernel)
theorem xt52_5 : block (taylorOK (evenRows (read x52)) xv52) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 325 65 (by decide +kernel)
theorem xt52_6 : block (taylorOK (evenRows (read x52)) xv52) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 390 65 (by decide +kernel)
theorem xt52_7 : block (taylorOK (evenRows (read x52)) xv52) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x52 xv52 455 59 (by decide +kernel)
theorem xt52 : every (taylorOK (evenRows (read x52)) xv52) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt52_0 xt52_1 rfl rfl) xt52_2 rfl rfl) xt52_3 rfl rfl) xt52_4 rfl rfl) xt52_5 rfl rfl) xt52_6 rfl rfl) xt52_7 rfl rfl)
theorem xc52_0 : block (columnOK false false xv52 ws radial52) 0 1 = true := by decide +kernel
theorem xc52_1 : block (columnOK false false xv52 ws radial52) 1 1 = true := by decide +kernel
theorem xc52_2 : block (columnOK false false xv52 ws radial52) 2 1 = true := by decide +kernel
theorem xc52_3 : block (columnOK false false xv52 ws radial52) 3 1 = true := by decide +kernel
theorem xc52_4 : block (columnOK false false xv52 ws radial52) 4 1 = true := by decide +kernel
theorem xc52_5 : block (columnOK false false xv52 ws radial52) 5 1 = true := by decide +kernel
theorem xc52_6 : block (columnOK false false xv52 ws radial52) 6 1 = true := by decide +kernel
theorem xc52_7 : block (columnOK false false xv52 ws radial52) 7 1 = true := by decide +kernel
theorem xc52_8 : block (columnOK false false xv52 ws radial52) 8 1 = true := by decide +kernel
theorem xc52_9 : block (columnOK false false xv52 ws radial52) 9 1 = true := by decide +kernel
theorem xc52_10 : block (columnOK false false xv52 ws radial52) 10 1 = true := by decide +kernel
theorem xc52_11 : block (columnOK false false xv52 ws radial52) 11 1 = true := by decide +kernel
theorem xc52_12 : block (columnOK false false xv52 ws radial52) 12 1 = true := by decide +kernel
theorem xc52_13 : block (columnOK false false xv52 ws radial52) 13 1 = true := by decide +kernel
theorem xc52_14 : block (columnOK false false xv52 ws radial52) 14 1 = true := by decide +kernel
theorem xc52_15 : block (columnOK false false xv52 ws radial52) 15 1 = true := by decide +kernel
theorem xc52_16 : block (columnOK false false xv52 ws radial52) 16 1 = true := by decide +kernel
theorem xc52_17 : block (columnOK false false xv52 ws radial52) 17 1 = true := by decide +kernel
theorem xc52_18 : block (columnOK false false xv52 ws radial52) 18 1 = true := by decide +kernel
theorem xc52_19 : block (columnOK false false xv52 ws radial52) 19 1 = true := by decide +kernel
theorem xc52_20 : block (columnOK false false xv52 ws radial52) 20 1 = true := by decide +kernel
theorem xc52_21 : block (columnOK false false xv52 ws radial52) 21 1 = true := by decide +kernel
theorem xc52_22 : block (columnOK false false xv52 ws radial52) 22 1 = true := by decide +kernel
theorem xc52_23 : block (columnOK false false xv52 ws radial52) 23 1 = true := by decide +kernel
theorem xc52_24 : block (columnOK false false xv52 ws radial52) 24 1 = true := by decide +kernel
theorem xc52_25 : block (columnOK false false xv52 ws radial52) 25 1 = true := by decide +kernel
theorem xc52_26 : block (columnOK false false xv52 ws radial52) 26 1 = true := by decide +kernel
theorem xc52_27 : block (columnOK false false xv52 ws radial52) 27 1 = true := by decide +kernel
theorem xc52_28 : block (columnOK false false xv52 ws radial52) 28 1 = true := by decide +kernel
theorem xc52_29 : block (columnOK false false xv52 ws radial52) 29 1 = true := by decide +kernel
theorem xc52_30 : block (columnOK false false xv52 ws radial52) 30 1 = true := by decide +kernel
theorem xc52_31 : block (columnOK false false xv52 ws radial52) 31 1 = true := by decide +kernel
theorem xc52_32 : block (columnOK false false xv52 ws radial52) 32 1 = true := by decide +kernel
theorem xc52_33 : block (columnOK false false xv52 ws radial52) 33 1 = true := by decide +kernel
theorem xc52_34 : block (columnOK false false xv52 ws radial52) 34 1 = true := by decide +kernel
theorem xc52_35 : block (columnOK false false xv52 ws radial52) 35 1 = true := by decide +kernel
theorem xc52_36 : block (columnOK false false xv52 ws radial52) 36 1 = true := by decide +kernel
theorem xc52_37 : block (columnOK false false xv52 ws radial52) 37 1 = true := by decide +kernel
theorem xc52_38 : block (columnOK false false xv52 ws radial52) 38 1 = true := by decide +kernel
theorem xc52_39 : block (columnOK false false xv52 ws radial52) 39 1 = true := by decide +kernel
theorem xc52_40 : block (columnOK false false xv52 ws radial52) 40 1 = true := by decide +kernel
theorem xc52_41 : block (columnOK false false xv52 ws radial52) 41 1 = true := by decide +kernel
theorem xc52_42 : block (columnOK false false xv52 ws radial52) 42 1 = true := by decide +kernel
theorem xc52_43 : block (columnOK false false xv52 ws radial52) 43 1 = true := by decide +kernel
theorem xc52_44 : block (columnOK false false xv52 ws radial52) 44 1 = true := by decide +kernel
theorem xc52_45 : block (columnOK false false xv52 ws radial52) 45 1 = true := by decide +kernel
theorem xc52_46 : block (columnOK false false xv52 ws radial52) 46 1 = true := by decide +kernel
theorem xc52_47 : block (columnOK false false xv52 ws radial52) 47 1 = true := by decide +kernel
theorem xc52_48 : block (columnOK false false xv52 ws radial52) 48 1 = true := by decide +kernel
theorem xc52_49 : block (columnOK false false xv52 ws radial52) 49 1 = true := by decide +kernel
theorem xc52_50 : block (columnOK false false xv52 ws radial52) 50 1 = true := by decide +kernel
theorem xc52_51 : block (columnOK false false xv52 ws radial52) 51 1 = true := by decide +kernel
theorem xc52_52 : block (columnOK false false xv52 ws radial52) 52 1 = true := by decide +kernel
theorem xc52_53 : block (columnOK false false xv52 ws radial52) 53 1 = true := by decide +kernel
theorem xc52_54 : block (columnOK false false xv52 ws radial52) 54 1 = true := by decide +kernel
theorem xc52_55 : block (columnOK false false xv52 ws radial52) 55 1 = true := by decide +kernel
theorem xc52_56 : block (columnOK false false xv52 ws radial52) 56 1 = true := by decide +kernel
theorem xc52_57 : block (columnOK false false xv52 ws radial52) 57 1 = true := by decide +kernel
theorem xc52_58 : block (columnOK false false xv52 ws radial52) 58 1 = true := by decide +kernel
theorem xc52_59 : block (columnOK false false xv52 ws radial52) 59 1 = true := by decide +kernel
theorem xc52_60 : block (columnOK false false xv52 ws radial52) 60 1 = true := by decide +kernel
theorem xc52 : every (columnOK false false xv52 ws radial52) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc52_0 xc52_1 rfl rfl) xc52_2 rfl rfl) xc52_3 rfl rfl) xc52_4 rfl rfl) xc52_5 rfl rfl) xc52_6 rfl rfl) xc52_7 rfl rfl) xc52_8 rfl rfl) xc52_9 rfl rfl) xc52_10 rfl rfl) xc52_11 rfl rfl) xc52_12 rfl rfl) xc52_13 rfl rfl) xc52_14 rfl rfl) xc52_15 rfl rfl) xc52_16 rfl rfl) xc52_17 rfl rfl) xc52_18 rfl rfl) xc52_19 rfl rfl) xc52_20 rfl rfl) xc52_21 rfl rfl) xc52_22 rfl rfl) xc52_23 rfl rfl) xc52_24 rfl rfl) xc52_25 rfl rfl) xc52_26 rfl rfl) xc52_27 rfl rfl) xc52_28 rfl rfl) xc52_29 rfl rfl) xc52_30 rfl rfl) xc52_31 rfl rfl) xc52_32 rfl rfl) xc52_33 rfl rfl) xc52_34 rfl rfl) xc52_35 rfl rfl) xc52_36 rfl rfl) xc52_37 rfl rfl) xc52_38 rfl rfl) xc52_39 rfl rfl) xc52_40 rfl rfl) xc52_41 rfl rfl) xc52_42 rfl rfl) xc52_43 rfl rfl) xc52_44 rfl rfl) xc52_45 rfl rfl) xc52_46 rfl rfl) xc52_47 rfl rfl) xc52_48 rfl rfl) xc52_49 rfl rfl) xc52_50 rfl rfl) xc52_51 rfl rfl) xc52_52 rfl rfl) xc52_53 rfl rfl) xc52_54 rfl rfl) xc52_55 rfl rfl) xc52_56 rfl rfl) xc52_57 rfl rfl) xc52_58 rfl rfl) xc52_59 rfl rfl) xc52_60 rfl rfl)
theorem xl52 : link 514 false false (evenRows (read x52)) xv52 ws radial52 = true :=
  linkFull xt52 xc52 (by decide +kernel)
