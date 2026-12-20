import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x7 : Data := xTaylor 7
theorem xr7_0 : block (radChecks 7 x7) 0 80 = true := radBlock_to_block 7 x7 0 80 (by decide +kernel)
theorem xr7_1 : block (radChecks 7 x7) 80 80 = true := radBlock_to_block 7 x7 80 80 (by decide +kernel)
theorem xr7_2 : block (radChecks 7 x7) 160 80 = true := radBlock_to_block 7 x7 160 80 (by decide +kernel)
theorem xr7_3 : block (radChecks 7 x7) 240 80 = true := radBlock_to_block 7 x7 240 80 (by decide +kernel)
theorem xr7_4 : block (radChecks 7 x7) 320 80 = true := radBlock_to_block 7 x7 320 80 (by decide +kernel)
theorem xr7_5 : block (radChecks 7 x7) 400 80 = true := radBlock_to_block 7 x7 400 80 (by decide +kernel)
theorem xr7_6 : block (radChecks 7 x7) 480 80 = true := radBlock_to_block 7 x7 480 80 (by decide +kernel)
theorem xr7_7 : block (radChecks 7 x7) 560 80 = true := radBlock_to_block 7 x7 560 80 (by decide +kernel)
theorem xr7_8 : block (radChecks 7 x7) 640 80 = true := radBlock_to_block 7 x7 640 80 (by decide +kernel)
theorem xr7_9 : block (radChecks 7 x7) 720 80 = true := radBlock_to_block 7 x7 720 80 (by decide +kernel)
theorem xr7_10 : block (radChecks 7 x7) 800 80 = true := radBlock_to_block 7 x7 800 80 (by decide +kernel)
theorem xr7_11 : block (radChecks 7 x7) 880 80 = true := radBlock_to_block 7 x7 880 80 (by decide +kernel)
theorem xr7_12 : block (radChecks 7 x7) 960 65 = true := radBlock_to_block 7 x7 960 65 (by decide +kernel)
theorem xr7 : radialOK (xcell 7) (read x7) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr7_0 xr7_1 rfl rfl) xr7_2 rfl rfl) xr7_3 rfl rfl) xr7_4 rfl rfl) xr7_5 rfl rfl) xr7_6 rfl rfl) xr7_7 rfl rfl) xr7_8 rfl rfl) xr7_9 rfl rfl) xr7_10 rfl rfl) xr7_11 rfl rfl) xr7_12 rfl rfl) (by decide +kernel)

def xv7 : PackedRows := xPacked 7
theorem xt7_0 : block (taylorOK (evenRows (read x7)) xv7) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 0 65 (by decide +kernel)
theorem xt7_1 : block (taylorOK (evenRows (read x7)) xv7) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 65 65 (by decide +kernel)
theorem xt7_2 : block (taylorOK (evenRows (read x7)) xv7) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 130 65 (by decide +kernel)
theorem xt7_3 : block (taylorOK (evenRows (read x7)) xv7) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 195 65 (by decide +kernel)
theorem xt7_4 : block (taylorOK (evenRows (read x7)) xv7) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 260 65 (by decide +kernel)
theorem xt7_5 : block (taylorOK (evenRows (read x7)) xv7) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 325 65 (by decide +kernel)
theorem xt7_6 : block (taylorOK (evenRows (read x7)) xv7) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 390 65 (by decide +kernel)
theorem xt7_7 : block (taylorOK (evenRows (read x7)) xv7) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x7 xv7 455 59 (by decide +kernel)
theorem xt7 : every (taylorOK (evenRows (read x7)) xv7) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt7_0 xt7_1 rfl rfl) xt7_2 rfl rfl) xt7_3 rfl rfl) xt7_4 rfl rfl) xt7_5 rfl rfl) xt7_6 rfl rfl) xt7_7 rfl rfl)
theorem xc7_0 : block (columnOK false false xv7 ws radial7) 0 1 = true := by decide +kernel
theorem xc7_1 : block (columnOK false false xv7 ws radial7) 1 1 = true := by decide +kernel
theorem xc7_2 : block (columnOK false false xv7 ws radial7) 2 1 = true := by decide +kernel
theorem xc7_3 : block (columnOK false false xv7 ws radial7) 3 1 = true := by decide +kernel
theorem xc7_4 : block (columnOK false false xv7 ws radial7) 4 1 = true := by decide +kernel
theorem xc7_5 : block (columnOK false false xv7 ws radial7) 5 1 = true := by decide +kernel
theorem xc7_6 : block (columnOK false false xv7 ws radial7) 6 1 = true := by decide +kernel
theorem xc7_7 : block (columnOK false false xv7 ws radial7) 7 1 = true := by decide +kernel
theorem xc7_8 : block (columnOK false false xv7 ws radial7) 8 1 = true := by decide +kernel
theorem xc7_9 : block (columnOK false false xv7 ws radial7) 9 1 = true := by decide +kernel
theorem xc7_10 : block (columnOK false false xv7 ws radial7) 10 1 = true := by decide +kernel
theorem xc7_11 : block (columnOK false false xv7 ws radial7) 11 1 = true := by decide +kernel
theorem xc7_12 : block (columnOK false false xv7 ws radial7) 12 1 = true := by decide +kernel
theorem xc7_13 : block (columnOK false false xv7 ws radial7) 13 1 = true := by decide +kernel
theorem xc7_14 : block (columnOK false false xv7 ws radial7) 14 1 = true := by decide +kernel
theorem xc7_15 : block (columnOK false false xv7 ws radial7) 15 1 = true := by decide +kernel
theorem xc7_16 : block (columnOK false false xv7 ws radial7) 16 1 = true := by decide +kernel
theorem xc7_17 : block (columnOK false false xv7 ws radial7) 17 1 = true := by decide +kernel
theorem xc7_18 : block (columnOK false false xv7 ws radial7) 18 1 = true := by decide +kernel
theorem xc7_19 : block (columnOK false false xv7 ws radial7) 19 1 = true := by decide +kernel
theorem xc7_20 : block (columnOK false false xv7 ws radial7) 20 1 = true := by decide +kernel
theorem xc7_21 : block (columnOK false false xv7 ws radial7) 21 1 = true := by decide +kernel
theorem xc7_22 : block (columnOK false false xv7 ws radial7) 22 1 = true := by decide +kernel
theorem xc7_23 : block (columnOK false false xv7 ws radial7) 23 1 = true := by decide +kernel
theorem xc7_24 : block (columnOK false false xv7 ws radial7) 24 1 = true := by decide +kernel
theorem xc7_25 : block (columnOK false false xv7 ws radial7) 25 1 = true := by decide +kernel
theorem xc7_26 : block (columnOK false false xv7 ws radial7) 26 1 = true := by decide +kernel
theorem xc7_27 : block (columnOK false false xv7 ws radial7) 27 1 = true := by decide +kernel
theorem xc7_28 : block (columnOK false false xv7 ws radial7) 28 1 = true := by decide +kernel
theorem xc7_29 : block (columnOK false false xv7 ws radial7) 29 1 = true := by decide +kernel
theorem xc7_30 : block (columnOK false false xv7 ws radial7) 30 1 = true := by decide +kernel
theorem xc7_31 : block (columnOK false false xv7 ws radial7) 31 1 = true := by decide +kernel
theorem xc7_32 : block (columnOK false false xv7 ws radial7) 32 1 = true := by decide +kernel
theorem xc7_33 : block (columnOK false false xv7 ws radial7) 33 1 = true := by decide +kernel
theorem xc7_34 : block (columnOK false false xv7 ws radial7) 34 1 = true := by decide +kernel
theorem xc7_35 : block (columnOK false false xv7 ws radial7) 35 1 = true := by decide +kernel
theorem xc7_36 : block (columnOK false false xv7 ws radial7) 36 1 = true := by decide +kernel
theorem xc7_37 : block (columnOK false false xv7 ws radial7) 37 1 = true := by decide +kernel
theorem xc7_38 : block (columnOK false false xv7 ws radial7) 38 1 = true := by decide +kernel
theorem xc7_39 : block (columnOK false false xv7 ws radial7) 39 1 = true := by decide +kernel
theorem xc7_40 : block (columnOK false false xv7 ws radial7) 40 1 = true := by decide +kernel
theorem xc7_41 : block (columnOK false false xv7 ws radial7) 41 1 = true := by decide +kernel
theorem xc7_42 : block (columnOK false false xv7 ws radial7) 42 1 = true := by decide +kernel
theorem xc7_43 : block (columnOK false false xv7 ws radial7) 43 1 = true := by decide +kernel
theorem xc7_44 : block (columnOK false false xv7 ws radial7) 44 1 = true := by decide +kernel
theorem xc7_45 : block (columnOK false false xv7 ws radial7) 45 1 = true := by decide +kernel
theorem xc7_46 : block (columnOK false false xv7 ws radial7) 46 1 = true := by decide +kernel
theorem xc7_47 : block (columnOK false false xv7 ws radial7) 47 1 = true := by decide +kernel
theorem xc7_48 : block (columnOK false false xv7 ws radial7) 48 1 = true := by decide +kernel
theorem xc7_49 : block (columnOK false false xv7 ws radial7) 49 1 = true := by decide +kernel
theorem xc7_50 : block (columnOK false false xv7 ws radial7) 50 1 = true := by decide +kernel
theorem xc7_51 : block (columnOK false false xv7 ws radial7) 51 1 = true := by decide +kernel
theorem xc7_52 : block (columnOK false false xv7 ws radial7) 52 1 = true := by decide +kernel
theorem xc7_53 : block (columnOK false false xv7 ws radial7) 53 1 = true := by decide +kernel
theorem xc7_54 : block (columnOK false false xv7 ws radial7) 54 1 = true := by decide +kernel
theorem xc7_55 : block (columnOK false false xv7 ws radial7) 55 1 = true := by decide +kernel
theorem xc7_56 : block (columnOK false false xv7 ws radial7) 56 1 = true := by decide +kernel
theorem xc7_57 : block (columnOK false false xv7 ws radial7) 57 1 = true := by decide +kernel
theorem xc7_58 : block (columnOK false false xv7 ws radial7) 58 1 = true := by decide +kernel
theorem xc7_59 : block (columnOK false false xv7 ws radial7) 59 1 = true := by decide +kernel
theorem xc7_60 : block (columnOK false false xv7 ws radial7) 60 1 = true := by decide +kernel
theorem xc7 : every (columnOK false false xv7 ws radial7) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc7_0 xc7_1 rfl rfl) xc7_2 rfl rfl) xc7_3 rfl rfl) xc7_4 rfl rfl) xc7_5 rfl rfl) xc7_6 rfl rfl) xc7_7 rfl rfl) xc7_8 rfl rfl) xc7_9 rfl rfl) xc7_10 rfl rfl) xc7_11 rfl rfl) xc7_12 rfl rfl) xc7_13 rfl rfl) xc7_14 rfl rfl) xc7_15 rfl rfl) xc7_16 rfl rfl) xc7_17 rfl rfl) xc7_18 rfl rfl) xc7_19 rfl rfl) xc7_20 rfl rfl) xc7_21 rfl rfl) xc7_22 rfl rfl) xc7_23 rfl rfl) xc7_24 rfl rfl) xc7_25 rfl rfl) xc7_26 rfl rfl) xc7_27 rfl rfl) xc7_28 rfl rfl) xc7_29 rfl rfl) xc7_30 rfl rfl) xc7_31 rfl rfl) xc7_32 rfl rfl) xc7_33 rfl rfl) xc7_34 rfl rfl) xc7_35 rfl rfl) xc7_36 rfl rfl) xc7_37 rfl rfl) xc7_38 rfl rfl) xc7_39 rfl rfl) xc7_40 rfl rfl) xc7_41 rfl rfl) xc7_42 rfl rfl) xc7_43 rfl rfl) xc7_44 rfl rfl) xc7_45 rfl rfl) xc7_46 rfl rfl) xc7_47 rfl rfl) xc7_48 rfl rfl) xc7_49 rfl rfl) xc7_50 rfl rfl) xc7_51 rfl rfl) xc7_52 rfl rfl) xc7_53 rfl rfl) xc7_54 rfl rfl) xc7_55 rfl rfl) xc7_56 rfl rfl) xc7_57 rfl rfl) xc7_58 rfl rfl) xc7_59 rfl rfl) xc7_60 rfl rfl)
theorem xl7 : link 514 false false (evenRows (read x7)) xv7 ws radial7 = true :=
  linkFull xt7 xc7 (by decide +kernel)
