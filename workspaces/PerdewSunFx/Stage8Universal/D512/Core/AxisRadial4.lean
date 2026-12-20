import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x4 : Data := xTaylor 4
theorem xr4_0 : block (radChecks 4 x4) 0 80 = true := radBlock_to_block 4 x4 0 80 (by decide +kernel)
theorem xr4_1 : block (radChecks 4 x4) 80 80 = true := radBlock_to_block 4 x4 80 80 (by decide +kernel)
theorem xr4_2 : block (radChecks 4 x4) 160 80 = true := radBlock_to_block 4 x4 160 80 (by decide +kernel)
theorem xr4_3 : block (radChecks 4 x4) 240 80 = true := radBlock_to_block 4 x4 240 80 (by decide +kernel)
theorem xr4_4 : block (radChecks 4 x4) 320 80 = true := radBlock_to_block 4 x4 320 80 (by decide +kernel)
theorem xr4_5 : block (radChecks 4 x4) 400 80 = true := radBlock_to_block 4 x4 400 80 (by decide +kernel)
theorem xr4_6 : block (radChecks 4 x4) 480 80 = true := radBlock_to_block 4 x4 480 80 (by decide +kernel)
theorem xr4_7 : block (radChecks 4 x4) 560 80 = true := radBlock_to_block 4 x4 560 80 (by decide +kernel)
theorem xr4_8 : block (radChecks 4 x4) 640 80 = true := radBlock_to_block 4 x4 640 80 (by decide +kernel)
theorem xr4_9 : block (radChecks 4 x4) 720 80 = true := radBlock_to_block 4 x4 720 80 (by decide +kernel)
theorem xr4_10 : block (radChecks 4 x4) 800 80 = true := radBlock_to_block 4 x4 800 80 (by decide +kernel)
theorem xr4_11 : block (radChecks 4 x4) 880 80 = true := radBlock_to_block 4 x4 880 80 (by decide +kernel)
theorem xr4_12 : block (radChecks 4 x4) 960 65 = true := radBlock_to_block 4 x4 960 65 (by decide +kernel)
theorem xr4 : radialOK (xcell 4) (read x4) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr4_0 xr4_1 rfl rfl) xr4_2 rfl rfl) xr4_3 rfl rfl) xr4_4 rfl rfl) xr4_5 rfl rfl) xr4_6 rfl rfl) xr4_7 rfl rfl) xr4_8 rfl rfl) xr4_9 rfl rfl) xr4_10 rfl rfl) xr4_11 rfl rfl) xr4_12 rfl rfl) (by decide +kernel)

def xv4 : PackedRows := xPacked 4
theorem xt4_0 : block (taylorOK (evenRows (read x4)) xv4) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 0 65 (by decide +kernel)
theorem xt4_1 : block (taylorOK (evenRows (read x4)) xv4) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 65 65 (by decide +kernel)
theorem xt4_2 : block (taylorOK (evenRows (read x4)) xv4) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 130 65 (by decide +kernel)
theorem xt4_3 : block (taylorOK (evenRows (read x4)) xv4) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 195 65 (by decide +kernel)
theorem xt4_4 : block (taylorOK (evenRows (read x4)) xv4) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 260 65 (by decide +kernel)
theorem xt4_5 : block (taylorOK (evenRows (read x4)) xv4) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 325 65 (by decide +kernel)
theorem xt4_6 : block (taylorOK (evenRows (read x4)) xv4) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 390 65 (by decide +kernel)
theorem xt4_7 : block (taylorOK (evenRows (read x4)) xv4) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x4 xv4 455 59 (by decide +kernel)
theorem xt4 : every (taylorOK (evenRows (read x4)) xv4) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt4_0 xt4_1 rfl rfl) xt4_2 rfl rfl) xt4_3 rfl rfl) xt4_4 rfl rfl) xt4_5 rfl rfl) xt4_6 rfl rfl) xt4_7 rfl rfl)
theorem xc4_0 : block (columnOK false false xv4 ws radial4) 0 1 = true := by decide +kernel
theorem xc4_1 : block (columnOK false false xv4 ws radial4) 1 1 = true := by decide +kernel
theorem xc4_2 : block (columnOK false false xv4 ws radial4) 2 1 = true := by decide +kernel
theorem xc4_3 : block (columnOK false false xv4 ws radial4) 3 1 = true := by decide +kernel
theorem xc4_4 : block (columnOK false false xv4 ws radial4) 4 1 = true := by decide +kernel
theorem xc4_5 : block (columnOK false false xv4 ws radial4) 5 1 = true := by decide +kernel
theorem xc4_6 : block (columnOK false false xv4 ws radial4) 6 1 = true := by decide +kernel
theorem xc4_7 : block (columnOK false false xv4 ws radial4) 7 1 = true := by decide +kernel
theorem xc4_8 : block (columnOK false false xv4 ws radial4) 8 1 = true := by decide +kernel
theorem xc4_9 : block (columnOK false false xv4 ws radial4) 9 1 = true := by decide +kernel
theorem xc4_10 : block (columnOK false false xv4 ws radial4) 10 1 = true := by decide +kernel
theorem xc4_11 : block (columnOK false false xv4 ws radial4) 11 1 = true := by decide +kernel
theorem xc4_12 : block (columnOK false false xv4 ws radial4) 12 1 = true := by decide +kernel
theorem xc4_13 : block (columnOK false false xv4 ws radial4) 13 1 = true := by decide +kernel
theorem xc4_14 : block (columnOK false false xv4 ws radial4) 14 1 = true := by decide +kernel
theorem xc4_15 : block (columnOK false false xv4 ws radial4) 15 1 = true := by decide +kernel
theorem xc4_16 : block (columnOK false false xv4 ws radial4) 16 1 = true := by decide +kernel
theorem xc4_17 : block (columnOK false false xv4 ws radial4) 17 1 = true := by decide +kernel
theorem xc4_18 : block (columnOK false false xv4 ws radial4) 18 1 = true := by decide +kernel
theorem xc4_19 : block (columnOK false false xv4 ws radial4) 19 1 = true := by decide +kernel
theorem xc4_20 : block (columnOK false false xv4 ws radial4) 20 1 = true := by decide +kernel
theorem xc4_21 : block (columnOK false false xv4 ws radial4) 21 1 = true := by decide +kernel
theorem xc4_22 : block (columnOK false false xv4 ws radial4) 22 1 = true := by decide +kernel
theorem xc4_23 : block (columnOK false false xv4 ws radial4) 23 1 = true := by decide +kernel
theorem xc4_24 : block (columnOK false false xv4 ws radial4) 24 1 = true := by decide +kernel
theorem xc4_25 : block (columnOK false false xv4 ws radial4) 25 1 = true := by decide +kernel
theorem xc4_26 : block (columnOK false false xv4 ws radial4) 26 1 = true := by decide +kernel
theorem xc4_27 : block (columnOK false false xv4 ws radial4) 27 1 = true := by decide +kernel
theorem xc4_28 : block (columnOK false false xv4 ws radial4) 28 1 = true := by decide +kernel
theorem xc4_29 : block (columnOK false false xv4 ws radial4) 29 1 = true := by decide +kernel
theorem xc4_30 : block (columnOK false false xv4 ws radial4) 30 1 = true := by decide +kernel
theorem xc4_31 : block (columnOK false false xv4 ws radial4) 31 1 = true := by decide +kernel
theorem xc4_32 : block (columnOK false false xv4 ws radial4) 32 1 = true := by decide +kernel
theorem xc4_33 : block (columnOK false false xv4 ws radial4) 33 1 = true := by decide +kernel
theorem xc4_34 : block (columnOK false false xv4 ws radial4) 34 1 = true := by decide +kernel
theorem xc4_35 : block (columnOK false false xv4 ws radial4) 35 1 = true := by decide +kernel
theorem xc4_36 : block (columnOK false false xv4 ws radial4) 36 1 = true := by decide +kernel
theorem xc4_37 : block (columnOK false false xv4 ws radial4) 37 1 = true := by decide +kernel
theorem xc4_38 : block (columnOK false false xv4 ws radial4) 38 1 = true := by decide +kernel
theorem xc4_39 : block (columnOK false false xv4 ws radial4) 39 1 = true := by decide +kernel
theorem xc4_40 : block (columnOK false false xv4 ws radial4) 40 1 = true := by decide +kernel
theorem xc4_41 : block (columnOK false false xv4 ws radial4) 41 1 = true := by decide +kernel
theorem xc4_42 : block (columnOK false false xv4 ws radial4) 42 1 = true := by decide +kernel
theorem xc4_43 : block (columnOK false false xv4 ws radial4) 43 1 = true := by decide +kernel
theorem xc4_44 : block (columnOK false false xv4 ws radial4) 44 1 = true := by decide +kernel
theorem xc4_45 : block (columnOK false false xv4 ws radial4) 45 1 = true := by decide +kernel
theorem xc4_46 : block (columnOK false false xv4 ws radial4) 46 1 = true := by decide +kernel
theorem xc4_47 : block (columnOK false false xv4 ws radial4) 47 1 = true := by decide +kernel
theorem xc4_48 : block (columnOK false false xv4 ws radial4) 48 1 = true := by decide +kernel
theorem xc4_49 : block (columnOK false false xv4 ws radial4) 49 1 = true := by decide +kernel
theorem xc4_50 : block (columnOK false false xv4 ws radial4) 50 1 = true := by decide +kernel
theorem xc4_51 : block (columnOK false false xv4 ws radial4) 51 1 = true := by decide +kernel
theorem xc4_52 : block (columnOK false false xv4 ws radial4) 52 1 = true := by decide +kernel
theorem xc4_53 : block (columnOK false false xv4 ws radial4) 53 1 = true := by decide +kernel
theorem xc4_54 : block (columnOK false false xv4 ws radial4) 54 1 = true := by decide +kernel
theorem xc4_55 : block (columnOK false false xv4 ws radial4) 55 1 = true := by decide +kernel
theorem xc4_56 : block (columnOK false false xv4 ws radial4) 56 1 = true := by decide +kernel
theorem xc4_57 : block (columnOK false false xv4 ws radial4) 57 1 = true := by decide +kernel
theorem xc4_58 : block (columnOK false false xv4 ws radial4) 58 1 = true := by decide +kernel
theorem xc4_59 : block (columnOK false false xv4 ws radial4) 59 1 = true := by decide +kernel
theorem xc4_60 : block (columnOK false false xv4 ws radial4) 60 1 = true := by decide +kernel
theorem xc4 : every (columnOK false false xv4 ws radial4) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc4_0 xc4_1 rfl rfl) xc4_2 rfl rfl) xc4_3 rfl rfl) xc4_4 rfl rfl) xc4_5 rfl rfl) xc4_6 rfl rfl) xc4_7 rfl rfl) xc4_8 rfl rfl) xc4_9 rfl rfl) xc4_10 rfl rfl) xc4_11 rfl rfl) xc4_12 rfl rfl) xc4_13 rfl rfl) xc4_14 rfl rfl) xc4_15 rfl rfl) xc4_16 rfl rfl) xc4_17 rfl rfl) xc4_18 rfl rfl) xc4_19 rfl rfl) xc4_20 rfl rfl) xc4_21 rfl rfl) xc4_22 rfl rfl) xc4_23 rfl rfl) xc4_24 rfl rfl) xc4_25 rfl rfl) xc4_26 rfl rfl) xc4_27 rfl rfl) xc4_28 rfl rfl) xc4_29 rfl rfl) xc4_30 rfl rfl) xc4_31 rfl rfl) xc4_32 rfl rfl) xc4_33 rfl rfl) xc4_34 rfl rfl) xc4_35 rfl rfl) xc4_36 rfl rfl) xc4_37 rfl rfl) xc4_38 rfl rfl) xc4_39 rfl rfl) xc4_40 rfl rfl) xc4_41 rfl rfl) xc4_42 rfl rfl) xc4_43 rfl rfl) xc4_44 rfl rfl) xc4_45 rfl rfl) xc4_46 rfl rfl) xc4_47 rfl rfl) xc4_48 rfl rfl) xc4_49 rfl rfl) xc4_50 rfl rfl) xc4_51 rfl rfl) xc4_52 rfl rfl) xc4_53 rfl rfl) xc4_54 rfl rfl) xc4_55 rfl rfl) xc4_56 rfl rfl) xc4_57 rfl rfl) xc4_58 rfl rfl) xc4_59 rfl rfl) xc4_60 rfl rfl)
theorem xl4 : link 514 false false (evenRows (read x4)) xv4 ws radial4 = true :=
  linkFull xt4 xc4 (by decide +kernel)
