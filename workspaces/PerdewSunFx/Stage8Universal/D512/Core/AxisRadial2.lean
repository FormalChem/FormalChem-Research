import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x2 : Data := xTaylor 2
theorem xr2_0 : block (radChecks 2 x2) 0 80 = true := radBlock_to_block 2 x2 0 80 (by decide +kernel)
theorem xr2_1 : block (radChecks 2 x2) 80 80 = true := radBlock_to_block 2 x2 80 80 (by decide +kernel)
theorem xr2_2 : block (radChecks 2 x2) 160 80 = true := radBlock_to_block 2 x2 160 80 (by decide +kernel)
theorem xr2_3 : block (radChecks 2 x2) 240 80 = true := radBlock_to_block 2 x2 240 80 (by decide +kernel)
theorem xr2_4 : block (radChecks 2 x2) 320 80 = true := radBlock_to_block 2 x2 320 80 (by decide +kernel)
theorem xr2_5 : block (radChecks 2 x2) 400 80 = true := radBlock_to_block 2 x2 400 80 (by decide +kernel)
theorem xr2_6 : block (radChecks 2 x2) 480 80 = true := radBlock_to_block 2 x2 480 80 (by decide +kernel)
theorem xr2_7 : block (radChecks 2 x2) 560 80 = true := radBlock_to_block 2 x2 560 80 (by decide +kernel)
theorem xr2_8 : block (radChecks 2 x2) 640 80 = true := radBlock_to_block 2 x2 640 80 (by decide +kernel)
theorem xr2_9 : block (radChecks 2 x2) 720 80 = true := radBlock_to_block 2 x2 720 80 (by decide +kernel)
theorem xr2_10 : block (radChecks 2 x2) 800 80 = true := radBlock_to_block 2 x2 800 80 (by decide +kernel)
theorem xr2_11 : block (radChecks 2 x2) 880 80 = true := radBlock_to_block 2 x2 880 80 (by decide +kernel)
theorem xr2_12 : block (radChecks 2 x2) 960 65 = true := radBlock_to_block 2 x2 960 65 (by decide +kernel)
theorem xr2 : radialOK (xcell 2) (read x2) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr2_0 xr2_1 rfl rfl) xr2_2 rfl rfl) xr2_3 rfl rfl) xr2_4 rfl rfl) xr2_5 rfl rfl) xr2_6 rfl rfl) xr2_7 rfl rfl) xr2_8 rfl rfl) xr2_9 rfl rfl) xr2_10 rfl rfl) xr2_11 rfl rfl) xr2_12 rfl rfl) (by decide +kernel)

def xv2 : PackedRows := xPacked 2
theorem xt2_0 : block (taylorOK (evenRows (read x2)) xv2) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 0 65 (by decide +kernel)
theorem xt2_1 : block (taylorOK (evenRows (read x2)) xv2) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 65 65 (by decide +kernel)
theorem xt2_2 : block (taylorOK (evenRows (read x2)) xv2) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 130 65 (by decide +kernel)
theorem xt2_3 : block (taylorOK (evenRows (read x2)) xv2) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 195 65 (by decide +kernel)
theorem xt2_4 : block (taylorOK (evenRows (read x2)) xv2) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 260 65 (by decide +kernel)
theorem xt2_5 : block (taylorOK (evenRows (read x2)) xv2) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 325 65 (by decide +kernel)
theorem xt2_6 : block (taylorOK (evenRows (read x2)) xv2) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 390 65 (by decide +kernel)
theorem xt2_7 : block (taylorOK (evenRows (read x2)) xv2) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x2 xv2 455 59 (by decide +kernel)
theorem xt2 : every (taylorOK (evenRows (read x2)) xv2) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt2_0 xt2_1 rfl rfl) xt2_2 rfl rfl) xt2_3 rfl rfl) xt2_4 rfl rfl) xt2_5 rfl rfl) xt2_6 rfl rfl) xt2_7 rfl rfl)
theorem xc2_0 : block (columnOK false false xv2 ws radial2) 0 1 = true := by decide +kernel
theorem xc2_1 : block (columnOK false false xv2 ws radial2) 1 1 = true := by decide +kernel
theorem xc2_2 : block (columnOK false false xv2 ws radial2) 2 1 = true := by decide +kernel
theorem xc2_3 : block (columnOK false false xv2 ws radial2) 3 1 = true := by decide +kernel
theorem xc2_4 : block (columnOK false false xv2 ws radial2) 4 1 = true := by decide +kernel
theorem xc2_5 : block (columnOK false false xv2 ws radial2) 5 1 = true := by decide +kernel
theorem xc2_6 : block (columnOK false false xv2 ws radial2) 6 1 = true := by decide +kernel
theorem xc2_7 : block (columnOK false false xv2 ws radial2) 7 1 = true := by decide +kernel
theorem xc2_8 : block (columnOK false false xv2 ws radial2) 8 1 = true := by decide +kernel
theorem xc2_9 : block (columnOK false false xv2 ws radial2) 9 1 = true := by decide +kernel
theorem xc2_10 : block (columnOK false false xv2 ws radial2) 10 1 = true := by decide +kernel
theorem xc2_11 : block (columnOK false false xv2 ws radial2) 11 1 = true := by decide +kernel
theorem xc2_12 : block (columnOK false false xv2 ws radial2) 12 1 = true := by decide +kernel
theorem xc2_13 : block (columnOK false false xv2 ws radial2) 13 1 = true := by decide +kernel
theorem xc2_14 : block (columnOK false false xv2 ws radial2) 14 1 = true := by decide +kernel
theorem xc2_15 : block (columnOK false false xv2 ws radial2) 15 1 = true := by decide +kernel
theorem xc2_16 : block (columnOK false false xv2 ws radial2) 16 1 = true := by decide +kernel
theorem xc2_17 : block (columnOK false false xv2 ws radial2) 17 1 = true := by decide +kernel
theorem xc2_18 : block (columnOK false false xv2 ws radial2) 18 1 = true := by decide +kernel
theorem xc2_19 : block (columnOK false false xv2 ws radial2) 19 1 = true := by decide +kernel
theorem xc2_20 : block (columnOK false false xv2 ws radial2) 20 1 = true := by decide +kernel
theorem xc2_21 : block (columnOK false false xv2 ws radial2) 21 1 = true := by decide +kernel
theorem xc2_22 : block (columnOK false false xv2 ws radial2) 22 1 = true := by decide +kernel
theorem xc2_23 : block (columnOK false false xv2 ws radial2) 23 1 = true := by decide +kernel
theorem xc2_24 : block (columnOK false false xv2 ws radial2) 24 1 = true := by decide +kernel
theorem xc2_25 : block (columnOK false false xv2 ws radial2) 25 1 = true := by decide +kernel
theorem xc2_26 : block (columnOK false false xv2 ws radial2) 26 1 = true := by decide +kernel
theorem xc2_27 : block (columnOK false false xv2 ws radial2) 27 1 = true := by decide +kernel
theorem xc2_28 : block (columnOK false false xv2 ws radial2) 28 1 = true := by decide +kernel
theorem xc2_29 : block (columnOK false false xv2 ws radial2) 29 1 = true := by decide +kernel
theorem xc2_30 : block (columnOK false false xv2 ws radial2) 30 1 = true := by decide +kernel
theorem xc2_31 : block (columnOK false false xv2 ws radial2) 31 1 = true := by decide +kernel
theorem xc2_32 : block (columnOK false false xv2 ws radial2) 32 1 = true := by decide +kernel
theorem xc2_33 : block (columnOK false false xv2 ws radial2) 33 1 = true := by decide +kernel
theorem xc2_34 : block (columnOK false false xv2 ws radial2) 34 1 = true := by decide +kernel
theorem xc2_35 : block (columnOK false false xv2 ws radial2) 35 1 = true := by decide +kernel
theorem xc2_36 : block (columnOK false false xv2 ws radial2) 36 1 = true := by decide +kernel
theorem xc2_37 : block (columnOK false false xv2 ws radial2) 37 1 = true := by decide +kernel
theorem xc2_38 : block (columnOK false false xv2 ws radial2) 38 1 = true := by decide +kernel
theorem xc2_39 : block (columnOK false false xv2 ws radial2) 39 1 = true := by decide +kernel
theorem xc2_40 : block (columnOK false false xv2 ws radial2) 40 1 = true := by decide +kernel
theorem xc2_41 : block (columnOK false false xv2 ws radial2) 41 1 = true := by decide +kernel
theorem xc2_42 : block (columnOK false false xv2 ws radial2) 42 1 = true := by decide +kernel
theorem xc2_43 : block (columnOK false false xv2 ws radial2) 43 1 = true := by decide +kernel
theorem xc2_44 : block (columnOK false false xv2 ws radial2) 44 1 = true := by decide +kernel
theorem xc2_45 : block (columnOK false false xv2 ws radial2) 45 1 = true := by decide +kernel
theorem xc2_46 : block (columnOK false false xv2 ws radial2) 46 1 = true := by decide +kernel
theorem xc2_47 : block (columnOK false false xv2 ws radial2) 47 1 = true := by decide +kernel
theorem xc2_48 : block (columnOK false false xv2 ws radial2) 48 1 = true := by decide +kernel
theorem xc2_49 : block (columnOK false false xv2 ws radial2) 49 1 = true := by decide +kernel
theorem xc2_50 : block (columnOK false false xv2 ws radial2) 50 1 = true := by decide +kernel
theorem xc2_51 : block (columnOK false false xv2 ws radial2) 51 1 = true := by decide +kernel
theorem xc2_52 : block (columnOK false false xv2 ws radial2) 52 1 = true := by decide +kernel
theorem xc2_53 : block (columnOK false false xv2 ws radial2) 53 1 = true := by decide +kernel
theorem xc2_54 : block (columnOK false false xv2 ws radial2) 54 1 = true := by decide +kernel
theorem xc2_55 : block (columnOK false false xv2 ws radial2) 55 1 = true := by decide +kernel
theorem xc2_56 : block (columnOK false false xv2 ws radial2) 56 1 = true := by decide +kernel
theorem xc2_57 : block (columnOK false false xv2 ws radial2) 57 1 = true := by decide +kernel
theorem xc2_58 : block (columnOK false false xv2 ws radial2) 58 1 = true := by decide +kernel
theorem xc2_59 : block (columnOK false false xv2 ws radial2) 59 1 = true := by decide +kernel
theorem xc2_60 : block (columnOK false false xv2 ws radial2) 60 1 = true := by decide +kernel
theorem xc2 : every (columnOK false false xv2 ws radial2) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc2_0 xc2_1 rfl rfl) xc2_2 rfl rfl) xc2_3 rfl rfl) xc2_4 rfl rfl) xc2_5 rfl rfl) xc2_6 rfl rfl) xc2_7 rfl rfl) xc2_8 rfl rfl) xc2_9 rfl rfl) xc2_10 rfl rfl) xc2_11 rfl rfl) xc2_12 rfl rfl) xc2_13 rfl rfl) xc2_14 rfl rfl) xc2_15 rfl rfl) xc2_16 rfl rfl) xc2_17 rfl rfl) xc2_18 rfl rfl) xc2_19 rfl rfl) xc2_20 rfl rfl) xc2_21 rfl rfl) xc2_22 rfl rfl) xc2_23 rfl rfl) xc2_24 rfl rfl) xc2_25 rfl rfl) xc2_26 rfl rfl) xc2_27 rfl rfl) xc2_28 rfl rfl) xc2_29 rfl rfl) xc2_30 rfl rfl) xc2_31 rfl rfl) xc2_32 rfl rfl) xc2_33 rfl rfl) xc2_34 rfl rfl) xc2_35 rfl rfl) xc2_36 rfl rfl) xc2_37 rfl rfl) xc2_38 rfl rfl) xc2_39 rfl rfl) xc2_40 rfl rfl) xc2_41 rfl rfl) xc2_42 rfl rfl) xc2_43 rfl rfl) xc2_44 rfl rfl) xc2_45 rfl rfl) xc2_46 rfl rfl) xc2_47 rfl rfl) xc2_48 rfl rfl) xc2_49 rfl rfl) xc2_50 rfl rfl) xc2_51 rfl rfl) xc2_52 rfl rfl) xc2_53 rfl rfl) xc2_54 rfl rfl) xc2_55 rfl rfl) xc2_56 rfl rfl) xc2_57 rfl rfl) xc2_58 rfl rfl) xc2_59 rfl rfl) xc2_60 rfl rfl)
theorem xl2 : link 514 false false (evenRows (read x2)) xv2 ws radial2 = true :=
  linkFull xt2 xc2 (by decide +kernel)
