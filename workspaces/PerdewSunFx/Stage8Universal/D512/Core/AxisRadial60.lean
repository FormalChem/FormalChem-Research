import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x60 : Data := xTaylor 60
theorem xr60_0 : block (radChecks 60 x60) 0 80 = true := radBlock_to_block 60 x60 0 80 (by decide +kernel)
theorem xr60_1 : block (radChecks 60 x60) 80 80 = true := radBlock_to_block 60 x60 80 80 (by decide +kernel)
theorem xr60_2 : block (radChecks 60 x60) 160 80 = true := radBlock_to_block 60 x60 160 80 (by decide +kernel)
theorem xr60_3 : block (radChecks 60 x60) 240 80 = true := radBlock_to_block 60 x60 240 80 (by decide +kernel)
theorem xr60_4 : block (radChecks 60 x60) 320 80 = true := radBlock_to_block 60 x60 320 80 (by decide +kernel)
theorem xr60_5 : block (radChecks 60 x60) 400 80 = true := radBlock_to_block 60 x60 400 80 (by decide +kernel)
theorem xr60_6 : block (radChecks 60 x60) 480 80 = true := radBlock_to_block 60 x60 480 80 (by decide +kernel)
theorem xr60_7 : block (radChecks 60 x60) 560 80 = true := radBlock_to_block 60 x60 560 80 (by decide +kernel)
theorem xr60_8 : block (radChecks 60 x60) 640 80 = true := radBlock_to_block 60 x60 640 80 (by decide +kernel)
theorem xr60_9 : block (radChecks 60 x60) 720 80 = true := radBlock_to_block 60 x60 720 80 (by decide +kernel)
theorem xr60_10 : block (radChecks 60 x60) 800 80 = true := radBlock_to_block 60 x60 800 80 (by decide +kernel)
theorem xr60_11 : block (radChecks 60 x60) 880 80 = true := radBlock_to_block 60 x60 880 80 (by decide +kernel)
theorem xr60_12 : block (radChecks 60 x60) 960 65 = true := radBlock_to_block 60 x60 960 65 (by decide +kernel)
theorem xr60 : radialOK (xcell 60) (read x60) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr60_0 xr60_1 rfl rfl) xr60_2 rfl rfl) xr60_3 rfl rfl) xr60_4 rfl rfl) xr60_5 rfl rfl) xr60_6 rfl rfl) xr60_7 rfl rfl) xr60_8 rfl rfl) xr60_9 rfl rfl) xr60_10 rfl rfl) xr60_11 rfl rfl) xr60_12 rfl rfl) (by decide +kernel)

def xv60 : PackedRows := xPacked 60
theorem xt60_0 : block (taylorOK (evenRows (read x60)) xv60) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 0 65 (by decide +kernel)
theorem xt60_1 : block (taylorOK (evenRows (read x60)) xv60) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 65 65 (by decide +kernel)
theorem xt60_2 : block (taylorOK (evenRows (read x60)) xv60) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 130 65 (by decide +kernel)
theorem xt60_3 : block (taylorOK (evenRows (read x60)) xv60) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 195 65 (by decide +kernel)
theorem xt60_4 : block (taylorOK (evenRows (read x60)) xv60) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 260 65 (by decide +kernel)
theorem xt60_5 : block (taylorOK (evenRows (read x60)) xv60) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 325 65 (by decide +kernel)
theorem xt60_6 : block (taylorOK (evenRows (read x60)) xv60) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 390 65 (by decide +kernel)
theorem xt60_7 : block (taylorOK (evenRows (read x60)) xv60) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x60 xv60 455 59 (by decide +kernel)
theorem xt60 : every (taylorOK (evenRows (read x60)) xv60) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt60_0 xt60_1 rfl rfl) xt60_2 rfl rfl) xt60_3 rfl rfl) xt60_4 rfl rfl) xt60_5 rfl rfl) xt60_6 rfl rfl) xt60_7 rfl rfl)
theorem xc60_0 : block (columnOK false false xv60 ws radial60) 0 1 = true := by decide +kernel
theorem xc60_1 : block (columnOK false false xv60 ws radial60) 1 1 = true := by decide +kernel
theorem xc60_2 : block (columnOK false false xv60 ws radial60) 2 1 = true := by decide +kernel
theorem xc60_3 : block (columnOK false false xv60 ws radial60) 3 1 = true := by decide +kernel
theorem xc60_4 : block (columnOK false false xv60 ws radial60) 4 1 = true := by decide +kernel
theorem xc60_5 : block (columnOK false false xv60 ws radial60) 5 1 = true := by decide +kernel
theorem xc60_6 : block (columnOK false false xv60 ws radial60) 6 1 = true := by decide +kernel
theorem xc60_7 : block (columnOK false false xv60 ws radial60) 7 1 = true := by decide +kernel
theorem xc60_8 : block (columnOK false false xv60 ws radial60) 8 1 = true := by decide +kernel
theorem xc60_9 : block (columnOK false false xv60 ws radial60) 9 1 = true := by decide +kernel
theorem xc60_10 : block (columnOK false false xv60 ws radial60) 10 1 = true := by decide +kernel
theorem xc60_11 : block (columnOK false false xv60 ws radial60) 11 1 = true := by decide +kernel
theorem xc60_12 : block (columnOK false false xv60 ws radial60) 12 1 = true := by decide +kernel
theorem xc60_13 : block (columnOK false false xv60 ws radial60) 13 1 = true := by decide +kernel
theorem xc60_14 : block (columnOK false false xv60 ws radial60) 14 1 = true := by decide +kernel
theorem xc60_15 : block (columnOK false false xv60 ws radial60) 15 1 = true := by decide +kernel
theorem xc60_16 : block (columnOK false false xv60 ws radial60) 16 1 = true := by decide +kernel
theorem xc60_17 : block (columnOK false false xv60 ws radial60) 17 1 = true := by decide +kernel
theorem xc60_18 : block (columnOK false false xv60 ws radial60) 18 1 = true := by decide +kernel
theorem xc60_19 : block (columnOK false false xv60 ws radial60) 19 1 = true := by decide +kernel
theorem xc60_20 : block (columnOK false false xv60 ws radial60) 20 1 = true := by decide +kernel
theorem xc60_21 : block (columnOK false false xv60 ws radial60) 21 1 = true := by decide +kernel
theorem xc60_22 : block (columnOK false false xv60 ws radial60) 22 1 = true := by decide +kernel
theorem xc60_23 : block (columnOK false false xv60 ws radial60) 23 1 = true := by decide +kernel
theorem xc60_24 : block (columnOK false false xv60 ws radial60) 24 1 = true := by decide +kernel
theorem xc60_25 : block (columnOK false false xv60 ws radial60) 25 1 = true := by decide +kernel
theorem xc60_26 : block (columnOK false false xv60 ws radial60) 26 1 = true := by decide +kernel
theorem xc60_27 : block (columnOK false false xv60 ws radial60) 27 1 = true := by decide +kernel
theorem xc60_28 : block (columnOK false false xv60 ws radial60) 28 1 = true := by decide +kernel
theorem xc60_29 : block (columnOK false false xv60 ws radial60) 29 1 = true := by decide +kernel
theorem xc60_30 : block (columnOK false false xv60 ws radial60) 30 1 = true := by decide +kernel
theorem xc60_31 : block (columnOK false false xv60 ws radial60) 31 1 = true := by decide +kernel
theorem xc60_32 : block (columnOK false false xv60 ws radial60) 32 1 = true := by decide +kernel
theorem xc60_33 : block (columnOK false false xv60 ws radial60) 33 1 = true := by decide +kernel
theorem xc60_34 : block (columnOK false false xv60 ws radial60) 34 1 = true := by decide +kernel
theorem xc60_35 : block (columnOK false false xv60 ws radial60) 35 1 = true := by decide +kernel
theorem xc60_36 : block (columnOK false false xv60 ws radial60) 36 1 = true := by decide +kernel
theorem xc60_37 : block (columnOK false false xv60 ws radial60) 37 1 = true := by decide +kernel
theorem xc60_38 : block (columnOK false false xv60 ws radial60) 38 1 = true := by decide +kernel
theorem xc60_39 : block (columnOK false false xv60 ws radial60) 39 1 = true := by decide +kernel
theorem xc60_40 : block (columnOK false false xv60 ws radial60) 40 1 = true := by decide +kernel
theorem xc60_41 : block (columnOK false false xv60 ws radial60) 41 1 = true := by decide +kernel
theorem xc60_42 : block (columnOK false false xv60 ws radial60) 42 1 = true := by decide +kernel
theorem xc60_43 : block (columnOK false false xv60 ws radial60) 43 1 = true := by decide +kernel
theorem xc60_44 : block (columnOK false false xv60 ws radial60) 44 1 = true := by decide +kernel
theorem xc60_45 : block (columnOK false false xv60 ws radial60) 45 1 = true := by decide +kernel
theorem xc60_46 : block (columnOK false false xv60 ws radial60) 46 1 = true := by decide +kernel
theorem xc60_47 : block (columnOK false false xv60 ws radial60) 47 1 = true := by decide +kernel
theorem xc60_48 : block (columnOK false false xv60 ws radial60) 48 1 = true := by decide +kernel
theorem xc60_49 : block (columnOK false false xv60 ws radial60) 49 1 = true := by decide +kernel
theorem xc60_50 : block (columnOK false false xv60 ws radial60) 50 1 = true := by decide +kernel
theorem xc60_51 : block (columnOK false false xv60 ws radial60) 51 1 = true := by decide +kernel
theorem xc60_52 : block (columnOK false false xv60 ws radial60) 52 1 = true := by decide +kernel
theorem xc60_53 : block (columnOK false false xv60 ws radial60) 53 1 = true := by decide +kernel
theorem xc60_54 : block (columnOK false false xv60 ws radial60) 54 1 = true := by decide +kernel
theorem xc60_55 : block (columnOK false false xv60 ws radial60) 55 1 = true := by decide +kernel
theorem xc60_56 : block (columnOK false false xv60 ws radial60) 56 1 = true := by decide +kernel
theorem xc60_57 : block (columnOK false false xv60 ws radial60) 57 1 = true := by decide +kernel
theorem xc60_58 : block (columnOK false false xv60 ws radial60) 58 1 = true := by decide +kernel
theorem xc60_59 : block (columnOK false false xv60 ws radial60) 59 1 = true := by decide +kernel
theorem xc60_60 : block (columnOK false false xv60 ws radial60) 60 1 = true := by decide +kernel
theorem xc60 : every (columnOK false false xv60 ws radial60) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc60_0 xc60_1 rfl rfl) xc60_2 rfl rfl) xc60_3 rfl rfl) xc60_4 rfl rfl) xc60_5 rfl rfl) xc60_6 rfl rfl) xc60_7 rfl rfl) xc60_8 rfl rfl) xc60_9 rfl rfl) xc60_10 rfl rfl) xc60_11 rfl rfl) xc60_12 rfl rfl) xc60_13 rfl rfl) xc60_14 rfl rfl) xc60_15 rfl rfl) xc60_16 rfl rfl) xc60_17 rfl rfl) xc60_18 rfl rfl) xc60_19 rfl rfl) xc60_20 rfl rfl) xc60_21 rfl rfl) xc60_22 rfl rfl) xc60_23 rfl rfl) xc60_24 rfl rfl) xc60_25 rfl rfl) xc60_26 rfl rfl) xc60_27 rfl rfl) xc60_28 rfl rfl) xc60_29 rfl rfl) xc60_30 rfl rfl) xc60_31 rfl rfl) xc60_32 rfl rfl) xc60_33 rfl rfl) xc60_34 rfl rfl) xc60_35 rfl rfl) xc60_36 rfl rfl) xc60_37 rfl rfl) xc60_38 rfl rfl) xc60_39 rfl rfl) xc60_40 rfl rfl) xc60_41 rfl rfl) xc60_42 rfl rfl) xc60_43 rfl rfl) xc60_44 rfl rfl) xc60_45 rfl rfl) xc60_46 rfl rfl) xc60_47 rfl rfl) xc60_48 rfl rfl) xc60_49 rfl rfl) xc60_50 rfl rfl) xc60_51 rfl rfl) xc60_52 rfl rfl) xc60_53 rfl rfl) xc60_54 rfl rfl) xc60_55 rfl rfl) xc60_56 rfl rfl) xc60_57 rfl rfl) xc60_58 rfl rfl) xc60_59 rfl rfl) xc60_60 rfl rfl)
theorem xl60 : link 514 false false (evenRows (read x60)) xv60 ws radial60 = true :=
  linkFull xt60 xc60 (by decide +kernel)
