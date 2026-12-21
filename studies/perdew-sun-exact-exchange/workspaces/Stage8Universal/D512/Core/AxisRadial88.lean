import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x88 : Data := xTaylor 88
theorem xr88_0 : block (radChecks 88 x88) 0 80 = true := radBlock_to_block 88 x88 0 80 (by decide +kernel)
theorem xr88_1 : block (radChecks 88 x88) 80 80 = true := radBlock_to_block 88 x88 80 80 (by decide +kernel)
theorem xr88_2 : block (radChecks 88 x88) 160 80 = true := radBlock_to_block 88 x88 160 80 (by decide +kernel)
theorem xr88_3 : block (radChecks 88 x88) 240 80 = true := radBlock_to_block 88 x88 240 80 (by decide +kernel)
theorem xr88_4 : block (radChecks 88 x88) 320 80 = true := radBlock_to_block 88 x88 320 80 (by decide +kernel)
theorem xr88_5 : block (radChecks 88 x88) 400 80 = true := radBlock_to_block 88 x88 400 80 (by decide +kernel)
theorem xr88_6 : block (radChecks 88 x88) 480 80 = true := radBlock_to_block 88 x88 480 80 (by decide +kernel)
theorem xr88_7 : block (radChecks 88 x88) 560 80 = true := radBlock_to_block 88 x88 560 80 (by decide +kernel)
theorem xr88_8 : block (radChecks 88 x88) 640 80 = true := radBlock_to_block 88 x88 640 80 (by decide +kernel)
theorem xr88_9 : block (radChecks 88 x88) 720 80 = true := radBlock_to_block 88 x88 720 80 (by decide +kernel)
theorem xr88_10 : block (radChecks 88 x88) 800 80 = true := radBlock_to_block 88 x88 800 80 (by decide +kernel)
theorem xr88_11 : block (radChecks 88 x88) 880 80 = true := radBlock_to_block 88 x88 880 80 (by decide +kernel)
theorem xr88_12 : block (radChecks 88 x88) 960 65 = true := radBlock_to_block 88 x88 960 65 (by decide +kernel)
theorem xr88 : radialOK (xcell 88) (read x88) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr88_0 xr88_1 rfl rfl) xr88_2 rfl rfl) xr88_3 rfl rfl) xr88_4 rfl rfl) xr88_5 rfl rfl) xr88_6 rfl rfl) xr88_7 rfl rfl) xr88_8 rfl rfl) xr88_9 rfl rfl) xr88_10 rfl rfl) xr88_11 rfl rfl) xr88_12 rfl rfl) (by decide +kernel)

def xv88 : PackedRows := xPacked 88
theorem xt88_0 : block (taylorOK (evenRows (read x88)) xv88) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 0 65 (by decide +kernel)
theorem xt88_1 : block (taylorOK (evenRows (read x88)) xv88) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 65 65 (by decide +kernel)
theorem xt88_2 : block (taylorOK (evenRows (read x88)) xv88) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 130 65 (by decide +kernel)
theorem xt88_3 : block (taylorOK (evenRows (read x88)) xv88) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 195 65 (by decide +kernel)
theorem xt88_4 : block (taylorOK (evenRows (read x88)) xv88) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 260 65 (by decide +kernel)
theorem xt88_5 : block (taylorOK (evenRows (read x88)) xv88) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 325 65 (by decide +kernel)
theorem xt88_6 : block (taylorOK (evenRows (read x88)) xv88) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 390 65 (by decide +kernel)
theorem xt88_7 : block (taylorOK (evenRows (read x88)) xv88) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x88 xv88 455 59 (by decide +kernel)
theorem xt88 : every (taylorOK (evenRows (read x88)) xv88) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt88_0 xt88_1 rfl rfl) xt88_2 rfl rfl) xt88_3 rfl rfl) xt88_4 rfl rfl) xt88_5 rfl rfl) xt88_6 rfl rfl) xt88_7 rfl rfl)
theorem xc88_0 : block (columnOK false false xv88 ws radial88) 0 1 = true := by decide +kernel
theorem xc88_1 : block (columnOK false false xv88 ws radial88) 1 1 = true := by decide +kernel
theorem xc88_2 : block (columnOK false false xv88 ws radial88) 2 1 = true := by decide +kernel
theorem xc88_3 : block (columnOK false false xv88 ws radial88) 3 1 = true := by decide +kernel
theorem xc88_4 : block (columnOK false false xv88 ws radial88) 4 1 = true := by decide +kernel
theorem xc88_5 : block (columnOK false false xv88 ws radial88) 5 1 = true := by decide +kernel
theorem xc88_6 : block (columnOK false false xv88 ws radial88) 6 1 = true := by decide +kernel
theorem xc88_7 : block (columnOK false false xv88 ws radial88) 7 1 = true := by decide +kernel
theorem xc88_8 : block (columnOK false false xv88 ws radial88) 8 1 = true := by decide +kernel
theorem xc88_9 : block (columnOK false false xv88 ws radial88) 9 1 = true := by decide +kernel
theorem xc88_10 : block (columnOK false false xv88 ws radial88) 10 1 = true := by decide +kernel
theorem xc88_11 : block (columnOK false false xv88 ws radial88) 11 1 = true := by decide +kernel
theorem xc88_12 : block (columnOK false false xv88 ws radial88) 12 1 = true := by decide +kernel
theorem xc88_13 : block (columnOK false false xv88 ws radial88) 13 1 = true := by decide +kernel
theorem xc88_14 : block (columnOK false false xv88 ws radial88) 14 1 = true := by decide +kernel
theorem xc88_15 : block (columnOK false false xv88 ws radial88) 15 1 = true := by decide +kernel
theorem xc88_16 : block (columnOK false false xv88 ws radial88) 16 1 = true := by decide +kernel
theorem xc88_17 : block (columnOK false false xv88 ws radial88) 17 1 = true := by decide +kernel
theorem xc88_18 : block (columnOK false false xv88 ws radial88) 18 1 = true := by decide +kernel
theorem xc88_19 : block (columnOK false false xv88 ws radial88) 19 1 = true := by decide +kernel
theorem xc88_20 : block (columnOK false false xv88 ws radial88) 20 1 = true := by decide +kernel
theorem xc88_21 : block (columnOK false false xv88 ws radial88) 21 1 = true := by decide +kernel
theorem xc88_22 : block (columnOK false false xv88 ws radial88) 22 1 = true := by decide +kernel
theorem xc88_23 : block (columnOK false false xv88 ws radial88) 23 1 = true := by decide +kernel
theorem xc88_24 : block (columnOK false false xv88 ws radial88) 24 1 = true := by decide +kernel
theorem xc88_25 : block (columnOK false false xv88 ws radial88) 25 1 = true := by decide +kernel
theorem xc88_26 : block (columnOK false false xv88 ws radial88) 26 1 = true := by decide +kernel
theorem xc88_27 : block (columnOK false false xv88 ws radial88) 27 1 = true := by decide +kernel
theorem xc88_28 : block (columnOK false false xv88 ws radial88) 28 1 = true := by decide +kernel
theorem xc88_29 : block (columnOK false false xv88 ws radial88) 29 1 = true := by decide +kernel
theorem xc88_30 : block (columnOK false false xv88 ws radial88) 30 1 = true := by decide +kernel
theorem xc88_31 : block (columnOK false false xv88 ws radial88) 31 1 = true := by decide +kernel
theorem xc88_32 : block (columnOK false false xv88 ws radial88) 32 1 = true := by decide +kernel
theorem xc88_33 : block (columnOK false false xv88 ws radial88) 33 1 = true := by decide +kernel
theorem xc88_34 : block (columnOK false false xv88 ws radial88) 34 1 = true := by decide +kernel
theorem xc88_35 : block (columnOK false false xv88 ws radial88) 35 1 = true := by decide +kernel
theorem xc88_36 : block (columnOK false false xv88 ws radial88) 36 1 = true := by decide +kernel
theorem xc88_37 : block (columnOK false false xv88 ws radial88) 37 1 = true := by decide +kernel
theorem xc88_38 : block (columnOK false false xv88 ws radial88) 38 1 = true := by decide +kernel
theorem xc88_39 : block (columnOK false false xv88 ws radial88) 39 1 = true := by decide +kernel
theorem xc88_40 : block (columnOK false false xv88 ws radial88) 40 1 = true := by decide +kernel
theorem xc88_41 : block (columnOK false false xv88 ws radial88) 41 1 = true := by decide +kernel
theorem xc88_42 : block (columnOK false false xv88 ws radial88) 42 1 = true := by decide +kernel
theorem xc88_43 : block (columnOK false false xv88 ws radial88) 43 1 = true := by decide +kernel
theorem xc88_44 : block (columnOK false false xv88 ws radial88) 44 1 = true := by decide +kernel
theorem xc88_45 : block (columnOK false false xv88 ws radial88) 45 1 = true := by decide +kernel
theorem xc88_46 : block (columnOK false false xv88 ws radial88) 46 1 = true := by decide +kernel
theorem xc88_47 : block (columnOK false false xv88 ws radial88) 47 1 = true := by decide +kernel
theorem xc88_48 : block (columnOK false false xv88 ws radial88) 48 1 = true := by decide +kernel
theorem xc88_49 : block (columnOK false false xv88 ws radial88) 49 1 = true := by decide +kernel
theorem xc88_50 : block (columnOK false false xv88 ws radial88) 50 1 = true := by decide +kernel
theorem xc88_51 : block (columnOK false false xv88 ws radial88) 51 1 = true := by decide +kernel
theorem xc88_52 : block (columnOK false false xv88 ws radial88) 52 1 = true := by decide +kernel
theorem xc88_53 : block (columnOK false false xv88 ws radial88) 53 1 = true := by decide +kernel
theorem xc88_54 : block (columnOK false false xv88 ws radial88) 54 1 = true := by decide +kernel
theorem xc88_55 : block (columnOK false false xv88 ws radial88) 55 1 = true := by decide +kernel
theorem xc88_56 : block (columnOK false false xv88 ws radial88) 56 1 = true := by decide +kernel
theorem xc88_57 : block (columnOK false false xv88 ws radial88) 57 1 = true := by decide +kernel
theorem xc88_58 : block (columnOK false false xv88 ws radial88) 58 1 = true := by decide +kernel
theorem xc88_59 : block (columnOK false false xv88 ws radial88) 59 1 = true := by decide +kernel
theorem xc88_60 : block (columnOK false false xv88 ws radial88) 60 1 = true := by decide +kernel
theorem xc88 : every (columnOK false false xv88 ws radial88) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc88_0 xc88_1 rfl rfl) xc88_2 rfl rfl) xc88_3 rfl rfl) xc88_4 rfl rfl) xc88_5 rfl rfl) xc88_6 rfl rfl) xc88_7 rfl rfl) xc88_8 rfl rfl) xc88_9 rfl rfl) xc88_10 rfl rfl) xc88_11 rfl rfl) xc88_12 rfl rfl) xc88_13 rfl rfl) xc88_14 rfl rfl) xc88_15 rfl rfl) xc88_16 rfl rfl) xc88_17 rfl rfl) xc88_18 rfl rfl) xc88_19 rfl rfl) xc88_20 rfl rfl) xc88_21 rfl rfl) xc88_22 rfl rfl) xc88_23 rfl rfl) xc88_24 rfl rfl) xc88_25 rfl rfl) xc88_26 rfl rfl) xc88_27 rfl rfl) xc88_28 rfl rfl) xc88_29 rfl rfl) xc88_30 rfl rfl) xc88_31 rfl rfl) xc88_32 rfl rfl) xc88_33 rfl rfl) xc88_34 rfl rfl) xc88_35 rfl rfl) xc88_36 rfl rfl) xc88_37 rfl rfl) xc88_38 rfl rfl) xc88_39 rfl rfl) xc88_40 rfl rfl) xc88_41 rfl rfl) xc88_42 rfl rfl) xc88_43 rfl rfl) xc88_44 rfl rfl) xc88_45 rfl rfl) xc88_46 rfl rfl) xc88_47 rfl rfl) xc88_48 rfl rfl) xc88_49 rfl rfl) xc88_50 rfl rfl) xc88_51 rfl rfl) xc88_52 rfl rfl) xc88_53 rfl rfl) xc88_54 rfl rfl) xc88_55 rfl rfl) xc88_56 rfl rfl) xc88_57 rfl rfl) xc88_58 rfl rfl) xc88_59 rfl rfl) xc88_60 rfl rfl)
theorem xl88 : link 514 false false (evenRows (read x88)) xv88 ws radial88 = true :=
  linkFull xt88 xc88 (by decide +kernel)
