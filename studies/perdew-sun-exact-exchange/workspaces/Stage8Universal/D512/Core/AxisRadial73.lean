import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x73 : Data := xTaylor 73
theorem xr73_0 : block (radChecks 73 x73) 0 80 = true := radBlock_to_block 73 x73 0 80 (by decide +kernel)
theorem xr73_1 : block (radChecks 73 x73) 80 80 = true := radBlock_to_block 73 x73 80 80 (by decide +kernel)
theorem xr73_2 : block (radChecks 73 x73) 160 80 = true := radBlock_to_block 73 x73 160 80 (by decide +kernel)
theorem xr73_3 : block (radChecks 73 x73) 240 80 = true := radBlock_to_block 73 x73 240 80 (by decide +kernel)
theorem xr73_4 : block (radChecks 73 x73) 320 80 = true := radBlock_to_block 73 x73 320 80 (by decide +kernel)
theorem xr73_5 : block (radChecks 73 x73) 400 80 = true := radBlock_to_block 73 x73 400 80 (by decide +kernel)
theorem xr73_6 : block (radChecks 73 x73) 480 80 = true := radBlock_to_block 73 x73 480 80 (by decide +kernel)
theorem xr73_7 : block (radChecks 73 x73) 560 80 = true := radBlock_to_block 73 x73 560 80 (by decide +kernel)
theorem xr73_8 : block (radChecks 73 x73) 640 80 = true := radBlock_to_block 73 x73 640 80 (by decide +kernel)
theorem xr73_9 : block (radChecks 73 x73) 720 80 = true := radBlock_to_block 73 x73 720 80 (by decide +kernel)
theorem xr73_10 : block (radChecks 73 x73) 800 80 = true := radBlock_to_block 73 x73 800 80 (by decide +kernel)
theorem xr73_11 : block (radChecks 73 x73) 880 80 = true := radBlock_to_block 73 x73 880 80 (by decide +kernel)
theorem xr73_12 : block (radChecks 73 x73) 960 65 = true := radBlock_to_block 73 x73 960 65 (by decide +kernel)
theorem xr73 : radialOK (xcell 73) (read x73) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr73_0 xr73_1 rfl rfl) xr73_2 rfl rfl) xr73_3 rfl rfl) xr73_4 rfl rfl) xr73_5 rfl rfl) xr73_6 rfl rfl) xr73_7 rfl rfl) xr73_8 rfl rfl) xr73_9 rfl rfl) xr73_10 rfl rfl) xr73_11 rfl rfl) xr73_12 rfl rfl) (by decide +kernel)

def xv73 : PackedRows := xPacked 73
theorem xt73_0 : block (taylorOK (evenRows (read x73)) xv73) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 0 65 (by decide +kernel)
theorem xt73_1 : block (taylorOK (evenRows (read x73)) xv73) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 65 65 (by decide +kernel)
theorem xt73_2 : block (taylorOK (evenRows (read x73)) xv73) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 130 65 (by decide +kernel)
theorem xt73_3 : block (taylorOK (evenRows (read x73)) xv73) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 195 65 (by decide +kernel)
theorem xt73_4 : block (taylorOK (evenRows (read x73)) xv73) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 260 65 (by decide +kernel)
theorem xt73_5 : block (taylorOK (evenRows (read x73)) xv73) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 325 65 (by decide +kernel)
theorem xt73_6 : block (taylorOK (evenRows (read x73)) xv73) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 390 65 (by decide +kernel)
theorem xt73_7 : block (taylorOK (evenRows (read x73)) xv73) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x73 xv73 455 59 (by decide +kernel)
theorem xt73 : every (taylorOK (evenRows (read x73)) xv73) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt73_0 xt73_1 rfl rfl) xt73_2 rfl rfl) xt73_3 rfl rfl) xt73_4 rfl rfl) xt73_5 rfl rfl) xt73_6 rfl rfl) xt73_7 rfl rfl)
theorem xc73_0 : block (columnOK false false xv73 ws radial73) 0 1 = true := by decide +kernel
theorem xc73_1 : block (columnOK false false xv73 ws radial73) 1 1 = true := by decide +kernel
theorem xc73_2 : block (columnOK false false xv73 ws radial73) 2 1 = true := by decide +kernel
theorem xc73_3 : block (columnOK false false xv73 ws radial73) 3 1 = true := by decide +kernel
theorem xc73_4 : block (columnOK false false xv73 ws radial73) 4 1 = true := by decide +kernel
theorem xc73_5 : block (columnOK false false xv73 ws radial73) 5 1 = true := by decide +kernel
theorem xc73_6 : block (columnOK false false xv73 ws radial73) 6 1 = true := by decide +kernel
theorem xc73_7 : block (columnOK false false xv73 ws radial73) 7 1 = true := by decide +kernel
theorem xc73_8 : block (columnOK false false xv73 ws radial73) 8 1 = true := by decide +kernel
theorem xc73_9 : block (columnOK false false xv73 ws radial73) 9 1 = true := by decide +kernel
theorem xc73_10 : block (columnOK false false xv73 ws radial73) 10 1 = true := by decide +kernel
theorem xc73_11 : block (columnOK false false xv73 ws radial73) 11 1 = true := by decide +kernel
theorem xc73_12 : block (columnOK false false xv73 ws radial73) 12 1 = true := by decide +kernel
theorem xc73_13 : block (columnOK false false xv73 ws radial73) 13 1 = true := by decide +kernel
theorem xc73_14 : block (columnOK false false xv73 ws radial73) 14 1 = true := by decide +kernel
theorem xc73_15 : block (columnOK false false xv73 ws radial73) 15 1 = true := by decide +kernel
theorem xc73_16 : block (columnOK false false xv73 ws radial73) 16 1 = true := by decide +kernel
theorem xc73_17 : block (columnOK false false xv73 ws radial73) 17 1 = true := by decide +kernel
theorem xc73_18 : block (columnOK false false xv73 ws radial73) 18 1 = true := by decide +kernel
theorem xc73_19 : block (columnOK false false xv73 ws radial73) 19 1 = true := by decide +kernel
theorem xc73_20 : block (columnOK false false xv73 ws radial73) 20 1 = true := by decide +kernel
theorem xc73_21 : block (columnOK false false xv73 ws radial73) 21 1 = true := by decide +kernel
theorem xc73_22 : block (columnOK false false xv73 ws radial73) 22 1 = true := by decide +kernel
theorem xc73_23 : block (columnOK false false xv73 ws radial73) 23 1 = true := by decide +kernel
theorem xc73_24 : block (columnOK false false xv73 ws radial73) 24 1 = true := by decide +kernel
theorem xc73_25 : block (columnOK false false xv73 ws radial73) 25 1 = true := by decide +kernel
theorem xc73_26 : block (columnOK false false xv73 ws radial73) 26 1 = true := by decide +kernel
theorem xc73_27 : block (columnOK false false xv73 ws radial73) 27 1 = true := by decide +kernel
theorem xc73_28 : block (columnOK false false xv73 ws radial73) 28 1 = true := by decide +kernel
theorem xc73_29 : block (columnOK false false xv73 ws radial73) 29 1 = true := by decide +kernel
theorem xc73_30 : block (columnOK false false xv73 ws radial73) 30 1 = true := by decide +kernel
theorem xc73_31 : block (columnOK false false xv73 ws radial73) 31 1 = true := by decide +kernel
theorem xc73_32 : block (columnOK false false xv73 ws radial73) 32 1 = true := by decide +kernel
theorem xc73_33 : block (columnOK false false xv73 ws radial73) 33 1 = true := by decide +kernel
theorem xc73_34 : block (columnOK false false xv73 ws radial73) 34 1 = true := by decide +kernel
theorem xc73_35 : block (columnOK false false xv73 ws radial73) 35 1 = true := by decide +kernel
theorem xc73_36 : block (columnOK false false xv73 ws radial73) 36 1 = true := by decide +kernel
theorem xc73_37 : block (columnOK false false xv73 ws radial73) 37 1 = true := by decide +kernel
theorem xc73_38 : block (columnOK false false xv73 ws radial73) 38 1 = true := by decide +kernel
theorem xc73_39 : block (columnOK false false xv73 ws radial73) 39 1 = true := by decide +kernel
theorem xc73_40 : block (columnOK false false xv73 ws radial73) 40 1 = true := by decide +kernel
theorem xc73_41 : block (columnOK false false xv73 ws radial73) 41 1 = true := by decide +kernel
theorem xc73_42 : block (columnOK false false xv73 ws radial73) 42 1 = true := by decide +kernel
theorem xc73_43 : block (columnOK false false xv73 ws radial73) 43 1 = true := by decide +kernel
theorem xc73_44 : block (columnOK false false xv73 ws radial73) 44 1 = true := by decide +kernel
theorem xc73_45 : block (columnOK false false xv73 ws radial73) 45 1 = true := by decide +kernel
theorem xc73_46 : block (columnOK false false xv73 ws radial73) 46 1 = true := by decide +kernel
theorem xc73_47 : block (columnOK false false xv73 ws radial73) 47 1 = true := by decide +kernel
theorem xc73_48 : block (columnOK false false xv73 ws radial73) 48 1 = true := by decide +kernel
theorem xc73_49 : block (columnOK false false xv73 ws radial73) 49 1 = true := by decide +kernel
theorem xc73_50 : block (columnOK false false xv73 ws radial73) 50 1 = true := by decide +kernel
theorem xc73_51 : block (columnOK false false xv73 ws radial73) 51 1 = true := by decide +kernel
theorem xc73_52 : block (columnOK false false xv73 ws radial73) 52 1 = true := by decide +kernel
theorem xc73_53 : block (columnOK false false xv73 ws radial73) 53 1 = true := by decide +kernel
theorem xc73_54 : block (columnOK false false xv73 ws radial73) 54 1 = true := by decide +kernel
theorem xc73_55 : block (columnOK false false xv73 ws radial73) 55 1 = true := by decide +kernel
theorem xc73_56 : block (columnOK false false xv73 ws radial73) 56 1 = true := by decide +kernel
theorem xc73_57 : block (columnOK false false xv73 ws radial73) 57 1 = true := by decide +kernel
theorem xc73_58 : block (columnOK false false xv73 ws radial73) 58 1 = true := by decide +kernel
theorem xc73_59 : block (columnOK false false xv73 ws radial73) 59 1 = true := by decide +kernel
theorem xc73_60 : block (columnOK false false xv73 ws radial73) 60 1 = true := by decide +kernel
theorem xc73 : every (columnOK false false xv73 ws radial73) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc73_0 xc73_1 rfl rfl) xc73_2 rfl rfl) xc73_3 rfl rfl) xc73_4 rfl rfl) xc73_5 rfl rfl) xc73_6 rfl rfl) xc73_7 rfl rfl) xc73_8 rfl rfl) xc73_9 rfl rfl) xc73_10 rfl rfl) xc73_11 rfl rfl) xc73_12 rfl rfl) xc73_13 rfl rfl) xc73_14 rfl rfl) xc73_15 rfl rfl) xc73_16 rfl rfl) xc73_17 rfl rfl) xc73_18 rfl rfl) xc73_19 rfl rfl) xc73_20 rfl rfl) xc73_21 rfl rfl) xc73_22 rfl rfl) xc73_23 rfl rfl) xc73_24 rfl rfl) xc73_25 rfl rfl) xc73_26 rfl rfl) xc73_27 rfl rfl) xc73_28 rfl rfl) xc73_29 rfl rfl) xc73_30 rfl rfl) xc73_31 rfl rfl) xc73_32 rfl rfl) xc73_33 rfl rfl) xc73_34 rfl rfl) xc73_35 rfl rfl) xc73_36 rfl rfl) xc73_37 rfl rfl) xc73_38 rfl rfl) xc73_39 rfl rfl) xc73_40 rfl rfl) xc73_41 rfl rfl) xc73_42 rfl rfl) xc73_43 rfl rfl) xc73_44 rfl rfl) xc73_45 rfl rfl) xc73_46 rfl rfl) xc73_47 rfl rfl) xc73_48 rfl rfl) xc73_49 rfl rfl) xc73_50 rfl rfl) xc73_51 rfl rfl) xc73_52 rfl rfl) xc73_53 rfl rfl) xc73_54 rfl rfl) xc73_55 rfl rfl) xc73_56 rfl rfl) xc73_57 rfl rfl) xc73_58 rfl rfl) xc73_59 rfl rfl) xc73_60 rfl rfl)
theorem xl73 : link 514 false false (evenRows (read x73)) xv73 ws radial73 = true :=
  linkFull xt73 xc73 (by decide +kernel)
