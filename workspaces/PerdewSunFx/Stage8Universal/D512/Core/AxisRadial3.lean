import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x3 : Data := xTaylor 3
theorem xr3_0 : block (radChecks 3 x3) 0 80 = true := radBlock_to_block 3 x3 0 80 (by decide +kernel)
theorem xr3_1 : block (radChecks 3 x3) 80 80 = true := radBlock_to_block 3 x3 80 80 (by decide +kernel)
theorem xr3_2 : block (radChecks 3 x3) 160 80 = true := radBlock_to_block 3 x3 160 80 (by decide +kernel)
theorem xr3_3 : block (radChecks 3 x3) 240 80 = true := radBlock_to_block 3 x3 240 80 (by decide +kernel)
theorem xr3_4 : block (radChecks 3 x3) 320 80 = true := radBlock_to_block 3 x3 320 80 (by decide +kernel)
theorem xr3_5 : block (radChecks 3 x3) 400 80 = true := radBlock_to_block 3 x3 400 80 (by decide +kernel)
theorem xr3_6 : block (radChecks 3 x3) 480 80 = true := radBlock_to_block 3 x3 480 80 (by decide +kernel)
theorem xr3_7 : block (radChecks 3 x3) 560 80 = true := radBlock_to_block 3 x3 560 80 (by decide +kernel)
theorem xr3_8 : block (radChecks 3 x3) 640 80 = true := radBlock_to_block 3 x3 640 80 (by decide +kernel)
theorem xr3_9 : block (radChecks 3 x3) 720 80 = true := radBlock_to_block 3 x3 720 80 (by decide +kernel)
theorem xr3_10 : block (radChecks 3 x3) 800 80 = true := radBlock_to_block 3 x3 800 80 (by decide +kernel)
theorem xr3_11 : block (radChecks 3 x3) 880 80 = true := radBlock_to_block 3 x3 880 80 (by decide +kernel)
theorem xr3_12 : block (radChecks 3 x3) 960 65 = true := radBlock_to_block 3 x3 960 65 (by decide +kernel)
theorem xr3 : radialOK (xcell 3) (read x3) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr3_0 xr3_1 rfl rfl) xr3_2 rfl rfl) xr3_3 rfl rfl) xr3_4 rfl rfl) xr3_5 rfl rfl) xr3_6 rfl rfl) xr3_7 rfl rfl) xr3_8 rfl rfl) xr3_9 rfl rfl) xr3_10 rfl rfl) xr3_11 rfl rfl) xr3_12 rfl rfl) (by decide +kernel)

def xv3 : PackedRows := xPacked 3
theorem xt3_0 : block (taylorOK (evenRows (read x3)) xv3) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 0 65 (by decide +kernel)
theorem xt3_1 : block (taylorOK (evenRows (read x3)) xv3) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 65 65 (by decide +kernel)
theorem xt3_2 : block (taylorOK (evenRows (read x3)) xv3) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 130 65 (by decide +kernel)
theorem xt3_3 : block (taylorOK (evenRows (read x3)) xv3) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 195 65 (by decide +kernel)
theorem xt3_4 : block (taylorOK (evenRows (read x3)) xv3) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 260 65 (by decide +kernel)
theorem xt3_5 : block (taylorOK (evenRows (read x3)) xv3) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 325 65 (by decide +kernel)
theorem xt3_6 : block (taylorOK (evenRows (read x3)) xv3) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 390 65 (by decide +kernel)
theorem xt3_7 : block (taylorOK (evenRows (read x3)) xv3) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x3 xv3 455 59 (by decide +kernel)
theorem xt3 : every (taylorOK (evenRows (read x3)) xv3) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt3_0 xt3_1 rfl rfl) xt3_2 rfl rfl) xt3_3 rfl rfl) xt3_4 rfl rfl) xt3_5 rfl rfl) xt3_6 rfl rfl) xt3_7 rfl rfl)
theorem xc3_0 : block (columnOK false false xv3 ws radial3) 0 1 = true := by decide +kernel
theorem xc3_1 : block (columnOK false false xv3 ws radial3) 1 1 = true := by decide +kernel
theorem xc3_2 : block (columnOK false false xv3 ws radial3) 2 1 = true := by decide +kernel
theorem xc3_3 : block (columnOK false false xv3 ws radial3) 3 1 = true := by decide +kernel
theorem xc3_4 : block (columnOK false false xv3 ws radial3) 4 1 = true := by decide +kernel
theorem xc3_5 : block (columnOK false false xv3 ws radial3) 5 1 = true := by decide +kernel
theorem xc3_6 : block (columnOK false false xv3 ws radial3) 6 1 = true := by decide +kernel
theorem xc3_7 : block (columnOK false false xv3 ws radial3) 7 1 = true := by decide +kernel
theorem xc3_8 : block (columnOK false false xv3 ws radial3) 8 1 = true := by decide +kernel
theorem xc3_9 : block (columnOK false false xv3 ws radial3) 9 1 = true := by decide +kernel
theorem xc3_10 : block (columnOK false false xv3 ws radial3) 10 1 = true := by decide +kernel
theorem xc3_11 : block (columnOK false false xv3 ws radial3) 11 1 = true := by decide +kernel
theorem xc3_12 : block (columnOK false false xv3 ws radial3) 12 1 = true := by decide +kernel
theorem xc3_13 : block (columnOK false false xv3 ws radial3) 13 1 = true := by decide +kernel
theorem xc3_14 : block (columnOK false false xv3 ws radial3) 14 1 = true := by decide +kernel
theorem xc3_15 : block (columnOK false false xv3 ws radial3) 15 1 = true := by decide +kernel
theorem xc3_16 : block (columnOK false false xv3 ws radial3) 16 1 = true := by decide +kernel
theorem xc3_17 : block (columnOK false false xv3 ws radial3) 17 1 = true := by decide +kernel
theorem xc3_18 : block (columnOK false false xv3 ws radial3) 18 1 = true := by decide +kernel
theorem xc3_19 : block (columnOK false false xv3 ws radial3) 19 1 = true := by decide +kernel
theorem xc3_20 : block (columnOK false false xv3 ws radial3) 20 1 = true := by decide +kernel
theorem xc3_21 : block (columnOK false false xv3 ws radial3) 21 1 = true := by decide +kernel
theorem xc3_22 : block (columnOK false false xv3 ws radial3) 22 1 = true := by decide +kernel
theorem xc3_23 : block (columnOK false false xv3 ws radial3) 23 1 = true := by decide +kernel
theorem xc3_24 : block (columnOK false false xv3 ws radial3) 24 1 = true := by decide +kernel
theorem xc3_25 : block (columnOK false false xv3 ws radial3) 25 1 = true := by decide +kernel
theorem xc3_26 : block (columnOK false false xv3 ws radial3) 26 1 = true := by decide +kernel
theorem xc3_27 : block (columnOK false false xv3 ws radial3) 27 1 = true := by decide +kernel
theorem xc3_28 : block (columnOK false false xv3 ws radial3) 28 1 = true := by decide +kernel
theorem xc3_29 : block (columnOK false false xv3 ws radial3) 29 1 = true := by decide +kernel
theorem xc3_30 : block (columnOK false false xv3 ws radial3) 30 1 = true := by decide +kernel
theorem xc3_31 : block (columnOK false false xv3 ws radial3) 31 1 = true := by decide +kernel
theorem xc3_32 : block (columnOK false false xv3 ws radial3) 32 1 = true := by decide +kernel
theorem xc3_33 : block (columnOK false false xv3 ws radial3) 33 1 = true := by decide +kernel
theorem xc3_34 : block (columnOK false false xv3 ws radial3) 34 1 = true := by decide +kernel
theorem xc3_35 : block (columnOK false false xv3 ws radial3) 35 1 = true := by decide +kernel
theorem xc3_36 : block (columnOK false false xv3 ws radial3) 36 1 = true := by decide +kernel
theorem xc3_37 : block (columnOK false false xv3 ws radial3) 37 1 = true := by decide +kernel
theorem xc3_38 : block (columnOK false false xv3 ws radial3) 38 1 = true := by decide +kernel
theorem xc3_39 : block (columnOK false false xv3 ws radial3) 39 1 = true := by decide +kernel
theorem xc3_40 : block (columnOK false false xv3 ws radial3) 40 1 = true := by decide +kernel
theorem xc3_41 : block (columnOK false false xv3 ws radial3) 41 1 = true := by decide +kernel
theorem xc3_42 : block (columnOK false false xv3 ws radial3) 42 1 = true := by decide +kernel
theorem xc3_43 : block (columnOK false false xv3 ws radial3) 43 1 = true := by decide +kernel
theorem xc3_44 : block (columnOK false false xv3 ws radial3) 44 1 = true := by decide +kernel
theorem xc3_45 : block (columnOK false false xv3 ws radial3) 45 1 = true := by decide +kernel
theorem xc3_46 : block (columnOK false false xv3 ws radial3) 46 1 = true := by decide +kernel
theorem xc3_47 : block (columnOK false false xv3 ws radial3) 47 1 = true := by decide +kernel
theorem xc3_48 : block (columnOK false false xv3 ws radial3) 48 1 = true := by decide +kernel
theorem xc3_49 : block (columnOK false false xv3 ws radial3) 49 1 = true := by decide +kernel
theorem xc3_50 : block (columnOK false false xv3 ws radial3) 50 1 = true := by decide +kernel
theorem xc3_51 : block (columnOK false false xv3 ws radial3) 51 1 = true := by decide +kernel
theorem xc3_52 : block (columnOK false false xv3 ws radial3) 52 1 = true := by decide +kernel
theorem xc3_53 : block (columnOK false false xv3 ws radial3) 53 1 = true := by decide +kernel
theorem xc3_54 : block (columnOK false false xv3 ws radial3) 54 1 = true := by decide +kernel
theorem xc3_55 : block (columnOK false false xv3 ws radial3) 55 1 = true := by decide +kernel
theorem xc3_56 : block (columnOK false false xv3 ws radial3) 56 1 = true := by decide +kernel
theorem xc3_57 : block (columnOK false false xv3 ws radial3) 57 1 = true := by decide +kernel
theorem xc3_58 : block (columnOK false false xv3 ws radial3) 58 1 = true := by decide +kernel
theorem xc3_59 : block (columnOK false false xv3 ws radial3) 59 1 = true := by decide +kernel
theorem xc3_60 : block (columnOK false false xv3 ws radial3) 60 1 = true := by decide +kernel
theorem xc3 : every (columnOK false false xv3 ws radial3) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc3_0 xc3_1 rfl rfl) xc3_2 rfl rfl) xc3_3 rfl rfl) xc3_4 rfl rfl) xc3_5 rfl rfl) xc3_6 rfl rfl) xc3_7 rfl rfl) xc3_8 rfl rfl) xc3_9 rfl rfl) xc3_10 rfl rfl) xc3_11 rfl rfl) xc3_12 rfl rfl) xc3_13 rfl rfl) xc3_14 rfl rfl) xc3_15 rfl rfl) xc3_16 rfl rfl) xc3_17 rfl rfl) xc3_18 rfl rfl) xc3_19 rfl rfl) xc3_20 rfl rfl) xc3_21 rfl rfl) xc3_22 rfl rfl) xc3_23 rfl rfl) xc3_24 rfl rfl) xc3_25 rfl rfl) xc3_26 rfl rfl) xc3_27 rfl rfl) xc3_28 rfl rfl) xc3_29 rfl rfl) xc3_30 rfl rfl) xc3_31 rfl rfl) xc3_32 rfl rfl) xc3_33 rfl rfl) xc3_34 rfl rfl) xc3_35 rfl rfl) xc3_36 rfl rfl) xc3_37 rfl rfl) xc3_38 rfl rfl) xc3_39 rfl rfl) xc3_40 rfl rfl) xc3_41 rfl rfl) xc3_42 rfl rfl) xc3_43 rfl rfl) xc3_44 rfl rfl) xc3_45 rfl rfl) xc3_46 rfl rfl) xc3_47 rfl rfl) xc3_48 rfl rfl) xc3_49 rfl rfl) xc3_50 rfl rfl) xc3_51 rfl rfl) xc3_52 rfl rfl) xc3_53 rfl rfl) xc3_54 rfl rfl) xc3_55 rfl rfl) xc3_56 rfl rfl) xc3_57 rfl rfl) xc3_58 rfl rfl) xc3_59 rfl rfl) xc3_60 rfl rfl)
theorem xl3 : link 514 false false (evenRows (read x3)) xv3 ws radial3 = true :=
  linkFull xt3 xc3 (by decide +kernel)
