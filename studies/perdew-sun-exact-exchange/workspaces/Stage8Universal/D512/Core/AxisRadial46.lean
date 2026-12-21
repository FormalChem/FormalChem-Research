import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x46 : Data := xTaylor 46
theorem xr46_0 : block (radChecks 46 x46) 0 80 = true := radBlock_to_block 46 x46 0 80 (by decide +kernel)
theorem xr46_1 : block (radChecks 46 x46) 80 80 = true := radBlock_to_block 46 x46 80 80 (by decide +kernel)
theorem xr46_2 : block (radChecks 46 x46) 160 80 = true := radBlock_to_block 46 x46 160 80 (by decide +kernel)
theorem xr46_3 : block (radChecks 46 x46) 240 80 = true := radBlock_to_block 46 x46 240 80 (by decide +kernel)
theorem xr46_4 : block (radChecks 46 x46) 320 80 = true := radBlock_to_block 46 x46 320 80 (by decide +kernel)
theorem xr46_5 : block (radChecks 46 x46) 400 80 = true := radBlock_to_block 46 x46 400 80 (by decide +kernel)
theorem xr46_6 : block (radChecks 46 x46) 480 80 = true := radBlock_to_block 46 x46 480 80 (by decide +kernel)
theorem xr46_7 : block (radChecks 46 x46) 560 80 = true := radBlock_to_block 46 x46 560 80 (by decide +kernel)
theorem xr46_8 : block (radChecks 46 x46) 640 80 = true := radBlock_to_block 46 x46 640 80 (by decide +kernel)
theorem xr46_9 : block (radChecks 46 x46) 720 80 = true := radBlock_to_block 46 x46 720 80 (by decide +kernel)
theorem xr46_10 : block (radChecks 46 x46) 800 80 = true := radBlock_to_block 46 x46 800 80 (by decide +kernel)
theorem xr46_11 : block (radChecks 46 x46) 880 80 = true := radBlock_to_block 46 x46 880 80 (by decide +kernel)
theorem xr46_12 : block (radChecks 46 x46) 960 65 = true := radBlock_to_block 46 x46 960 65 (by decide +kernel)
theorem xr46 : radialOK (xcell 46) (read x46) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr46_0 xr46_1 rfl rfl) xr46_2 rfl rfl) xr46_3 rfl rfl) xr46_4 rfl rfl) xr46_5 rfl rfl) xr46_6 rfl rfl) xr46_7 rfl rfl) xr46_8 rfl rfl) xr46_9 rfl rfl) xr46_10 rfl rfl) xr46_11 rfl rfl) xr46_12 rfl rfl) (by decide +kernel)

def xv46 : PackedRows := xPacked 46
theorem xt46_0 : block (taylorOK (evenRows (read x46)) xv46) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 0 65 (by decide +kernel)
theorem xt46_1 : block (taylorOK (evenRows (read x46)) xv46) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 65 65 (by decide +kernel)
theorem xt46_2 : block (taylorOK (evenRows (read x46)) xv46) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 130 65 (by decide +kernel)
theorem xt46_3 : block (taylorOK (evenRows (read x46)) xv46) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 195 65 (by decide +kernel)
theorem xt46_4 : block (taylorOK (evenRows (read x46)) xv46) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 260 65 (by decide +kernel)
theorem xt46_5 : block (taylorOK (evenRows (read x46)) xv46) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 325 65 (by decide +kernel)
theorem xt46_6 : block (taylorOK (evenRows (read x46)) xv46) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 390 65 (by decide +kernel)
theorem xt46_7 : block (taylorOK (evenRows (read x46)) xv46) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x46 xv46 455 59 (by decide +kernel)
theorem xt46 : every (taylorOK (evenRows (read x46)) xv46) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt46_0 xt46_1 rfl rfl) xt46_2 rfl rfl) xt46_3 rfl rfl) xt46_4 rfl rfl) xt46_5 rfl rfl) xt46_6 rfl rfl) xt46_7 rfl rfl)
theorem xc46_0 : block (columnOK false false xv46 ws radial46) 0 1 = true := by decide +kernel
theorem xc46_1 : block (columnOK false false xv46 ws radial46) 1 1 = true := by decide +kernel
theorem xc46_2 : block (columnOK false false xv46 ws radial46) 2 1 = true := by decide +kernel
theorem xc46_3 : block (columnOK false false xv46 ws radial46) 3 1 = true := by decide +kernel
theorem xc46_4 : block (columnOK false false xv46 ws radial46) 4 1 = true := by decide +kernel
theorem xc46_5 : block (columnOK false false xv46 ws radial46) 5 1 = true := by decide +kernel
theorem xc46_6 : block (columnOK false false xv46 ws radial46) 6 1 = true := by decide +kernel
theorem xc46_7 : block (columnOK false false xv46 ws radial46) 7 1 = true := by decide +kernel
theorem xc46_8 : block (columnOK false false xv46 ws radial46) 8 1 = true := by decide +kernel
theorem xc46_9 : block (columnOK false false xv46 ws radial46) 9 1 = true := by decide +kernel
theorem xc46_10 : block (columnOK false false xv46 ws radial46) 10 1 = true := by decide +kernel
theorem xc46_11 : block (columnOK false false xv46 ws radial46) 11 1 = true := by decide +kernel
theorem xc46_12 : block (columnOK false false xv46 ws radial46) 12 1 = true := by decide +kernel
theorem xc46_13 : block (columnOK false false xv46 ws radial46) 13 1 = true := by decide +kernel
theorem xc46_14 : block (columnOK false false xv46 ws radial46) 14 1 = true := by decide +kernel
theorem xc46_15 : block (columnOK false false xv46 ws radial46) 15 1 = true := by decide +kernel
theorem xc46_16 : block (columnOK false false xv46 ws radial46) 16 1 = true := by decide +kernel
theorem xc46_17 : block (columnOK false false xv46 ws radial46) 17 1 = true := by decide +kernel
theorem xc46_18 : block (columnOK false false xv46 ws radial46) 18 1 = true := by decide +kernel
theorem xc46_19 : block (columnOK false false xv46 ws radial46) 19 1 = true := by decide +kernel
theorem xc46_20 : block (columnOK false false xv46 ws radial46) 20 1 = true := by decide +kernel
theorem xc46_21 : block (columnOK false false xv46 ws radial46) 21 1 = true := by decide +kernel
theorem xc46_22 : block (columnOK false false xv46 ws radial46) 22 1 = true := by decide +kernel
theorem xc46_23 : block (columnOK false false xv46 ws radial46) 23 1 = true := by decide +kernel
theorem xc46_24 : block (columnOK false false xv46 ws radial46) 24 1 = true := by decide +kernel
theorem xc46_25 : block (columnOK false false xv46 ws radial46) 25 1 = true := by decide +kernel
theorem xc46_26 : block (columnOK false false xv46 ws radial46) 26 1 = true := by decide +kernel
theorem xc46_27 : block (columnOK false false xv46 ws radial46) 27 1 = true := by decide +kernel
theorem xc46_28 : block (columnOK false false xv46 ws radial46) 28 1 = true := by decide +kernel
theorem xc46_29 : block (columnOK false false xv46 ws radial46) 29 1 = true := by decide +kernel
theorem xc46_30 : block (columnOK false false xv46 ws radial46) 30 1 = true := by decide +kernel
theorem xc46_31 : block (columnOK false false xv46 ws radial46) 31 1 = true := by decide +kernel
theorem xc46_32 : block (columnOK false false xv46 ws radial46) 32 1 = true := by decide +kernel
theorem xc46_33 : block (columnOK false false xv46 ws radial46) 33 1 = true := by decide +kernel
theorem xc46_34 : block (columnOK false false xv46 ws radial46) 34 1 = true := by decide +kernel
theorem xc46_35 : block (columnOK false false xv46 ws radial46) 35 1 = true := by decide +kernel
theorem xc46_36 : block (columnOK false false xv46 ws radial46) 36 1 = true := by decide +kernel
theorem xc46_37 : block (columnOK false false xv46 ws radial46) 37 1 = true := by decide +kernel
theorem xc46_38 : block (columnOK false false xv46 ws radial46) 38 1 = true := by decide +kernel
theorem xc46_39 : block (columnOK false false xv46 ws radial46) 39 1 = true := by decide +kernel
theorem xc46_40 : block (columnOK false false xv46 ws radial46) 40 1 = true := by decide +kernel
theorem xc46_41 : block (columnOK false false xv46 ws radial46) 41 1 = true := by decide +kernel
theorem xc46_42 : block (columnOK false false xv46 ws radial46) 42 1 = true := by decide +kernel
theorem xc46_43 : block (columnOK false false xv46 ws radial46) 43 1 = true := by decide +kernel
theorem xc46_44 : block (columnOK false false xv46 ws radial46) 44 1 = true := by decide +kernel
theorem xc46_45 : block (columnOK false false xv46 ws radial46) 45 1 = true := by decide +kernel
theorem xc46_46 : block (columnOK false false xv46 ws radial46) 46 1 = true := by decide +kernel
theorem xc46_47 : block (columnOK false false xv46 ws radial46) 47 1 = true := by decide +kernel
theorem xc46_48 : block (columnOK false false xv46 ws radial46) 48 1 = true := by decide +kernel
theorem xc46_49 : block (columnOK false false xv46 ws radial46) 49 1 = true := by decide +kernel
theorem xc46_50 : block (columnOK false false xv46 ws radial46) 50 1 = true := by decide +kernel
theorem xc46_51 : block (columnOK false false xv46 ws radial46) 51 1 = true := by decide +kernel
theorem xc46_52 : block (columnOK false false xv46 ws radial46) 52 1 = true := by decide +kernel
theorem xc46_53 : block (columnOK false false xv46 ws radial46) 53 1 = true := by decide +kernel
theorem xc46_54 : block (columnOK false false xv46 ws radial46) 54 1 = true := by decide +kernel
theorem xc46_55 : block (columnOK false false xv46 ws radial46) 55 1 = true := by decide +kernel
theorem xc46_56 : block (columnOK false false xv46 ws radial46) 56 1 = true := by decide +kernel
theorem xc46_57 : block (columnOK false false xv46 ws radial46) 57 1 = true := by decide +kernel
theorem xc46_58 : block (columnOK false false xv46 ws radial46) 58 1 = true := by decide +kernel
theorem xc46_59 : block (columnOK false false xv46 ws radial46) 59 1 = true := by decide +kernel
theorem xc46_60 : block (columnOK false false xv46 ws radial46) 60 1 = true := by decide +kernel
theorem xc46 : every (columnOK false false xv46 ws radial46) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc46_0 xc46_1 rfl rfl) xc46_2 rfl rfl) xc46_3 rfl rfl) xc46_4 rfl rfl) xc46_5 rfl rfl) xc46_6 rfl rfl) xc46_7 rfl rfl) xc46_8 rfl rfl) xc46_9 rfl rfl) xc46_10 rfl rfl) xc46_11 rfl rfl) xc46_12 rfl rfl) xc46_13 rfl rfl) xc46_14 rfl rfl) xc46_15 rfl rfl) xc46_16 rfl rfl) xc46_17 rfl rfl) xc46_18 rfl rfl) xc46_19 rfl rfl) xc46_20 rfl rfl) xc46_21 rfl rfl) xc46_22 rfl rfl) xc46_23 rfl rfl) xc46_24 rfl rfl) xc46_25 rfl rfl) xc46_26 rfl rfl) xc46_27 rfl rfl) xc46_28 rfl rfl) xc46_29 rfl rfl) xc46_30 rfl rfl) xc46_31 rfl rfl) xc46_32 rfl rfl) xc46_33 rfl rfl) xc46_34 rfl rfl) xc46_35 rfl rfl) xc46_36 rfl rfl) xc46_37 rfl rfl) xc46_38 rfl rfl) xc46_39 rfl rfl) xc46_40 rfl rfl) xc46_41 rfl rfl) xc46_42 rfl rfl) xc46_43 rfl rfl) xc46_44 rfl rfl) xc46_45 rfl rfl) xc46_46 rfl rfl) xc46_47 rfl rfl) xc46_48 rfl rfl) xc46_49 rfl rfl) xc46_50 rfl rfl) xc46_51 rfl rfl) xc46_52 rfl rfl) xc46_53 rfl rfl) xc46_54 rfl rfl) xc46_55 rfl rfl) xc46_56 rfl rfl) xc46_57 rfl rfl) xc46_58 rfl rfl) xc46_59 rfl rfl) xc46_60 rfl rfl)
theorem xl46 : link 514 false false (evenRows (read x46)) xv46 ws radial46 = true :=
  linkFull xt46 xc46 (by decide +kernel)
