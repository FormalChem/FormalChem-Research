import Stage8Universal.D512.Core.AxesD512_17
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x17 : Data := xTaylor 17
theorem xr17_0 : block (radChecks 17 x17) 0 80 = true := radBlock_to_block 17 x17 0 80 (by decide +kernel)
theorem xr17_1 : block (radChecks 17 x17) 80 80 = true := radBlock_to_block 17 x17 80 80 (by decide +kernel)
theorem xr17_2 : block (radChecks 17 x17) 160 80 = true := radBlock_to_block 17 x17 160 80 (by decide +kernel)
theorem xr17_3 : block (radChecks 17 x17) 240 80 = true := radBlock_to_block 17 x17 240 80 (by decide +kernel)
theorem xr17_4 : block (radChecks 17 x17) 320 80 = true := radBlock_to_block 17 x17 320 80 (by decide +kernel)
theorem xr17_5 : block (radChecks 17 x17) 400 80 = true := radBlock_to_block 17 x17 400 80 (by decide +kernel)
theorem xr17_6 : block (radChecks 17 x17) 480 80 = true := radBlock_to_block 17 x17 480 80 (by decide +kernel)
theorem xr17_7 : block (radChecks 17 x17) 560 80 = true := radBlock_to_block 17 x17 560 80 (by decide +kernel)
theorem xr17_8 : block (radChecks 17 x17) 640 80 = true := radBlock_to_block 17 x17 640 80 (by decide +kernel)
theorem xr17_9 : block (radChecks 17 x17) 720 80 = true := radBlock_to_block 17 x17 720 80 (by decide +kernel)
theorem xr17_10 : block (radChecks 17 x17) 800 80 = true := radBlock_to_block 17 x17 800 80 (by decide +kernel)
theorem xr17_11 : block (radChecks 17 x17) 880 80 = true := radBlock_to_block 17 x17 880 80 (by decide +kernel)
theorem xr17_12 : block (radChecks 17 x17) 960 65 = true := radBlock_to_block 17 x17 960 65 (by decide +kernel)
theorem xr17 : radialOK (xcell 17) (read x17) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr17_0 xr17_1 rfl rfl) xr17_2 rfl rfl) xr17_3 rfl rfl) xr17_4 rfl rfl) xr17_5 rfl rfl) xr17_6 rfl rfl) xr17_7 rfl rfl) xr17_8 rfl rfl) xr17_9 rfl rfl) xr17_10 rfl rfl) xr17_11 rfl rfl) xr17_12 rfl rfl) (by decide +kernel)

def xv17 : PackedRows := xPacked 17
theorem xt17_0 : block (taylorOK (evenRows (read x17)) xv17) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 0 65 (by decide +kernel)
theorem xt17_1 : block (taylorOK (evenRows (read x17)) xv17) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 65 65 (by decide +kernel)
theorem xt17_2 : block (taylorOK (evenRows (read x17)) xv17) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 130 65 (by decide +kernel)
theorem xt17_3 : block (taylorOK (evenRows (read x17)) xv17) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 195 65 (by decide +kernel)
theorem xt17_4 : block (taylorOK (evenRows (read x17)) xv17) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 260 65 (by decide +kernel)
theorem xt17_5 : block (taylorOK (evenRows (read x17)) xv17) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 325 65 (by decide +kernel)
theorem xt17_6 : block (taylorOK (evenRows (read x17)) xv17) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 390 65 (by decide +kernel)
theorem xt17_7 : block (taylorOK (evenRows (read x17)) xv17) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x17 xv17 455 59 (by decide +kernel)
theorem xt17 : every (taylorOK (evenRows (read x17)) xv17) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt17_0 xt17_1 rfl rfl) xt17_2 rfl rfl) xt17_3 rfl rfl) xt17_4 rfl rfl) xt17_5 rfl rfl) xt17_6 rfl rfl) xt17_7 rfl rfl)
theorem xc17_0 : block (columnOK false false xv17 ws radial17) 0 1 = true := by decide +kernel
theorem xc17_1 : block (columnOK false false xv17 ws radial17) 1 1 = true := by decide +kernel
theorem xc17_2 : block (columnOK false false xv17 ws radial17) 2 1 = true := by decide +kernel
theorem xc17_3 : block (columnOK false false xv17 ws radial17) 3 1 = true := by decide +kernel
theorem xc17_4 : block (columnOK false false xv17 ws radial17) 4 1 = true := by decide +kernel
theorem xc17_5 : block (columnOK false false xv17 ws radial17) 5 1 = true := by decide +kernel
theorem xc17_6 : block (columnOK false false xv17 ws radial17) 6 1 = true := by decide +kernel
theorem xc17_7 : block (columnOK false false xv17 ws radial17) 7 1 = true := by decide +kernel
theorem xc17_8 : block (columnOK false false xv17 ws radial17) 8 1 = true := by decide +kernel
theorem xc17_9 : block (columnOK false false xv17 ws radial17) 9 1 = true := by decide +kernel
theorem xc17_10 : block (columnOK false false xv17 ws radial17) 10 1 = true := by decide +kernel
theorem xc17_11 : block (columnOK false false xv17 ws radial17) 11 1 = true := by decide +kernel
theorem xc17_12 : block (columnOK false false xv17 ws radial17) 12 1 = true := by decide +kernel
theorem xc17_13 : block (columnOK false false xv17 ws radial17) 13 1 = true := by decide +kernel
theorem xc17_14 : block (columnOK false false xv17 ws radial17) 14 1 = true := by decide +kernel
theorem xc17_15 : block (columnOK false false xv17 ws radial17) 15 1 = true := by decide +kernel
theorem xc17_16 : block (columnOK false false xv17 ws radial17) 16 1 = true := by decide +kernel
theorem xc17_17 : block (columnOK false false xv17 ws radial17) 17 1 = true := by decide +kernel
theorem xc17_18 : block (columnOK false false xv17 ws radial17) 18 1 = true := by decide +kernel
theorem xc17_19 : block (columnOK false false xv17 ws radial17) 19 1 = true := by decide +kernel
theorem xc17_20 : block (columnOK false false xv17 ws radial17) 20 1 = true := by decide +kernel
theorem xc17_21 : block (columnOK false false xv17 ws radial17) 21 1 = true := by decide +kernel
theorem xc17_22 : block (columnOK false false xv17 ws radial17) 22 1 = true := by decide +kernel
theorem xc17_23 : block (columnOK false false xv17 ws radial17) 23 1 = true := by decide +kernel
theorem xc17_24 : block (columnOK false false xv17 ws radial17) 24 1 = true := by decide +kernel
theorem xc17_25 : block (columnOK false false xv17 ws radial17) 25 1 = true := by decide +kernel
theorem xc17_26 : block (columnOK false false xv17 ws radial17) 26 1 = true := by decide +kernel
theorem xc17_27 : block (columnOK false false xv17 ws radial17) 27 1 = true := by decide +kernel
theorem xc17_28 : block (columnOK false false xv17 ws radial17) 28 1 = true := by decide +kernel
theorem xc17_29 : block (columnOK false false xv17 ws radial17) 29 1 = true := by decide +kernel
theorem xc17_30 : block (columnOK false false xv17 ws radial17) 30 1 = true := by decide +kernel
theorem xc17_31 : block (columnOK false false xv17 ws radial17) 31 1 = true := by decide +kernel
theorem xc17_32 : block (columnOK false false xv17 ws radial17) 32 1 = true := by decide +kernel
theorem xc17_33 : block (columnOK false false xv17 ws radial17) 33 1 = true := by decide +kernel
theorem xc17_34 : block (columnOK false false xv17 ws radial17) 34 1 = true := by decide +kernel
theorem xc17_35 : block (columnOK false false xv17 ws radial17) 35 1 = true := by decide +kernel
theorem xc17_36 : block (columnOK false false xv17 ws radial17) 36 1 = true := by decide +kernel
theorem xc17_37 : block (columnOK false false xv17 ws radial17) 37 1 = true := by decide +kernel
theorem xc17_38 : block (columnOK false false xv17 ws radial17) 38 1 = true := by decide +kernel
theorem xc17_39 : block (columnOK false false xv17 ws radial17) 39 1 = true := by decide +kernel
theorem xc17_40 : block (columnOK false false xv17 ws radial17) 40 1 = true := by decide +kernel
theorem xc17_41 : block (columnOK false false xv17 ws radial17) 41 1 = true := by decide +kernel
theorem xc17_42 : block (columnOK false false xv17 ws radial17) 42 1 = true := by decide +kernel
theorem xc17_43 : block (columnOK false false xv17 ws radial17) 43 1 = true := by decide +kernel
theorem xc17_44 : block (columnOK false false xv17 ws radial17) 44 1 = true := by decide +kernel
theorem xc17_45 : block (columnOK false false xv17 ws radial17) 45 1 = true := by decide +kernel
theorem xc17_46 : block (columnOK false false xv17 ws radial17) 46 1 = true := by decide +kernel
theorem xc17_47 : block (columnOK false false xv17 ws radial17) 47 1 = true := by decide +kernel
theorem xc17_48 : block (columnOK false false xv17 ws radial17) 48 1 = true := by decide +kernel
theorem xc17_49 : block (columnOK false false xv17 ws radial17) 49 1 = true := by decide +kernel
theorem xc17_50 : block (columnOK false false xv17 ws radial17) 50 1 = true := by decide +kernel
theorem xc17_51 : block (columnOK false false xv17 ws radial17) 51 1 = true := by decide +kernel
theorem xc17_52 : block (columnOK false false xv17 ws radial17) 52 1 = true := by decide +kernel
theorem xc17_53 : block (columnOK false false xv17 ws radial17) 53 1 = true := by decide +kernel
theorem xc17_54 : block (columnOK false false xv17 ws radial17) 54 1 = true := by decide +kernel
theorem xc17_55 : block (columnOK false false xv17 ws radial17) 55 1 = true := by decide +kernel
theorem xc17_56 : block (columnOK false false xv17 ws radial17) 56 1 = true := by decide +kernel
theorem xc17_57 : block (columnOK false false xv17 ws radial17) 57 1 = true := by decide +kernel
theorem xc17_58 : block (columnOK false false xv17 ws radial17) 58 1 = true := by decide +kernel
theorem xc17_59 : block (columnOK false false xv17 ws radial17) 59 1 = true := by decide +kernel
theorem xc17_60 : block (columnOK false false xv17 ws radial17) 60 1 = true := by decide +kernel
theorem xc17 : every (columnOK false false xv17 ws radial17) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc17_0 xc17_1 rfl rfl) xc17_2 rfl rfl) xc17_3 rfl rfl) xc17_4 rfl rfl) xc17_5 rfl rfl) xc17_6 rfl rfl) xc17_7 rfl rfl) xc17_8 rfl rfl) xc17_9 rfl rfl) xc17_10 rfl rfl) xc17_11 rfl rfl) xc17_12 rfl rfl) xc17_13 rfl rfl) xc17_14 rfl rfl) xc17_15 rfl rfl) xc17_16 rfl rfl) xc17_17 rfl rfl) xc17_18 rfl rfl) xc17_19 rfl rfl) xc17_20 rfl rfl) xc17_21 rfl rfl) xc17_22 rfl rfl) xc17_23 rfl rfl) xc17_24 rfl rfl) xc17_25 rfl rfl) xc17_26 rfl rfl) xc17_27 rfl rfl) xc17_28 rfl rfl) xc17_29 rfl rfl) xc17_30 rfl rfl) xc17_31 rfl rfl) xc17_32 rfl rfl) xc17_33 rfl rfl) xc17_34 rfl rfl) xc17_35 rfl rfl) xc17_36 rfl rfl) xc17_37 rfl rfl) xc17_38 rfl rfl) xc17_39 rfl rfl) xc17_40 rfl rfl) xc17_41 rfl rfl) xc17_42 rfl rfl) xc17_43 rfl rfl) xc17_44 rfl rfl) xc17_45 rfl rfl) xc17_46 rfl rfl) xc17_47 rfl rfl) xc17_48 rfl rfl) xc17_49 rfl rfl) xc17_50 rfl rfl) xc17_51 rfl rfl) xc17_52 rfl rfl) xc17_53 rfl rfl) xc17_54 rfl rfl) xc17_55 rfl rfl) xc17_56 rfl rfl) xc17_57 rfl rfl) xc17_58 rfl rfl) xc17_59 rfl rfl) xc17_60 rfl rfl)
theorem xl17 : link 514 false false (evenRows (read x17)) xv17 ws radial17 = true :=
  linkFull xt17 xc17 (by decide +kernel)
