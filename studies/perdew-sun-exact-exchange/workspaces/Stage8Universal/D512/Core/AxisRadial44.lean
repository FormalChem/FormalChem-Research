import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x44 : Data := xTaylor 44
theorem xr44_0 : block (radChecks 44 x44) 0 80 = true := radBlock_to_block 44 x44 0 80 (by decide +kernel)
theorem xr44_1 : block (radChecks 44 x44) 80 80 = true := radBlock_to_block 44 x44 80 80 (by decide +kernel)
theorem xr44_2 : block (radChecks 44 x44) 160 80 = true := radBlock_to_block 44 x44 160 80 (by decide +kernel)
theorem xr44_3 : block (radChecks 44 x44) 240 80 = true := radBlock_to_block 44 x44 240 80 (by decide +kernel)
theorem xr44_4 : block (radChecks 44 x44) 320 80 = true := radBlock_to_block 44 x44 320 80 (by decide +kernel)
theorem xr44_5 : block (radChecks 44 x44) 400 80 = true := radBlock_to_block 44 x44 400 80 (by decide +kernel)
theorem xr44_6 : block (radChecks 44 x44) 480 80 = true := radBlock_to_block 44 x44 480 80 (by decide +kernel)
theorem xr44_7 : block (radChecks 44 x44) 560 80 = true := radBlock_to_block 44 x44 560 80 (by decide +kernel)
theorem xr44_8 : block (radChecks 44 x44) 640 80 = true := radBlock_to_block 44 x44 640 80 (by decide +kernel)
theorem xr44_9 : block (radChecks 44 x44) 720 80 = true := radBlock_to_block 44 x44 720 80 (by decide +kernel)
theorem xr44_10 : block (radChecks 44 x44) 800 80 = true := radBlock_to_block 44 x44 800 80 (by decide +kernel)
theorem xr44_11 : block (radChecks 44 x44) 880 80 = true := radBlock_to_block 44 x44 880 80 (by decide +kernel)
theorem xr44_12 : block (radChecks 44 x44) 960 65 = true := radBlock_to_block 44 x44 960 65 (by decide +kernel)
theorem xr44 : radialOK (xcell 44) (read x44) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr44_0 xr44_1 rfl rfl) xr44_2 rfl rfl) xr44_3 rfl rfl) xr44_4 rfl rfl) xr44_5 rfl rfl) xr44_6 rfl rfl) xr44_7 rfl rfl) xr44_8 rfl rfl) xr44_9 rfl rfl) xr44_10 rfl rfl) xr44_11 rfl rfl) xr44_12 rfl rfl) (by decide +kernel)

def xv44 : PackedRows := xPacked 44
theorem xt44_0 : block (taylorOK (evenRows (read x44)) xv44) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 0 65 (by decide +kernel)
theorem xt44_1 : block (taylorOK (evenRows (read x44)) xv44) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 65 65 (by decide +kernel)
theorem xt44_2 : block (taylorOK (evenRows (read x44)) xv44) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 130 65 (by decide +kernel)
theorem xt44_3 : block (taylorOK (evenRows (read x44)) xv44) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 195 65 (by decide +kernel)
theorem xt44_4 : block (taylorOK (evenRows (read x44)) xv44) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 260 65 (by decide +kernel)
theorem xt44_5 : block (taylorOK (evenRows (read x44)) xv44) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 325 65 (by decide +kernel)
theorem xt44_6 : block (taylorOK (evenRows (read x44)) xv44) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 390 65 (by decide +kernel)
theorem xt44_7 : block (taylorOK (evenRows (read x44)) xv44) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x44 xv44 455 59 (by decide +kernel)
theorem xt44 : every (taylorOK (evenRows (read x44)) xv44) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt44_0 xt44_1 rfl rfl) xt44_2 rfl rfl) xt44_3 rfl rfl) xt44_4 rfl rfl) xt44_5 rfl rfl) xt44_6 rfl rfl) xt44_7 rfl rfl)
theorem xc44_0 : block (columnOK false false xv44 ws radial44) 0 1 = true := by decide +kernel
theorem xc44_1 : block (columnOK false false xv44 ws radial44) 1 1 = true := by decide +kernel
theorem xc44_2 : block (columnOK false false xv44 ws radial44) 2 1 = true := by decide +kernel
theorem xc44_3 : block (columnOK false false xv44 ws radial44) 3 1 = true := by decide +kernel
theorem xc44_4 : block (columnOK false false xv44 ws radial44) 4 1 = true := by decide +kernel
theorem xc44_5 : block (columnOK false false xv44 ws radial44) 5 1 = true := by decide +kernel
theorem xc44_6 : block (columnOK false false xv44 ws radial44) 6 1 = true := by decide +kernel
theorem xc44_7 : block (columnOK false false xv44 ws radial44) 7 1 = true := by decide +kernel
theorem xc44_8 : block (columnOK false false xv44 ws radial44) 8 1 = true := by decide +kernel
theorem xc44_9 : block (columnOK false false xv44 ws radial44) 9 1 = true := by decide +kernel
theorem xc44_10 : block (columnOK false false xv44 ws radial44) 10 1 = true := by decide +kernel
theorem xc44_11 : block (columnOK false false xv44 ws radial44) 11 1 = true := by decide +kernel
theorem xc44_12 : block (columnOK false false xv44 ws radial44) 12 1 = true := by decide +kernel
theorem xc44_13 : block (columnOK false false xv44 ws radial44) 13 1 = true := by decide +kernel
theorem xc44_14 : block (columnOK false false xv44 ws radial44) 14 1 = true := by decide +kernel
theorem xc44_15 : block (columnOK false false xv44 ws radial44) 15 1 = true := by decide +kernel
theorem xc44_16 : block (columnOK false false xv44 ws radial44) 16 1 = true := by decide +kernel
theorem xc44_17 : block (columnOK false false xv44 ws radial44) 17 1 = true := by decide +kernel
theorem xc44_18 : block (columnOK false false xv44 ws radial44) 18 1 = true := by decide +kernel
theorem xc44_19 : block (columnOK false false xv44 ws radial44) 19 1 = true := by decide +kernel
theorem xc44_20 : block (columnOK false false xv44 ws radial44) 20 1 = true := by decide +kernel
theorem xc44_21 : block (columnOK false false xv44 ws radial44) 21 1 = true := by decide +kernel
theorem xc44_22 : block (columnOK false false xv44 ws radial44) 22 1 = true := by decide +kernel
theorem xc44_23 : block (columnOK false false xv44 ws radial44) 23 1 = true := by decide +kernel
theorem xc44_24 : block (columnOK false false xv44 ws radial44) 24 1 = true := by decide +kernel
theorem xc44_25 : block (columnOK false false xv44 ws radial44) 25 1 = true := by decide +kernel
theorem xc44_26 : block (columnOK false false xv44 ws radial44) 26 1 = true := by decide +kernel
theorem xc44_27 : block (columnOK false false xv44 ws radial44) 27 1 = true := by decide +kernel
theorem xc44_28 : block (columnOK false false xv44 ws radial44) 28 1 = true := by decide +kernel
theorem xc44_29 : block (columnOK false false xv44 ws radial44) 29 1 = true := by decide +kernel
theorem xc44_30 : block (columnOK false false xv44 ws radial44) 30 1 = true := by decide +kernel
theorem xc44_31 : block (columnOK false false xv44 ws radial44) 31 1 = true := by decide +kernel
theorem xc44_32 : block (columnOK false false xv44 ws radial44) 32 1 = true := by decide +kernel
theorem xc44_33 : block (columnOK false false xv44 ws radial44) 33 1 = true := by decide +kernel
theorem xc44_34 : block (columnOK false false xv44 ws radial44) 34 1 = true := by decide +kernel
theorem xc44_35 : block (columnOK false false xv44 ws radial44) 35 1 = true := by decide +kernel
theorem xc44_36 : block (columnOK false false xv44 ws radial44) 36 1 = true := by decide +kernel
theorem xc44_37 : block (columnOK false false xv44 ws radial44) 37 1 = true := by decide +kernel
theorem xc44_38 : block (columnOK false false xv44 ws radial44) 38 1 = true := by decide +kernel
theorem xc44_39 : block (columnOK false false xv44 ws radial44) 39 1 = true := by decide +kernel
theorem xc44_40 : block (columnOK false false xv44 ws radial44) 40 1 = true := by decide +kernel
theorem xc44_41 : block (columnOK false false xv44 ws radial44) 41 1 = true := by decide +kernel
theorem xc44_42 : block (columnOK false false xv44 ws radial44) 42 1 = true := by decide +kernel
theorem xc44_43 : block (columnOK false false xv44 ws radial44) 43 1 = true := by decide +kernel
theorem xc44_44 : block (columnOK false false xv44 ws radial44) 44 1 = true := by decide +kernel
theorem xc44_45 : block (columnOK false false xv44 ws radial44) 45 1 = true := by decide +kernel
theorem xc44_46 : block (columnOK false false xv44 ws radial44) 46 1 = true := by decide +kernel
theorem xc44_47 : block (columnOK false false xv44 ws radial44) 47 1 = true := by decide +kernel
theorem xc44_48 : block (columnOK false false xv44 ws radial44) 48 1 = true := by decide +kernel
theorem xc44_49 : block (columnOK false false xv44 ws radial44) 49 1 = true := by decide +kernel
theorem xc44_50 : block (columnOK false false xv44 ws radial44) 50 1 = true := by decide +kernel
theorem xc44_51 : block (columnOK false false xv44 ws radial44) 51 1 = true := by decide +kernel
theorem xc44_52 : block (columnOK false false xv44 ws radial44) 52 1 = true := by decide +kernel
theorem xc44_53 : block (columnOK false false xv44 ws radial44) 53 1 = true := by decide +kernel
theorem xc44_54 : block (columnOK false false xv44 ws radial44) 54 1 = true := by decide +kernel
theorem xc44_55 : block (columnOK false false xv44 ws radial44) 55 1 = true := by decide +kernel
theorem xc44_56 : block (columnOK false false xv44 ws radial44) 56 1 = true := by decide +kernel
theorem xc44_57 : block (columnOK false false xv44 ws radial44) 57 1 = true := by decide +kernel
theorem xc44_58 : block (columnOK false false xv44 ws radial44) 58 1 = true := by decide +kernel
theorem xc44_59 : block (columnOK false false xv44 ws radial44) 59 1 = true := by decide +kernel
theorem xc44_60 : block (columnOK false false xv44 ws radial44) 60 1 = true := by decide +kernel
theorem xc44 : every (columnOK false false xv44 ws radial44) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc44_0 xc44_1 rfl rfl) xc44_2 rfl rfl) xc44_3 rfl rfl) xc44_4 rfl rfl) xc44_5 rfl rfl) xc44_6 rfl rfl) xc44_7 rfl rfl) xc44_8 rfl rfl) xc44_9 rfl rfl) xc44_10 rfl rfl) xc44_11 rfl rfl) xc44_12 rfl rfl) xc44_13 rfl rfl) xc44_14 rfl rfl) xc44_15 rfl rfl) xc44_16 rfl rfl) xc44_17 rfl rfl) xc44_18 rfl rfl) xc44_19 rfl rfl) xc44_20 rfl rfl) xc44_21 rfl rfl) xc44_22 rfl rfl) xc44_23 rfl rfl) xc44_24 rfl rfl) xc44_25 rfl rfl) xc44_26 rfl rfl) xc44_27 rfl rfl) xc44_28 rfl rfl) xc44_29 rfl rfl) xc44_30 rfl rfl) xc44_31 rfl rfl) xc44_32 rfl rfl) xc44_33 rfl rfl) xc44_34 rfl rfl) xc44_35 rfl rfl) xc44_36 rfl rfl) xc44_37 rfl rfl) xc44_38 rfl rfl) xc44_39 rfl rfl) xc44_40 rfl rfl) xc44_41 rfl rfl) xc44_42 rfl rfl) xc44_43 rfl rfl) xc44_44 rfl rfl) xc44_45 rfl rfl) xc44_46 rfl rfl) xc44_47 rfl rfl) xc44_48 rfl rfl) xc44_49 rfl rfl) xc44_50 rfl rfl) xc44_51 rfl rfl) xc44_52 rfl rfl) xc44_53 rfl rfl) xc44_54 rfl rfl) xc44_55 rfl rfl) xc44_56 rfl rfl) xc44_57 rfl rfl) xc44_58 rfl rfl) xc44_59 rfl rfl) xc44_60 rfl rfl)
theorem xl44 : link 514 false false (evenRows (read x44)) xv44 ws radial44 = true :=
  linkFull xt44 xc44 (by decide +kernel)
