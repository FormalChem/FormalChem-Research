import Stage8Universal.D512.Core.AxesD512_7
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x71 : Data := xTaylor 71
theorem xr71_0 : block (radChecks 71 x71) 0 80 = true := radBlock_to_block 71 x71 0 80 (by decide +kernel)
theorem xr71_1 : block (radChecks 71 x71) 80 80 = true := radBlock_to_block 71 x71 80 80 (by decide +kernel)
theorem xr71_2 : block (radChecks 71 x71) 160 80 = true := radBlock_to_block 71 x71 160 80 (by decide +kernel)
theorem xr71_3 : block (radChecks 71 x71) 240 80 = true := radBlock_to_block 71 x71 240 80 (by decide +kernel)
theorem xr71_4 : block (radChecks 71 x71) 320 80 = true := radBlock_to_block 71 x71 320 80 (by decide +kernel)
theorem xr71_5 : block (radChecks 71 x71) 400 80 = true := radBlock_to_block 71 x71 400 80 (by decide +kernel)
theorem xr71_6 : block (radChecks 71 x71) 480 80 = true := radBlock_to_block 71 x71 480 80 (by decide +kernel)
theorem xr71_7 : block (radChecks 71 x71) 560 80 = true := radBlock_to_block 71 x71 560 80 (by decide +kernel)
theorem xr71_8 : block (radChecks 71 x71) 640 80 = true := radBlock_to_block 71 x71 640 80 (by decide +kernel)
theorem xr71_9 : block (radChecks 71 x71) 720 80 = true := radBlock_to_block 71 x71 720 80 (by decide +kernel)
theorem xr71_10 : block (radChecks 71 x71) 800 80 = true := radBlock_to_block 71 x71 800 80 (by decide +kernel)
theorem xr71_11 : block (radChecks 71 x71) 880 80 = true := radBlock_to_block 71 x71 880 80 (by decide +kernel)
theorem xr71_12 : block (radChecks 71 x71) 960 65 = true := radBlock_to_block 71 x71 960 65 (by decide +kernel)
theorem xr71 : radialOK (xcell 71) (read x71) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr71_0 xr71_1 rfl rfl) xr71_2 rfl rfl) xr71_3 rfl rfl) xr71_4 rfl rfl) xr71_5 rfl rfl) xr71_6 rfl rfl) xr71_7 rfl rfl) xr71_8 rfl rfl) xr71_9 rfl rfl) xr71_10 rfl rfl) xr71_11 rfl rfl) xr71_12 rfl rfl) (by decide +kernel)

def xv71 : PackedRows := xPacked 71
theorem xt71_0 : block (taylorOK (evenRows (read x71)) xv71) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 0 65 (by decide +kernel)
theorem xt71_1 : block (taylorOK (evenRows (read x71)) xv71) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 65 65 (by decide +kernel)
theorem xt71_2 : block (taylorOK (evenRows (read x71)) xv71) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 130 65 (by decide +kernel)
theorem xt71_3 : block (taylorOK (evenRows (read x71)) xv71) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 195 65 (by decide +kernel)
theorem xt71_4 : block (taylorOK (evenRows (read x71)) xv71) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 260 65 (by decide +kernel)
theorem xt71_5 : block (taylorOK (evenRows (read x71)) xv71) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 325 65 (by decide +kernel)
theorem xt71_6 : block (taylorOK (evenRows (read x71)) xv71) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 390 65 (by decide +kernel)
theorem xt71_7 : block (taylorOK (evenRows (read x71)) xv71) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x71 xv71 455 59 (by decide +kernel)
theorem xt71 : every (taylorOK (evenRows (read x71)) xv71) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt71_0 xt71_1 rfl rfl) xt71_2 rfl rfl) xt71_3 rfl rfl) xt71_4 rfl rfl) xt71_5 rfl rfl) xt71_6 rfl rfl) xt71_7 rfl rfl)
theorem xc71_0 : block (columnOK false false xv71 ws radial71) 0 1 = true := by decide +kernel
theorem xc71_1 : block (columnOK false false xv71 ws radial71) 1 1 = true := by decide +kernel
theorem xc71_2 : block (columnOK false false xv71 ws radial71) 2 1 = true := by decide +kernel
theorem xc71_3 : block (columnOK false false xv71 ws radial71) 3 1 = true := by decide +kernel
theorem xc71_4 : block (columnOK false false xv71 ws radial71) 4 1 = true := by decide +kernel
theorem xc71_5 : block (columnOK false false xv71 ws radial71) 5 1 = true := by decide +kernel
theorem xc71_6 : block (columnOK false false xv71 ws radial71) 6 1 = true := by decide +kernel
theorem xc71_7 : block (columnOK false false xv71 ws radial71) 7 1 = true := by decide +kernel
theorem xc71_8 : block (columnOK false false xv71 ws radial71) 8 1 = true := by decide +kernel
theorem xc71_9 : block (columnOK false false xv71 ws radial71) 9 1 = true := by decide +kernel
theorem xc71_10 : block (columnOK false false xv71 ws radial71) 10 1 = true := by decide +kernel
theorem xc71_11 : block (columnOK false false xv71 ws radial71) 11 1 = true := by decide +kernel
theorem xc71_12 : block (columnOK false false xv71 ws radial71) 12 1 = true := by decide +kernel
theorem xc71_13 : block (columnOK false false xv71 ws radial71) 13 1 = true := by decide +kernel
theorem xc71_14 : block (columnOK false false xv71 ws radial71) 14 1 = true := by decide +kernel
theorem xc71_15 : block (columnOK false false xv71 ws radial71) 15 1 = true := by decide +kernel
theorem xc71_16 : block (columnOK false false xv71 ws radial71) 16 1 = true := by decide +kernel
theorem xc71_17 : block (columnOK false false xv71 ws radial71) 17 1 = true := by decide +kernel
theorem xc71_18 : block (columnOK false false xv71 ws radial71) 18 1 = true := by decide +kernel
theorem xc71_19 : block (columnOK false false xv71 ws radial71) 19 1 = true := by decide +kernel
theorem xc71_20 : block (columnOK false false xv71 ws radial71) 20 1 = true := by decide +kernel
theorem xc71_21 : block (columnOK false false xv71 ws radial71) 21 1 = true := by decide +kernel
theorem xc71_22 : block (columnOK false false xv71 ws radial71) 22 1 = true := by decide +kernel
theorem xc71_23 : block (columnOK false false xv71 ws radial71) 23 1 = true := by decide +kernel
theorem xc71_24 : block (columnOK false false xv71 ws radial71) 24 1 = true := by decide +kernel
theorem xc71_25 : block (columnOK false false xv71 ws radial71) 25 1 = true := by decide +kernel
theorem xc71_26 : block (columnOK false false xv71 ws radial71) 26 1 = true := by decide +kernel
theorem xc71_27 : block (columnOK false false xv71 ws radial71) 27 1 = true := by decide +kernel
theorem xc71_28 : block (columnOK false false xv71 ws radial71) 28 1 = true := by decide +kernel
theorem xc71_29 : block (columnOK false false xv71 ws radial71) 29 1 = true := by decide +kernel
theorem xc71_30 : block (columnOK false false xv71 ws radial71) 30 1 = true := by decide +kernel
theorem xc71_31 : block (columnOK false false xv71 ws radial71) 31 1 = true := by decide +kernel
theorem xc71_32 : block (columnOK false false xv71 ws radial71) 32 1 = true := by decide +kernel
theorem xc71_33 : block (columnOK false false xv71 ws radial71) 33 1 = true := by decide +kernel
theorem xc71_34 : block (columnOK false false xv71 ws radial71) 34 1 = true := by decide +kernel
theorem xc71_35 : block (columnOK false false xv71 ws radial71) 35 1 = true := by decide +kernel
theorem xc71_36 : block (columnOK false false xv71 ws radial71) 36 1 = true := by decide +kernel
theorem xc71_37 : block (columnOK false false xv71 ws radial71) 37 1 = true := by decide +kernel
theorem xc71_38 : block (columnOK false false xv71 ws radial71) 38 1 = true := by decide +kernel
theorem xc71_39 : block (columnOK false false xv71 ws radial71) 39 1 = true := by decide +kernel
theorem xc71_40 : block (columnOK false false xv71 ws radial71) 40 1 = true := by decide +kernel
theorem xc71_41 : block (columnOK false false xv71 ws radial71) 41 1 = true := by decide +kernel
theorem xc71_42 : block (columnOK false false xv71 ws radial71) 42 1 = true := by decide +kernel
theorem xc71_43 : block (columnOK false false xv71 ws radial71) 43 1 = true := by decide +kernel
theorem xc71_44 : block (columnOK false false xv71 ws radial71) 44 1 = true := by decide +kernel
theorem xc71_45 : block (columnOK false false xv71 ws radial71) 45 1 = true := by decide +kernel
theorem xc71_46 : block (columnOK false false xv71 ws radial71) 46 1 = true := by decide +kernel
theorem xc71_47 : block (columnOK false false xv71 ws radial71) 47 1 = true := by decide +kernel
theorem xc71_48 : block (columnOK false false xv71 ws radial71) 48 1 = true := by decide +kernel
theorem xc71_49 : block (columnOK false false xv71 ws radial71) 49 1 = true := by decide +kernel
theorem xc71_50 : block (columnOK false false xv71 ws radial71) 50 1 = true := by decide +kernel
theorem xc71_51 : block (columnOK false false xv71 ws radial71) 51 1 = true := by decide +kernel
theorem xc71_52 : block (columnOK false false xv71 ws radial71) 52 1 = true := by decide +kernel
theorem xc71_53 : block (columnOK false false xv71 ws radial71) 53 1 = true := by decide +kernel
theorem xc71_54 : block (columnOK false false xv71 ws radial71) 54 1 = true := by decide +kernel
theorem xc71_55 : block (columnOK false false xv71 ws radial71) 55 1 = true := by decide +kernel
theorem xc71_56 : block (columnOK false false xv71 ws radial71) 56 1 = true := by decide +kernel
theorem xc71_57 : block (columnOK false false xv71 ws radial71) 57 1 = true := by decide +kernel
theorem xc71_58 : block (columnOK false false xv71 ws radial71) 58 1 = true := by decide +kernel
theorem xc71_59 : block (columnOK false false xv71 ws radial71) 59 1 = true := by decide +kernel
theorem xc71_60 : block (columnOK false false xv71 ws radial71) 60 1 = true := by decide +kernel
theorem xc71 : every (columnOK false false xv71 ws radial71) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc71_0 xc71_1 rfl rfl) xc71_2 rfl rfl) xc71_3 rfl rfl) xc71_4 rfl rfl) xc71_5 rfl rfl) xc71_6 rfl rfl) xc71_7 rfl rfl) xc71_8 rfl rfl) xc71_9 rfl rfl) xc71_10 rfl rfl) xc71_11 rfl rfl) xc71_12 rfl rfl) xc71_13 rfl rfl) xc71_14 rfl rfl) xc71_15 rfl rfl) xc71_16 rfl rfl) xc71_17 rfl rfl) xc71_18 rfl rfl) xc71_19 rfl rfl) xc71_20 rfl rfl) xc71_21 rfl rfl) xc71_22 rfl rfl) xc71_23 rfl rfl) xc71_24 rfl rfl) xc71_25 rfl rfl) xc71_26 rfl rfl) xc71_27 rfl rfl) xc71_28 rfl rfl) xc71_29 rfl rfl) xc71_30 rfl rfl) xc71_31 rfl rfl) xc71_32 rfl rfl) xc71_33 rfl rfl) xc71_34 rfl rfl) xc71_35 rfl rfl) xc71_36 rfl rfl) xc71_37 rfl rfl) xc71_38 rfl rfl) xc71_39 rfl rfl) xc71_40 rfl rfl) xc71_41 rfl rfl) xc71_42 rfl rfl) xc71_43 rfl rfl) xc71_44 rfl rfl) xc71_45 rfl rfl) xc71_46 rfl rfl) xc71_47 rfl rfl) xc71_48 rfl rfl) xc71_49 rfl rfl) xc71_50 rfl rfl) xc71_51 rfl rfl) xc71_52 rfl rfl) xc71_53 rfl rfl) xc71_54 rfl rfl) xc71_55 rfl rfl) xc71_56 rfl rfl) xc71_57 rfl rfl) xc71_58 rfl rfl) xc71_59 rfl rfl) xc71_60 rfl rfl)
theorem xl71 : link 514 false false (evenRows (read x71)) xv71 ws radial71 = true :=
  linkFull xt71 xc71 (by decide +kernel)
