import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x94 : Data := xTaylor 94
theorem xr94_0 : block (radChecks 94 x94) 0 80 = true := radBlock_to_block 94 x94 0 80 (by decide +kernel)
theorem xr94_1 : block (radChecks 94 x94) 80 80 = true := radBlock_to_block 94 x94 80 80 (by decide +kernel)
theorem xr94_2 : block (radChecks 94 x94) 160 80 = true := radBlock_to_block 94 x94 160 80 (by decide +kernel)
theorem xr94_3 : block (radChecks 94 x94) 240 80 = true := radBlock_to_block 94 x94 240 80 (by decide +kernel)
theorem xr94_4 : block (radChecks 94 x94) 320 80 = true := radBlock_to_block 94 x94 320 80 (by decide +kernel)
theorem xr94_5 : block (radChecks 94 x94) 400 80 = true := radBlock_to_block 94 x94 400 80 (by decide +kernel)
theorem xr94_6 : block (radChecks 94 x94) 480 80 = true := radBlock_to_block 94 x94 480 80 (by decide +kernel)
theorem xr94_7 : block (radChecks 94 x94) 560 80 = true := radBlock_to_block 94 x94 560 80 (by decide +kernel)
theorem xr94_8 : block (radChecks 94 x94) 640 80 = true := radBlock_to_block 94 x94 640 80 (by decide +kernel)
theorem xr94_9 : block (radChecks 94 x94) 720 80 = true := radBlock_to_block 94 x94 720 80 (by decide +kernel)
theorem xr94_10 : block (radChecks 94 x94) 800 80 = true := radBlock_to_block 94 x94 800 80 (by decide +kernel)
theorem xr94_11 : block (radChecks 94 x94) 880 80 = true := radBlock_to_block 94 x94 880 80 (by decide +kernel)
theorem xr94_12 : block (radChecks 94 x94) 960 65 = true := radBlock_to_block 94 x94 960 65 (by decide +kernel)
theorem xr94 : radialOK (xcell 94) (read x94) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr94_0 xr94_1 rfl rfl) xr94_2 rfl rfl) xr94_3 rfl rfl) xr94_4 rfl rfl) xr94_5 rfl rfl) xr94_6 rfl rfl) xr94_7 rfl rfl) xr94_8 rfl rfl) xr94_9 rfl rfl) xr94_10 rfl rfl) xr94_11 rfl rfl) xr94_12 rfl rfl) (by decide +kernel)

def xv94 : PackedRows := xPacked 94
theorem xt94_0 : block (taylorOK (evenRows (read x94)) xv94) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 0 65 (by decide +kernel)
theorem xt94_1 : block (taylorOK (evenRows (read x94)) xv94) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 65 65 (by decide +kernel)
theorem xt94_2 : block (taylorOK (evenRows (read x94)) xv94) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 130 65 (by decide +kernel)
theorem xt94_3 : block (taylorOK (evenRows (read x94)) xv94) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 195 65 (by decide +kernel)
theorem xt94_4 : block (taylorOK (evenRows (read x94)) xv94) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 260 65 (by decide +kernel)
theorem xt94_5 : block (taylorOK (evenRows (read x94)) xv94) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 325 65 (by decide +kernel)
theorem xt94_6 : block (taylorOK (evenRows (read x94)) xv94) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 390 65 (by decide +kernel)
theorem xt94_7 : block (taylorOK (evenRows (read x94)) xv94) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x94 xv94 455 59 (by decide +kernel)
theorem xt94 : every (taylorOK (evenRows (read x94)) xv94) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt94_0 xt94_1 rfl rfl) xt94_2 rfl rfl) xt94_3 rfl rfl) xt94_4 rfl rfl) xt94_5 rfl rfl) xt94_6 rfl rfl) xt94_7 rfl rfl)
theorem xc94_0 : block (columnOK false false xv94 ws radial94) 0 1 = true := by decide +kernel
theorem xc94_1 : block (columnOK false false xv94 ws radial94) 1 1 = true := by decide +kernel
theorem xc94_2 : block (columnOK false false xv94 ws radial94) 2 1 = true := by decide +kernel
theorem xc94_3 : block (columnOK false false xv94 ws radial94) 3 1 = true := by decide +kernel
theorem xc94_4 : block (columnOK false false xv94 ws radial94) 4 1 = true := by decide +kernel
theorem xc94_5 : block (columnOK false false xv94 ws radial94) 5 1 = true := by decide +kernel
theorem xc94_6 : block (columnOK false false xv94 ws radial94) 6 1 = true := by decide +kernel
theorem xc94_7 : block (columnOK false false xv94 ws radial94) 7 1 = true := by decide +kernel
theorem xc94_8 : block (columnOK false false xv94 ws radial94) 8 1 = true := by decide +kernel
theorem xc94_9 : block (columnOK false false xv94 ws radial94) 9 1 = true := by decide +kernel
theorem xc94_10 : block (columnOK false false xv94 ws radial94) 10 1 = true := by decide +kernel
theorem xc94_11 : block (columnOK false false xv94 ws radial94) 11 1 = true := by decide +kernel
theorem xc94_12 : block (columnOK false false xv94 ws radial94) 12 1 = true := by decide +kernel
theorem xc94_13 : block (columnOK false false xv94 ws radial94) 13 1 = true := by decide +kernel
theorem xc94_14 : block (columnOK false false xv94 ws radial94) 14 1 = true := by decide +kernel
theorem xc94_15 : block (columnOK false false xv94 ws radial94) 15 1 = true := by decide +kernel
theorem xc94_16 : block (columnOK false false xv94 ws radial94) 16 1 = true := by decide +kernel
theorem xc94_17 : block (columnOK false false xv94 ws radial94) 17 1 = true := by decide +kernel
theorem xc94_18 : block (columnOK false false xv94 ws radial94) 18 1 = true := by decide +kernel
theorem xc94_19 : block (columnOK false false xv94 ws radial94) 19 1 = true := by decide +kernel
theorem xc94_20 : block (columnOK false false xv94 ws radial94) 20 1 = true := by decide +kernel
theorem xc94_21 : block (columnOK false false xv94 ws radial94) 21 1 = true := by decide +kernel
theorem xc94_22 : block (columnOK false false xv94 ws radial94) 22 1 = true := by decide +kernel
theorem xc94_23 : block (columnOK false false xv94 ws radial94) 23 1 = true := by decide +kernel
theorem xc94_24 : block (columnOK false false xv94 ws radial94) 24 1 = true := by decide +kernel
theorem xc94_25 : block (columnOK false false xv94 ws radial94) 25 1 = true := by decide +kernel
theorem xc94_26 : block (columnOK false false xv94 ws radial94) 26 1 = true := by decide +kernel
theorem xc94_27 : block (columnOK false false xv94 ws radial94) 27 1 = true := by decide +kernel
theorem xc94_28 : block (columnOK false false xv94 ws radial94) 28 1 = true := by decide +kernel
theorem xc94_29 : block (columnOK false false xv94 ws radial94) 29 1 = true := by decide +kernel
theorem xc94_30 : block (columnOK false false xv94 ws radial94) 30 1 = true := by decide +kernel
theorem xc94_31 : block (columnOK false false xv94 ws radial94) 31 1 = true := by decide +kernel
theorem xc94_32 : block (columnOK false false xv94 ws radial94) 32 1 = true := by decide +kernel
theorem xc94_33 : block (columnOK false false xv94 ws radial94) 33 1 = true := by decide +kernel
theorem xc94_34 : block (columnOK false false xv94 ws radial94) 34 1 = true := by decide +kernel
theorem xc94_35 : block (columnOK false false xv94 ws radial94) 35 1 = true := by decide +kernel
theorem xc94_36 : block (columnOK false false xv94 ws radial94) 36 1 = true := by decide +kernel
theorem xc94_37 : block (columnOK false false xv94 ws radial94) 37 1 = true := by decide +kernel
theorem xc94_38 : block (columnOK false false xv94 ws radial94) 38 1 = true := by decide +kernel
theorem xc94_39 : block (columnOK false false xv94 ws radial94) 39 1 = true := by decide +kernel
theorem xc94_40 : block (columnOK false false xv94 ws radial94) 40 1 = true := by decide +kernel
theorem xc94_41 : block (columnOK false false xv94 ws radial94) 41 1 = true := by decide +kernel
theorem xc94_42 : block (columnOK false false xv94 ws radial94) 42 1 = true := by decide +kernel
theorem xc94_43 : block (columnOK false false xv94 ws radial94) 43 1 = true := by decide +kernel
theorem xc94_44 : block (columnOK false false xv94 ws radial94) 44 1 = true := by decide +kernel
theorem xc94_45 : block (columnOK false false xv94 ws radial94) 45 1 = true := by decide +kernel
theorem xc94_46 : block (columnOK false false xv94 ws radial94) 46 1 = true := by decide +kernel
theorem xc94_47 : block (columnOK false false xv94 ws radial94) 47 1 = true := by decide +kernel
theorem xc94_48 : block (columnOK false false xv94 ws radial94) 48 1 = true := by decide +kernel
theorem xc94_49 : block (columnOK false false xv94 ws radial94) 49 1 = true := by decide +kernel
theorem xc94_50 : block (columnOK false false xv94 ws radial94) 50 1 = true := by decide +kernel
theorem xc94_51 : block (columnOK false false xv94 ws radial94) 51 1 = true := by decide +kernel
theorem xc94_52 : block (columnOK false false xv94 ws radial94) 52 1 = true := by decide +kernel
theorem xc94_53 : block (columnOK false false xv94 ws radial94) 53 1 = true := by decide +kernel
theorem xc94_54 : block (columnOK false false xv94 ws radial94) 54 1 = true := by decide +kernel
theorem xc94_55 : block (columnOK false false xv94 ws radial94) 55 1 = true := by decide +kernel
theorem xc94_56 : block (columnOK false false xv94 ws radial94) 56 1 = true := by decide +kernel
theorem xc94_57 : block (columnOK false false xv94 ws radial94) 57 1 = true := by decide +kernel
theorem xc94_58 : block (columnOK false false xv94 ws radial94) 58 1 = true := by decide +kernel
theorem xc94_59 : block (columnOK false false xv94 ws radial94) 59 1 = true := by decide +kernel
theorem xc94_60 : block (columnOK false false xv94 ws radial94) 60 1 = true := by decide +kernel
theorem xc94 : every (columnOK false false xv94 ws radial94) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc94_0 xc94_1 rfl rfl) xc94_2 rfl rfl) xc94_3 rfl rfl) xc94_4 rfl rfl) xc94_5 rfl rfl) xc94_6 rfl rfl) xc94_7 rfl rfl) xc94_8 rfl rfl) xc94_9 rfl rfl) xc94_10 rfl rfl) xc94_11 rfl rfl) xc94_12 rfl rfl) xc94_13 rfl rfl) xc94_14 rfl rfl) xc94_15 rfl rfl) xc94_16 rfl rfl) xc94_17 rfl rfl) xc94_18 rfl rfl) xc94_19 rfl rfl) xc94_20 rfl rfl) xc94_21 rfl rfl) xc94_22 rfl rfl) xc94_23 rfl rfl) xc94_24 rfl rfl) xc94_25 rfl rfl) xc94_26 rfl rfl) xc94_27 rfl rfl) xc94_28 rfl rfl) xc94_29 rfl rfl) xc94_30 rfl rfl) xc94_31 rfl rfl) xc94_32 rfl rfl) xc94_33 rfl rfl) xc94_34 rfl rfl) xc94_35 rfl rfl) xc94_36 rfl rfl) xc94_37 rfl rfl) xc94_38 rfl rfl) xc94_39 rfl rfl) xc94_40 rfl rfl) xc94_41 rfl rfl) xc94_42 rfl rfl) xc94_43 rfl rfl) xc94_44 rfl rfl) xc94_45 rfl rfl) xc94_46 rfl rfl) xc94_47 rfl rfl) xc94_48 rfl rfl) xc94_49 rfl rfl) xc94_50 rfl rfl) xc94_51 rfl rfl) xc94_52 rfl rfl) xc94_53 rfl rfl) xc94_54 rfl rfl) xc94_55 rfl rfl) xc94_56 rfl rfl) xc94_57 rfl rfl) xc94_58 rfl rfl) xc94_59 rfl rfl) xc94_60 rfl rfl)
theorem xl94 : link 514 false false (evenRows (read x94)) xv94 ws radial94 = true :=
  linkFull xt94 xc94 (by decide +kernel)
