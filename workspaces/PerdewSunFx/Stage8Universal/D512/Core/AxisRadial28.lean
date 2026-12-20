import Stage8Universal.D512.Core.AxesD512_28
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x28 : Data := xTaylor 28
theorem xr28_0 : block (radChecks 28 x28) 0 80 = true := radBlock_to_block 28 x28 0 80 (by decide +kernel)
theorem xr28_1 : block (radChecks 28 x28) 80 80 = true := radBlock_to_block 28 x28 80 80 (by decide +kernel)
theorem xr28_2 : block (radChecks 28 x28) 160 80 = true := radBlock_to_block 28 x28 160 80 (by decide +kernel)
theorem xr28_3 : block (radChecks 28 x28) 240 80 = true := radBlock_to_block 28 x28 240 80 (by decide +kernel)
theorem xr28_4 : block (radChecks 28 x28) 320 80 = true := radBlock_to_block 28 x28 320 80 (by decide +kernel)
theorem xr28_5 : block (radChecks 28 x28) 400 80 = true := radBlock_to_block 28 x28 400 80 (by decide +kernel)
theorem xr28_6 : block (radChecks 28 x28) 480 80 = true := radBlock_to_block 28 x28 480 80 (by decide +kernel)
theorem xr28_7 : block (radChecks 28 x28) 560 80 = true := radBlock_to_block 28 x28 560 80 (by decide +kernel)
theorem xr28_8 : block (radChecks 28 x28) 640 80 = true := radBlock_to_block 28 x28 640 80 (by decide +kernel)
theorem xr28_9 : block (radChecks 28 x28) 720 80 = true := radBlock_to_block 28 x28 720 80 (by decide +kernel)
theorem xr28_10 : block (radChecks 28 x28) 800 80 = true := radBlock_to_block 28 x28 800 80 (by decide +kernel)
theorem xr28_11 : block (radChecks 28 x28) 880 80 = true := radBlock_to_block 28 x28 880 80 (by decide +kernel)
theorem xr28_12 : block (radChecks 28 x28) 960 65 = true := radBlock_to_block 28 x28 960 65 (by decide +kernel)
theorem xr28 : radialOK (xcell 28) (read x28) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr28_0 xr28_1 rfl rfl) xr28_2 rfl rfl) xr28_3 rfl rfl) xr28_4 rfl rfl) xr28_5 rfl rfl) xr28_6 rfl rfl) xr28_7 rfl rfl) xr28_8 rfl rfl) xr28_9 rfl rfl) xr28_10 rfl rfl) xr28_11 rfl rfl) xr28_12 rfl rfl) (by decide +kernel)

def xv28 : PackedRows := xPacked 28
theorem xt28_0 : block (taylorOK (evenRows (read x28)) xv28) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 0 65 (by decide +kernel)
theorem xt28_1 : block (taylorOK (evenRows (read x28)) xv28) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 65 65 (by decide +kernel)
theorem xt28_2 : block (taylorOK (evenRows (read x28)) xv28) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 130 65 (by decide +kernel)
theorem xt28_3 : block (taylorOK (evenRows (read x28)) xv28) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 195 65 (by decide +kernel)
theorem xt28_4 : block (taylorOK (evenRows (read x28)) xv28) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 260 65 (by decide +kernel)
theorem xt28_5 : block (taylorOK (evenRows (read x28)) xv28) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 325 65 (by decide +kernel)
theorem xt28_6 : block (taylorOK (evenRows (read x28)) xv28) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 390 65 (by decide +kernel)
theorem xt28_7 : block (taylorOK (evenRows (read x28)) xv28) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x28 xv28 455 59 (by decide +kernel)
theorem xt28 : every (taylorOK (evenRows (read x28)) xv28) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt28_0 xt28_1 rfl rfl) xt28_2 rfl rfl) xt28_3 rfl rfl) xt28_4 rfl rfl) xt28_5 rfl rfl) xt28_6 rfl rfl) xt28_7 rfl rfl)
theorem xc28_0 : block (columnOK false false xv28 ws radial28) 0 1 = true := by decide +kernel
theorem xc28_1 : block (columnOK false false xv28 ws radial28) 1 1 = true := by decide +kernel
theorem xc28_2 : block (columnOK false false xv28 ws radial28) 2 1 = true := by decide +kernel
theorem xc28_3 : block (columnOK false false xv28 ws radial28) 3 1 = true := by decide +kernel
theorem xc28_4 : block (columnOK false false xv28 ws radial28) 4 1 = true := by decide +kernel
theorem xc28_5 : block (columnOK false false xv28 ws radial28) 5 1 = true := by decide +kernel
theorem xc28_6 : block (columnOK false false xv28 ws radial28) 6 1 = true := by decide +kernel
theorem xc28_7 : block (columnOK false false xv28 ws radial28) 7 1 = true := by decide +kernel
theorem xc28_8 : block (columnOK false false xv28 ws radial28) 8 1 = true := by decide +kernel
theorem xc28_9 : block (columnOK false false xv28 ws radial28) 9 1 = true := by decide +kernel
theorem xc28_10 : block (columnOK false false xv28 ws radial28) 10 1 = true := by decide +kernel
theorem xc28_11 : block (columnOK false false xv28 ws radial28) 11 1 = true := by decide +kernel
theorem xc28_12 : block (columnOK false false xv28 ws radial28) 12 1 = true := by decide +kernel
theorem xc28_13 : block (columnOK false false xv28 ws radial28) 13 1 = true := by decide +kernel
theorem xc28_14 : block (columnOK false false xv28 ws radial28) 14 1 = true := by decide +kernel
theorem xc28_15 : block (columnOK false false xv28 ws radial28) 15 1 = true := by decide +kernel
theorem xc28_16 : block (columnOK false false xv28 ws radial28) 16 1 = true := by decide +kernel
theorem xc28_17 : block (columnOK false false xv28 ws radial28) 17 1 = true := by decide +kernel
theorem xc28_18 : block (columnOK false false xv28 ws radial28) 18 1 = true := by decide +kernel
theorem xc28_19 : block (columnOK false false xv28 ws radial28) 19 1 = true := by decide +kernel
theorem xc28_20 : block (columnOK false false xv28 ws radial28) 20 1 = true := by decide +kernel
theorem xc28_21 : block (columnOK false false xv28 ws radial28) 21 1 = true := by decide +kernel
theorem xc28_22 : block (columnOK false false xv28 ws radial28) 22 1 = true := by decide +kernel
theorem xc28_23 : block (columnOK false false xv28 ws radial28) 23 1 = true := by decide +kernel
theorem xc28_24 : block (columnOK false false xv28 ws radial28) 24 1 = true := by decide +kernel
theorem xc28_25 : block (columnOK false false xv28 ws radial28) 25 1 = true := by decide +kernel
theorem xc28_26 : block (columnOK false false xv28 ws radial28) 26 1 = true := by decide +kernel
theorem xc28_27 : block (columnOK false false xv28 ws radial28) 27 1 = true := by decide +kernel
theorem xc28_28 : block (columnOK false false xv28 ws radial28) 28 1 = true := by decide +kernel
theorem xc28_29 : block (columnOK false false xv28 ws radial28) 29 1 = true := by decide +kernel
theorem xc28_30 : block (columnOK false false xv28 ws radial28) 30 1 = true := by decide +kernel
theorem xc28_31 : block (columnOK false false xv28 ws radial28) 31 1 = true := by decide +kernel
theorem xc28_32 : block (columnOK false false xv28 ws radial28) 32 1 = true := by decide +kernel
theorem xc28_33 : block (columnOK false false xv28 ws radial28) 33 1 = true := by decide +kernel
theorem xc28_34 : block (columnOK false false xv28 ws radial28) 34 1 = true := by decide +kernel
theorem xc28_35 : block (columnOK false false xv28 ws radial28) 35 1 = true := by decide +kernel
theorem xc28_36 : block (columnOK false false xv28 ws radial28) 36 1 = true := by decide +kernel
theorem xc28_37 : block (columnOK false false xv28 ws radial28) 37 1 = true := by decide +kernel
theorem xc28_38 : block (columnOK false false xv28 ws radial28) 38 1 = true := by decide +kernel
theorem xc28_39 : block (columnOK false false xv28 ws radial28) 39 1 = true := by decide +kernel
theorem xc28_40 : block (columnOK false false xv28 ws radial28) 40 1 = true := by decide +kernel
theorem xc28_41 : block (columnOK false false xv28 ws radial28) 41 1 = true := by decide +kernel
theorem xc28_42 : block (columnOK false false xv28 ws radial28) 42 1 = true := by decide +kernel
theorem xc28_43 : block (columnOK false false xv28 ws radial28) 43 1 = true := by decide +kernel
theorem xc28_44 : block (columnOK false false xv28 ws radial28) 44 1 = true := by decide +kernel
theorem xc28_45 : block (columnOK false false xv28 ws radial28) 45 1 = true := by decide +kernel
theorem xc28_46 : block (columnOK false false xv28 ws radial28) 46 1 = true := by decide +kernel
theorem xc28_47 : block (columnOK false false xv28 ws radial28) 47 1 = true := by decide +kernel
theorem xc28_48 : block (columnOK false false xv28 ws radial28) 48 1 = true := by decide +kernel
theorem xc28_49 : block (columnOK false false xv28 ws radial28) 49 1 = true := by decide +kernel
theorem xc28_50 : block (columnOK false false xv28 ws radial28) 50 1 = true := by decide +kernel
theorem xc28_51 : block (columnOK false false xv28 ws radial28) 51 1 = true := by decide +kernel
theorem xc28_52 : block (columnOK false false xv28 ws radial28) 52 1 = true := by decide +kernel
theorem xc28_53 : block (columnOK false false xv28 ws radial28) 53 1 = true := by decide +kernel
theorem xc28_54 : block (columnOK false false xv28 ws radial28) 54 1 = true := by decide +kernel
theorem xc28_55 : block (columnOK false false xv28 ws radial28) 55 1 = true := by decide +kernel
theorem xc28_56 : block (columnOK false false xv28 ws radial28) 56 1 = true := by decide +kernel
theorem xc28_57 : block (columnOK false false xv28 ws radial28) 57 1 = true := by decide +kernel
theorem xc28_58 : block (columnOK false false xv28 ws radial28) 58 1 = true := by decide +kernel
theorem xc28_59 : block (columnOK false false xv28 ws radial28) 59 1 = true := by decide +kernel
theorem xc28_60 : block (columnOK false false xv28 ws radial28) 60 1 = true := by decide +kernel
theorem xc28 : every (columnOK false false xv28 ws radial28) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc28_0 xc28_1 rfl rfl) xc28_2 rfl rfl) xc28_3 rfl rfl) xc28_4 rfl rfl) xc28_5 rfl rfl) xc28_6 rfl rfl) xc28_7 rfl rfl) xc28_8 rfl rfl) xc28_9 rfl rfl) xc28_10 rfl rfl) xc28_11 rfl rfl) xc28_12 rfl rfl) xc28_13 rfl rfl) xc28_14 rfl rfl) xc28_15 rfl rfl) xc28_16 rfl rfl) xc28_17 rfl rfl) xc28_18 rfl rfl) xc28_19 rfl rfl) xc28_20 rfl rfl) xc28_21 rfl rfl) xc28_22 rfl rfl) xc28_23 rfl rfl) xc28_24 rfl rfl) xc28_25 rfl rfl) xc28_26 rfl rfl) xc28_27 rfl rfl) xc28_28 rfl rfl) xc28_29 rfl rfl) xc28_30 rfl rfl) xc28_31 rfl rfl) xc28_32 rfl rfl) xc28_33 rfl rfl) xc28_34 rfl rfl) xc28_35 rfl rfl) xc28_36 rfl rfl) xc28_37 rfl rfl) xc28_38 rfl rfl) xc28_39 rfl rfl) xc28_40 rfl rfl) xc28_41 rfl rfl) xc28_42 rfl rfl) xc28_43 rfl rfl) xc28_44 rfl rfl) xc28_45 rfl rfl) xc28_46 rfl rfl) xc28_47 rfl rfl) xc28_48 rfl rfl) xc28_49 rfl rfl) xc28_50 rfl rfl) xc28_51 rfl rfl) xc28_52 rfl rfl) xc28_53 rfl rfl) xc28_54 rfl rfl) xc28_55 rfl rfl) xc28_56 rfl rfl) xc28_57 rfl rfl) xc28_58 rfl rfl) xc28_59 rfl rfl) xc28_60 rfl rfl)
theorem xl28 : link 514 false false (evenRows (read x28)) xv28 ws radial28 = true :=
  linkFull xt28 xc28 (by decide +kernel)
