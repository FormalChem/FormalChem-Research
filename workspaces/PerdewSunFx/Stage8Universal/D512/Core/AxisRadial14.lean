import Stage8Universal.D512.Core.AxesD512_14
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x14 : Data := xTaylor 14
theorem xr14_0 : block (radChecks 14 x14) 0 80 = true := radBlock_to_block 14 x14 0 80 (by decide +kernel)
theorem xr14_1 : block (radChecks 14 x14) 80 80 = true := radBlock_to_block 14 x14 80 80 (by decide +kernel)
theorem xr14_2 : block (radChecks 14 x14) 160 80 = true := radBlock_to_block 14 x14 160 80 (by decide +kernel)
theorem xr14_3 : block (radChecks 14 x14) 240 80 = true := radBlock_to_block 14 x14 240 80 (by decide +kernel)
theorem xr14_4 : block (radChecks 14 x14) 320 80 = true := radBlock_to_block 14 x14 320 80 (by decide +kernel)
theorem xr14_5 : block (radChecks 14 x14) 400 80 = true := radBlock_to_block 14 x14 400 80 (by decide +kernel)
theorem xr14_6 : block (radChecks 14 x14) 480 80 = true := radBlock_to_block 14 x14 480 80 (by decide +kernel)
theorem xr14_7 : block (radChecks 14 x14) 560 80 = true := radBlock_to_block 14 x14 560 80 (by decide +kernel)
theorem xr14_8 : block (radChecks 14 x14) 640 80 = true := radBlock_to_block 14 x14 640 80 (by decide +kernel)
theorem xr14_9 : block (radChecks 14 x14) 720 80 = true := radBlock_to_block 14 x14 720 80 (by decide +kernel)
theorem xr14_10 : block (radChecks 14 x14) 800 80 = true := radBlock_to_block 14 x14 800 80 (by decide +kernel)
theorem xr14_11 : block (radChecks 14 x14) 880 80 = true := radBlock_to_block 14 x14 880 80 (by decide +kernel)
theorem xr14_12 : block (radChecks 14 x14) 960 65 = true := radBlock_to_block 14 x14 960 65 (by decide +kernel)
theorem xr14 : radialOK (xcell 14) (read x14) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr14_0 xr14_1 rfl rfl) xr14_2 rfl rfl) xr14_3 rfl rfl) xr14_4 rfl rfl) xr14_5 rfl rfl) xr14_6 rfl rfl) xr14_7 rfl rfl) xr14_8 rfl rfl) xr14_9 rfl rfl) xr14_10 rfl rfl) xr14_11 rfl rfl) xr14_12 rfl rfl) (by decide +kernel)

def xv14 : PackedRows := xPacked 14
theorem xt14_0 : block (taylorOK (evenRows (read x14)) xv14) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 0 65 (by decide +kernel)
theorem xt14_1 : block (taylorOK (evenRows (read x14)) xv14) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 65 65 (by decide +kernel)
theorem xt14_2 : block (taylorOK (evenRows (read x14)) xv14) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 130 65 (by decide +kernel)
theorem xt14_3 : block (taylorOK (evenRows (read x14)) xv14) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 195 65 (by decide +kernel)
theorem xt14_4 : block (taylorOK (evenRows (read x14)) xv14) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 260 65 (by decide +kernel)
theorem xt14_5 : block (taylorOK (evenRows (read x14)) xv14) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 325 65 (by decide +kernel)
theorem xt14_6 : block (taylorOK (evenRows (read x14)) xv14) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 390 65 (by decide +kernel)
theorem xt14_7 : block (taylorOK (evenRows (read x14)) xv14) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x14 xv14 455 59 (by decide +kernel)
theorem xt14 : every (taylorOK (evenRows (read x14)) xv14) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt14_0 xt14_1 rfl rfl) xt14_2 rfl rfl) xt14_3 rfl rfl) xt14_4 rfl rfl) xt14_5 rfl rfl) xt14_6 rfl rfl) xt14_7 rfl rfl)
theorem xc14_0 : block (columnOK false false xv14 ws radial14) 0 1 = true := by decide +kernel
theorem xc14_1 : block (columnOK false false xv14 ws radial14) 1 1 = true := by decide +kernel
theorem xc14_2 : block (columnOK false false xv14 ws radial14) 2 1 = true := by decide +kernel
theorem xc14_3 : block (columnOK false false xv14 ws radial14) 3 1 = true := by decide +kernel
theorem xc14_4 : block (columnOK false false xv14 ws radial14) 4 1 = true := by decide +kernel
theorem xc14_5 : block (columnOK false false xv14 ws radial14) 5 1 = true := by decide +kernel
theorem xc14_6 : block (columnOK false false xv14 ws radial14) 6 1 = true := by decide +kernel
theorem xc14_7 : block (columnOK false false xv14 ws radial14) 7 1 = true := by decide +kernel
theorem xc14_8 : block (columnOK false false xv14 ws radial14) 8 1 = true := by decide +kernel
theorem xc14_9 : block (columnOK false false xv14 ws radial14) 9 1 = true := by decide +kernel
theorem xc14_10 : block (columnOK false false xv14 ws radial14) 10 1 = true := by decide +kernel
theorem xc14_11 : block (columnOK false false xv14 ws radial14) 11 1 = true := by decide +kernel
theorem xc14_12 : block (columnOK false false xv14 ws radial14) 12 1 = true := by decide +kernel
theorem xc14_13 : block (columnOK false false xv14 ws radial14) 13 1 = true := by decide +kernel
theorem xc14_14 : block (columnOK false false xv14 ws radial14) 14 1 = true := by decide +kernel
theorem xc14_15 : block (columnOK false false xv14 ws radial14) 15 1 = true := by decide +kernel
theorem xc14_16 : block (columnOK false false xv14 ws radial14) 16 1 = true := by decide +kernel
theorem xc14_17 : block (columnOK false false xv14 ws radial14) 17 1 = true := by decide +kernel
theorem xc14_18 : block (columnOK false false xv14 ws radial14) 18 1 = true := by decide +kernel
theorem xc14_19 : block (columnOK false false xv14 ws radial14) 19 1 = true := by decide +kernel
theorem xc14_20 : block (columnOK false false xv14 ws radial14) 20 1 = true := by decide +kernel
theorem xc14_21 : block (columnOK false false xv14 ws radial14) 21 1 = true := by decide +kernel
theorem xc14_22 : block (columnOK false false xv14 ws radial14) 22 1 = true := by decide +kernel
theorem xc14_23 : block (columnOK false false xv14 ws radial14) 23 1 = true := by decide +kernel
theorem xc14_24 : block (columnOK false false xv14 ws radial14) 24 1 = true := by decide +kernel
theorem xc14_25 : block (columnOK false false xv14 ws radial14) 25 1 = true := by decide +kernel
theorem xc14_26 : block (columnOK false false xv14 ws radial14) 26 1 = true := by decide +kernel
theorem xc14_27 : block (columnOK false false xv14 ws radial14) 27 1 = true := by decide +kernel
theorem xc14_28 : block (columnOK false false xv14 ws radial14) 28 1 = true := by decide +kernel
theorem xc14_29 : block (columnOK false false xv14 ws radial14) 29 1 = true := by decide +kernel
theorem xc14_30 : block (columnOK false false xv14 ws radial14) 30 1 = true := by decide +kernel
theorem xc14_31 : block (columnOK false false xv14 ws radial14) 31 1 = true := by decide +kernel
theorem xc14_32 : block (columnOK false false xv14 ws radial14) 32 1 = true := by decide +kernel
theorem xc14_33 : block (columnOK false false xv14 ws radial14) 33 1 = true := by decide +kernel
theorem xc14_34 : block (columnOK false false xv14 ws radial14) 34 1 = true := by decide +kernel
theorem xc14_35 : block (columnOK false false xv14 ws radial14) 35 1 = true := by decide +kernel
theorem xc14_36 : block (columnOK false false xv14 ws radial14) 36 1 = true := by decide +kernel
theorem xc14_37 : block (columnOK false false xv14 ws radial14) 37 1 = true := by decide +kernel
theorem xc14_38 : block (columnOK false false xv14 ws radial14) 38 1 = true := by decide +kernel
theorem xc14_39 : block (columnOK false false xv14 ws radial14) 39 1 = true := by decide +kernel
theorem xc14_40 : block (columnOK false false xv14 ws radial14) 40 1 = true := by decide +kernel
theorem xc14_41 : block (columnOK false false xv14 ws radial14) 41 1 = true := by decide +kernel
theorem xc14_42 : block (columnOK false false xv14 ws radial14) 42 1 = true := by decide +kernel
theorem xc14_43 : block (columnOK false false xv14 ws radial14) 43 1 = true := by decide +kernel
theorem xc14_44 : block (columnOK false false xv14 ws radial14) 44 1 = true := by decide +kernel
theorem xc14_45 : block (columnOK false false xv14 ws radial14) 45 1 = true := by decide +kernel
theorem xc14_46 : block (columnOK false false xv14 ws radial14) 46 1 = true := by decide +kernel
theorem xc14_47 : block (columnOK false false xv14 ws radial14) 47 1 = true := by decide +kernel
theorem xc14_48 : block (columnOK false false xv14 ws radial14) 48 1 = true := by decide +kernel
theorem xc14_49 : block (columnOK false false xv14 ws radial14) 49 1 = true := by decide +kernel
theorem xc14_50 : block (columnOK false false xv14 ws radial14) 50 1 = true := by decide +kernel
theorem xc14_51 : block (columnOK false false xv14 ws radial14) 51 1 = true := by decide +kernel
theorem xc14_52 : block (columnOK false false xv14 ws radial14) 52 1 = true := by decide +kernel
theorem xc14_53 : block (columnOK false false xv14 ws radial14) 53 1 = true := by decide +kernel
theorem xc14_54 : block (columnOK false false xv14 ws radial14) 54 1 = true := by decide +kernel
theorem xc14_55 : block (columnOK false false xv14 ws radial14) 55 1 = true := by decide +kernel
theorem xc14_56 : block (columnOK false false xv14 ws radial14) 56 1 = true := by decide +kernel
theorem xc14_57 : block (columnOK false false xv14 ws radial14) 57 1 = true := by decide +kernel
theorem xc14_58 : block (columnOK false false xv14 ws radial14) 58 1 = true := by decide +kernel
theorem xc14_59 : block (columnOK false false xv14 ws radial14) 59 1 = true := by decide +kernel
theorem xc14_60 : block (columnOK false false xv14 ws radial14) 60 1 = true := by decide +kernel
theorem xc14 : every (columnOK false false xv14 ws radial14) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc14_0 xc14_1 rfl rfl) xc14_2 rfl rfl) xc14_3 rfl rfl) xc14_4 rfl rfl) xc14_5 rfl rfl) xc14_6 rfl rfl) xc14_7 rfl rfl) xc14_8 rfl rfl) xc14_9 rfl rfl) xc14_10 rfl rfl) xc14_11 rfl rfl) xc14_12 rfl rfl) xc14_13 rfl rfl) xc14_14 rfl rfl) xc14_15 rfl rfl) xc14_16 rfl rfl) xc14_17 rfl rfl) xc14_18 rfl rfl) xc14_19 rfl rfl) xc14_20 rfl rfl) xc14_21 rfl rfl) xc14_22 rfl rfl) xc14_23 rfl rfl) xc14_24 rfl rfl) xc14_25 rfl rfl) xc14_26 rfl rfl) xc14_27 rfl rfl) xc14_28 rfl rfl) xc14_29 rfl rfl) xc14_30 rfl rfl) xc14_31 rfl rfl) xc14_32 rfl rfl) xc14_33 rfl rfl) xc14_34 rfl rfl) xc14_35 rfl rfl) xc14_36 rfl rfl) xc14_37 rfl rfl) xc14_38 rfl rfl) xc14_39 rfl rfl) xc14_40 rfl rfl) xc14_41 rfl rfl) xc14_42 rfl rfl) xc14_43 rfl rfl) xc14_44 rfl rfl) xc14_45 rfl rfl) xc14_46 rfl rfl) xc14_47 rfl rfl) xc14_48 rfl rfl) xc14_49 rfl rfl) xc14_50 rfl rfl) xc14_51 rfl rfl) xc14_52 rfl rfl) xc14_53 rfl rfl) xc14_54 rfl rfl) xc14_55 rfl rfl) xc14_56 rfl rfl) xc14_57 rfl rfl) xc14_58 rfl rfl) xc14_59 rfl rfl) xc14_60 rfl rfl)
theorem xl14 : link 514 false false (evenRows (read x14)) xv14 ws radial14 = true :=
  linkFull xt14 xc14 (by decide +kernel)
