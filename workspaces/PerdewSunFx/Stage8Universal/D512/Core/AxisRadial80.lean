import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x80 : Data := xTaylor 80
theorem xr80_0 : block (radChecks 80 x80) 0 80 = true := radBlock_to_block 80 x80 0 80 (by decide +kernel)
theorem xr80_1 : block (radChecks 80 x80) 80 80 = true := radBlock_to_block 80 x80 80 80 (by decide +kernel)
theorem xr80_2 : block (radChecks 80 x80) 160 80 = true := radBlock_to_block 80 x80 160 80 (by decide +kernel)
theorem xr80_3 : block (radChecks 80 x80) 240 80 = true := radBlock_to_block 80 x80 240 80 (by decide +kernel)
theorem xr80_4 : block (radChecks 80 x80) 320 80 = true := radBlock_to_block 80 x80 320 80 (by decide +kernel)
theorem xr80_5 : block (radChecks 80 x80) 400 80 = true := radBlock_to_block 80 x80 400 80 (by decide +kernel)
theorem xr80_6 : block (radChecks 80 x80) 480 80 = true := radBlock_to_block 80 x80 480 80 (by decide +kernel)
theorem xr80_7 : block (radChecks 80 x80) 560 80 = true := radBlock_to_block 80 x80 560 80 (by decide +kernel)
theorem xr80_8 : block (radChecks 80 x80) 640 80 = true := radBlock_to_block 80 x80 640 80 (by decide +kernel)
theorem xr80_9 : block (radChecks 80 x80) 720 80 = true := radBlock_to_block 80 x80 720 80 (by decide +kernel)
theorem xr80_10 : block (radChecks 80 x80) 800 80 = true := radBlock_to_block 80 x80 800 80 (by decide +kernel)
theorem xr80_11 : block (radChecks 80 x80) 880 80 = true := radBlock_to_block 80 x80 880 80 (by decide +kernel)
theorem xr80_12 : block (radChecks 80 x80) 960 65 = true := radBlock_to_block 80 x80 960 65 (by decide +kernel)
theorem xr80 : radialOK (xcell 80) (read x80) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr80_0 xr80_1 rfl rfl) xr80_2 rfl rfl) xr80_3 rfl rfl) xr80_4 rfl rfl) xr80_5 rfl rfl) xr80_6 rfl rfl) xr80_7 rfl rfl) xr80_8 rfl rfl) xr80_9 rfl rfl) xr80_10 rfl rfl) xr80_11 rfl rfl) xr80_12 rfl rfl) (by decide +kernel)

def xv80 : PackedRows := xPacked 80
theorem xt80_0 : block (taylorOK (evenRows (read x80)) xv80) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 0 65 (by decide +kernel)
theorem xt80_1 : block (taylorOK (evenRows (read x80)) xv80) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 65 65 (by decide +kernel)
theorem xt80_2 : block (taylorOK (evenRows (read x80)) xv80) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 130 65 (by decide +kernel)
theorem xt80_3 : block (taylorOK (evenRows (read x80)) xv80) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 195 65 (by decide +kernel)
theorem xt80_4 : block (taylorOK (evenRows (read x80)) xv80) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 260 65 (by decide +kernel)
theorem xt80_5 : block (taylorOK (evenRows (read x80)) xv80) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 325 65 (by decide +kernel)
theorem xt80_6 : block (taylorOK (evenRows (read x80)) xv80) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 390 65 (by decide +kernel)
theorem xt80_7 : block (taylorOK (evenRows (read x80)) xv80) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x80 xv80 455 59 (by decide +kernel)
theorem xt80 : every (taylorOK (evenRows (read x80)) xv80) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt80_0 xt80_1 rfl rfl) xt80_2 rfl rfl) xt80_3 rfl rfl) xt80_4 rfl rfl) xt80_5 rfl rfl) xt80_6 rfl rfl) xt80_7 rfl rfl)
theorem xc80_0 : block (columnOK false false xv80 ws radial80) 0 1 = true := by decide +kernel
theorem xc80_1 : block (columnOK false false xv80 ws radial80) 1 1 = true := by decide +kernel
theorem xc80_2 : block (columnOK false false xv80 ws radial80) 2 1 = true := by decide +kernel
theorem xc80_3 : block (columnOK false false xv80 ws radial80) 3 1 = true := by decide +kernel
theorem xc80_4 : block (columnOK false false xv80 ws radial80) 4 1 = true := by decide +kernel
theorem xc80_5 : block (columnOK false false xv80 ws radial80) 5 1 = true := by decide +kernel
theorem xc80_6 : block (columnOK false false xv80 ws radial80) 6 1 = true := by decide +kernel
theorem xc80_7 : block (columnOK false false xv80 ws radial80) 7 1 = true := by decide +kernel
theorem xc80_8 : block (columnOK false false xv80 ws radial80) 8 1 = true := by decide +kernel
theorem xc80_9 : block (columnOK false false xv80 ws radial80) 9 1 = true := by decide +kernel
theorem xc80_10 : block (columnOK false false xv80 ws radial80) 10 1 = true := by decide +kernel
theorem xc80_11 : block (columnOK false false xv80 ws radial80) 11 1 = true := by decide +kernel
theorem xc80_12 : block (columnOK false false xv80 ws radial80) 12 1 = true := by decide +kernel
theorem xc80_13 : block (columnOK false false xv80 ws radial80) 13 1 = true := by decide +kernel
theorem xc80_14 : block (columnOK false false xv80 ws radial80) 14 1 = true := by decide +kernel
theorem xc80_15 : block (columnOK false false xv80 ws radial80) 15 1 = true := by decide +kernel
theorem xc80_16 : block (columnOK false false xv80 ws radial80) 16 1 = true := by decide +kernel
theorem xc80_17 : block (columnOK false false xv80 ws radial80) 17 1 = true := by decide +kernel
theorem xc80_18 : block (columnOK false false xv80 ws radial80) 18 1 = true := by decide +kernel
theorem xc80_19 : block (columnOK false false xv80 ws radial80) 19 1 = true := by decide +kernel
theorem xc80_20 : block (columnOK false false xv80 ws radial80) 20 1 = true := by decide +kernel
theorem xc80_21 : block (columnOK false false xv80 ws radial80) 21 1 = true := by decide +kernel
theorem xc80_22 : block (columnOK false false xv80 ws radial80) 22 1 = true := by decide +kernel
theorem xc80_23 : block (columnOK false false xv80 ws radial80) 23 1 = true := by decide +kernel
theorem xc80_24 : block (columnOK false false xv80 ws radial80) 24 1 = true := by decide +kernel
theorem xc80_25 : block (columnOK false false xv80 ws radial80) 25 1 = true := by decide +kernel
theorem xc80_26 : block (columnOK false false xv80 ws radial80) 26 1 = true := by decide +kernel
theorem xc80_27 : block (columnOK false false xv80 ws radial80) 27 1 = true := by decide +kernel
theorem xc80_28 : block (columnOK false false xv80 ws radial80) 28 1 = true := by decide +kernel
theorem xc80_29 : block (columnOK false false xv80 ws radial80) 29 1 = true := by decide +kernel
theorem xc80_30 : block (columnOK false false xv80 ws radial80) 30 1 = true := by decide +kernel
theorem xc80_31 : block (columnOK false false xv80 ws radial80) 31 1 = true := by decide +kernel
theorem xc80_32 : block (columnOK false false xv80 ws radial80) 32 1 = true := by decide +kernel
theorem xc80_33 : block (columnOK false false xv80 ws radial80) 33 1 = true := by decide +kernel
theorem xc80_34 : block (columnOK false false xv80 ws radial80) 34 1 = true := by decide +kernel
theorem xc80_35 : block (columnOK false false xv80 ws radial80) 35 1 = true := by decide +kernel
theorem xc80_36 : block (columnOK false false xv80 ws radial80) 36 1 = true := by decide +kernel
theorem xc80_37 : block (columnOK false false xv80 ws radial80) 37 1 = true := by decide +kernel
theorem xc80_38 : block (columnOK false false xv80 ws radial80) 38 1 = true := by decide +kernel
theorem xc80_39 : block (columnOK false false xv80 ws radial80) 39 1 = true := by decide +kernel
theorem xc80_40 : block (columnOK false false xv80 ws radial80) 40 1 = true := by decide +kernel
theorem xc80_41 : block (columnOK false false xv80 ws radial80) 41 1 = true := by decide +kernel
theorem xc80_42 : block (columnOK false false xv80 ws radial80) 42 1 = true := by decide +kernel
theorem xc80_43 : block (columnOK false false xv80 ws radial80) 43 1 = true := by decide +kernel
theorem xc80_44 : block (columnOK false false xv80 ws radial80) 44 1 = true := by decide +kernel
theorem xc80_45 : block (columnOK false false xv80 ws radial80) 45 1 = true := by decide +kernel
theorem xc80_46 : block (columnOK false false xv80 ws radial80) 46 1 = true := by decide +kernel
theorem xc80_47 : block (columnOK false false xv80 ws radial80) 47 1 = true := by decide +kernel
theorem xc80_48 : block (columnOK false false xv80 ws radial80) 48 1 = true := by decide +kernel
theorem xc80_49 : block (columnOK false false xv80 ws radial80) 49 1 = true := by decide +kernel
theorem xc80_50 : block (columnOK false false xv80 ws radial80) 50 1 = true := by decide +kernel
theorem xc80_51 : block (columnOK false false xv80 ws radial80) 51 1 = true := by decide +kernel
theorem xc80_52 : block (columnOK false false xv80 ws radial80) 52 1 = true := by decide +kernel
theorem xc80_53 : block (columnOK false false xv80 ws radial80) 53 1 = true := by decide +kernel
theorem xc80_54 : block (columnOK false false xv80 ws radial80) 54 1 = true := by decide +kernel
theorem xc80_55 : block (columnOK false false xv80 ws radial80) 55 1 = true := by decide +kernel
theorem xc80_56 : block (columnOK false false xv80 ws radial80) 56 1 = true := by decide +kernel
theorem xc80_57 : block (columnOK false false xv80 ws radial80) 57 1 = true := by decide +kernel
theorem xc80_58 : block (columnOK false false xv80 ws radial80) 58 1 = true := by decide +kernel
theorem xc80_59 : block (columnOK false false xv80 ws radial80) 59 1 = true := by decide +kernel
theorem xc80_60 : block (columnOK false false xv80 ws radial80) 60 1 = true := by decide +kernel
theorem xc80 : every (columnOK false false xv80 ws radial80) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc80_0 xc80_1 rfl rfl) xc80_2 rfl rfl) xc80_3 rfl rfl) xc80_4 rfl rfl) xc80_5 rfl rfl) xc80_6 rfl rfl) xc80_7 rfl rfl) xc80_8 rfl rfl) xc80_9 rfl rfl) xc80_10 rfl rfl) xc80_11 rfl rfl) xc80_12 rfl rfl) xc80_13 rfl rfl) xc80_14 rfl rfl) xc80_15 rfl rfl) xc80_16 rfl rfl) xc80_17 rfl rfl) xc80_18 rfl rfl) xc80_19 rfl rfl) xc80_20 rfl rfl) xc80_21 rfl rfl) xc80_22 rfl rfl) xc80_23 rfl rfl) xc80_24 rfl rfl) xc80_25 rfl rfl) xc80_26 rfl rfl) xc80_27 rfl rfl) xc80_28 rfl rfl) xc80_29 rfl rfl) xc80_30 rfl rfl) xc80_31 rfl rfl) xc80_32 rfl rfl) xc80_33 rfl rfl) xc80_34 rfl rfl) xc80_35 rfl rfl) xc80_36 rfl rfl) xc80_37 rfl rfl) xc80_38 rfl rfl) xc80_39 rfl rfl) xc80_40 rfl rfl) xc80_41 rfl rfl) xc80_42 rfl rfl) xc80_43 rfl rfl) xc80_44 rfl rfl) xc80_45 rfl rfl) xc80_46 rfl rfl) xc80_47 rfl rfl) xc80_48 rfl rfl) xc80_49 rfl rfl) xc80_50 rfl rfl) xc80_51 rfl rfl) xc80_52 rfl rfl) xc80_53 rfl rfl) xc80_54 rfl rfl) xc80_55 rfl rfl) xc80_56 rfl rfl) xc80_57 rfl rfl) xc80_58 rfl rfl) xc80_59 rfl rfl) xc80_60 rfl rfl)
theorem xl80 : link 514 false false (evenRows (read x80)) xv80 ws radial80 = true :=
  linkFull xt80 xc80 (by decide +kernel)
