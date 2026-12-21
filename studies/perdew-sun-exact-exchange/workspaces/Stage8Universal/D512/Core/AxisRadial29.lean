import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x29 : Data := xTaylor 29
theorem xr29_0 : block (radChecks 29 x29) 0 80 = true := radBlock_to_block 29 x29 0 80 (by decide +kernel)
theorem xr29_1 : block (radChecks 29 x29) 80 80 = true := radBlock_to_block 29 x29 80 80 (by decide +kernel)
theorem xr29_2 : block (radChecks 29 x29) 160 80 = true := radBlock_to_block 29 x29 160 80 (by decide +kernel)
theorem xr29_3 : block (radChecks 29 x29) 240 80 = true := radBlock_to_block 29 x29 240 80 (by decide +kernel)
theorem xr29_4 : block (radChecks 29 x29) 320 80 = true := radBlock_to_block 29 x29 320 80 (by decide +kernel)
theorem xr29_5 : block (radChecks 29 x29) 400 80 = true := radBlock_to_block 29 x29 400 80 (by decide +kernel)
theorem xr29_6 : block (radChecks 29 x29) 480 80 = true := radBlock_to_block 29 x29 480 80 (by decide +kernel)
theorem xr29_7 : block (radChecks 29 x29) 560 80 = true := radBlock_to_block 29 x29 560 80 (by decide +kernel)
theorem xr29_8 : block (radChecks 29 x29) 640 80 = true := radBlock_to_block 29 x29 640 80 (by decide +kernel)
theorem xr29_9 : block (radChecks 29 x29) 720 80 = true := radBlock_to_block 29 x29 720 80 (by decide +kernel)
theorem xr29_10 : block (radChecks 29 x29) 800 80 = true := radBlock_to_block 29 x29 800 80 (by decide +kernel)
theorem xr29_11 : block (radChecks 29 x29) 880 80 = true := radBlock_to_block 29 x29 880 80 (by decide +kernel)
theorem xr29_12 : block (radChecks 29 x29) 960 65 = true := radBlock_to_block 29 x29 960 65 (by decide +kernel)
theorem xr29 : radialOK (xcell 29) (read x29) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr29_0 xr29_1 rfl rfl) xr29_2 rfl rfl) xr29_3 rfl rfl) xr29_4 rfl rfl) xr29_5 rfl rfl) xr29_6 rfl rfl) xr29_7 rfl rfl) xr29_8 rfl rfl) xr29_9 rfl rfl) xr29_10 rfl rfl) xr29_11 rfl rfl) xr29_12 rfl rfl) (by decide +kernel)

def xv29 : PackedRows := xPacked 29
theorem xt29_0 : block (taylorOK (evenRows (read x29)) xv29) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 0 65 (by decide +kernel)
theorem xt29_1 : block (taylorOK (evenRows (read x29)) xv29) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 65 65 (by decide +kernel)
theorem xt29_2 : block (taylorOK (evenRows (read x29)) xv29) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 130 65 (by decide +kernel)
theorem xt29_3 : block (taylorOK (evenRows (read x29)) xv29) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 195 65 (by decide +kernel)
theorem xt29_4 : block (taylorOK (evenRows (read x29)) xv29) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 260 65 (by decide +kernel)
theorem xt29_5 : block (taylorOK (evenRows (read x29)) xv29) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 325 65 (by decide +kernel)
theorem xt29_6 : block (taylorOK (evenRows (read x29)) xv29) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 390 65 (by decide +kernel)
theorem xt29_7 : block (taylorOK (evenRows (read x29)) xv29) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x29 xv29 455 59 (by decide +kernel)
theorem xt29 : every (taylorOK (evenRows (read x29)) xv29) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt29_0 xt29_1 rfl rfl) xt29_2 rfl rfl) xt29_3 rfl rfl) xt29_4 rfl rfl) xt29_5 rfl rfl) xt29_6 rfl rfl) xt29_7 rfl rfl)
theorem xc29_0 : block (columnOK false false xv29 ws radial29) 0 1 = true := by decide +kernel
theorem xc29_1 : block (columnOK false false xv29 ws radial29) 1 1 = true := by decide +kernel
theorem xc29_2 : block (columnOK false false xv29 ws radial29) 2 1 = true := by decide +kernel
theorem xc29_3 : block (columnOK false false xv29 ws radial29) 3 1 = true := by decide +kernel
theorem xc29_4 : block (columnOK false false xv29 ws radial29) 4 1 = true := by decide +kernel
theorem xc29_5 : block (columnOK false false xv29 ws radial29) 5 1 = true := by decide +kernel
theorem xc29_6 : block (columnOK false false xv29 ws radial29) 6 1 = true := by decide +kernel
theorem xc29_7 : block (columnOK false false xv29 ws radial29) 7 1 = true := by decide +kernel
theorem xc29_8 : block (columnOK false false xv29 ws radial29) 8 1 = true := by decide +kernel
theorem xc29_9 : block (columnOK false false xv29 ws radial29) 9 1 = true := by decide +kernel
theorem xc29_10 : block (columnOK false false xv29 ws radial29) 10 1 = true := by decide +kernel
theorem xc29_11 : block (columnOK false false xv29 ws radial29) 11 1 = true := by decide +kernel
theorem xc29_12 : block (columnOK false false xv29 ws radial29) 12 1 = true := by decide +kernel
theorem xc29_13 : block (columnOK false false xv29 ws radial29) 13 1 = true := by decide +kernel
theorem xc29_14 : block (columnOK false false xv29 ws radial29) 14 1 = true := by decide +kernel
theorem xc29_15 : block (columnOK false false xv29 ws radial29) 15 1 = true := by decide +kernel
theorem xc29_16 : block (columnOK false false xv29 ws radial29) 16 1 = true := by decide +kernel
theorem xc29_17 : block (columnOK false false xv29 ws radial29) 17 1 = true := by decide +kernel
theorem xc29_18 : block (columnOK false false xv29 ws radial29) 18 1 = true := by decide +kernel
theorem xc29_19 : block (columnOK false false xv29 ws radial29) 19 1 = true := by decide +kernel
theorem xc29_20 : block (columnOK false false xv29 ws radial29) 20 1 = true := by decide +kernel
theorem xc29_21 : block (columnOK false false xv29 ws radial29) 21 1 = true := by decide +kernel
theorem xc29_22 : block (columnOK false false xv29 ws radial29) 22 1 = true := by decide +kernel
theorem xc29_23 : block (columnOK false false xv29 ws radial29) 23 1 = true := by decide +kernel
theorem xc29_24 : block (columnOK false false xv29 ws radial29) 24 1 = true := by decide +kernel
theorem xc29_25 : block (columnOK false false xv29 ws radial29) 25 1 = true := by decide +kernel
theorem xc29_26 : block (columnOK false false xv29 ws radial29) 26 1 = true := by decide +kernel
theorem xc29_27 : block (columnOK false false xv29 ws radial29) 27 1 = true := by decide +kernel
theorem xc29_28 : block (columnOK false false xv29 ws radial29) 28 1 = true := by decide +kernel
theorem xc29_29 : block (columnOK false false xv29 ws radial29) 29 1 = true := by decide +kernel
theorem xc29_30 : block (columnOK false false xv29 ws radial29) 30 1 = true := by decide +kernel
theorem xc29_31 : block (columnOK false false xv29 ws radial29) 31 1 = true := by decide +kernel
theorem xc29_32 : block (columnOK false false xv29 ws radial29) 32 1 = true := by decide +kernel
theorem xc29_33 : block (columnOK false false xv29 ws radial29) 33 1 = true := by decide +kernel
theorem xc29_34 : block (columnOK false false xv29 ws radial29) 34 1 = true := by decide +kernel
theorem xc29_35 : block (columnOK false false xv29 ws radial29) 35 1 = true := by decide +kernel
theorem xc29_36 : block (columnOK false false xv29 ws radial29) 36 1 = true := by decide +kernel
theorem xc29_37 : block (columnOK false false xv29 ws radial29) 37 1 = true := by decide +kernel
theorem xc29_38 : block (columnOK false false xv29 ws radial29) 38 1 = true := by decide +kernel
theorem xc29_39 : block (columnOK false false xv29 ws radial29) 39 1 = true := by decide +kernel
theorem xc29_40 : block (columnOK false false xv29 ws radial29) 40 1 = true := by decide +kernel
theorem xc29_41 : block (columnOK false false xv29 ws radial29) 41 1 = true := by decide +kernel
theorem xc29_42 : block (columnOK false false xv29 ws radial29) 42 1 = true := by decide +kernel
theorem xc29_43 : block (columnOK false false xv29 ws radial29) 43 1 = true := by decide +kernel
theorem xc29_44 : block (columnOK false false xv29 ws radial29) 44 1 = true := by decide +kernel
theorem xc29_45 : block (columnOK false false xv29 ws radial29) 45 1 = true := by decide +kernel
theorem xc29_46 : block (columnOK false false xv29 ws radial29) 46 1 = true := by decide +kernel
theorem xc29_47 : block (columnOK false false xv29 ws radial29) 47 1 = true := by decide +kernel
theorem xc29_48 : block (columnOK false false xv29 ws radial29) 48 1 = true := by decide +kernel
theorem xc29_49 : block (columnOK false false xv29 ws radial29) 49 1 = true := by decide +kernel
theorem xc29_50 : block (columnOK false false xv29 ws radial29) 50 1 = true := by decide +kernel
theorem xc29_51 : block (columnOK false false xv29 ws radial29) 51 1 = true := by decide +kernel
theorem xc29_52 : block (columnOK false false xv29 ws radial29) 52 1 = true := by decide +kernel
theorem xc29_53 : block (columnOK false false xv29 ws radial29) 53 1 = true := by decide +kernel
theorem xc29_54 : block (columnOK false false xv29 ws radial29) 54 1 = true := by decide +kernel
theorem xc29_55 : block (columnOK false false xv29 ws radial29) 55 1 = true := by decide +kernel
theorem xc29_56 : block (columnOK false false xv29 ws radial29) 56 1 = true := by decide +kernel
theorem xc29_57 : block (columnOK false false xv29 ws radial29) 57 1 = true := by decide +kernel
theorem xc29_58 : block (columnOK false false xv29 ws radial29) 58 1 = true := by decide +kernel
theorem xc29_59 : block (columnOK false false xv29 ws radial29) 59 1 = true := by decide +kernel
theorem xc29_60 : block (columnOK false false xv29 ws radial29) 60 1 = true := by decide +kernel
theorem xc29 : every (columnOK false false xv29 ws radial29) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc29_0 xc29_1 rfl rfl) xc29_2 rfl rfl) xc29_3 rfl rfl) xc29_4 rfl rfl) xc29_5 rfl rfl) xc29_6 rfl rfl) xc29_7 rfl rfl) xc29_8 rfl rfl) xc29_9 rfl rfl) xc29_10 rfl rfl) xc29_11 rfl rfl) xc29_12 rfl rfl) xc29_13 rfl rfl) xc29_14 rfl rfl) xc29_15 rfl rfl) xc29_16 rfl rfl) xc29_17 rfl rfl) xc29_18 rfl rfl) xc29_19 rfl rfl) xc29_20 rfl rfl) xc29_21 rfl rfl) xc29_22 rfl rfl) xc29_23 rfl rfl) xc29_24 rfl rfl) xc29_25 rfl rfl) xc29_26 rfl rfl) xc29_27 rfl rfl) xc29_28 rfl rfl) xc29_29 rfl rfl) xc29_30 rfl rfl) xc29_31 rfl rfl) xc29_32 rfl rfl) xc29_33 rfl rfl) xc29_34 rfl rfl) xc29_35 rfl rfl) xc29_36 rfl rfl) xc29_37 rfl rfl) xc29_38 rfl rfl) xc29_39 rfl rfl) xc29_40 rfl rfl) xc29_41 rfl rfl) xc29_42 rfl rfl) xc29_43 rfl rfl) xc29_44 rfl rfl) xc29_45 rfl rfl) xc29_46 rfl rfl) xc29_47 rfl rfl) xc29_48 rfl rfl) xc29_49 rfl rfl) xc29_50 rfl rfl) xc29_51 rfl rfl) xc29_52 rfl rfl) xc29_53 rfl rfl) xc29_54 rfl rfl) xc29_55 rfl rfl) xc29_56 rfl rfl) xc29_57 rfl rfl) xc29_58 rfl rfl) xc29_59 rfl rfl) xc29_60 rfl rfl)
theorem xl29 : link 514 false false (evenRows (read x29)) xv29 ws radial29 = true :=
  linkFull xt29 xc29 (by decide +kernel)
