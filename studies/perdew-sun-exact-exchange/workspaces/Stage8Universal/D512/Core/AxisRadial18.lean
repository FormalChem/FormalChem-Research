import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x18 : Data := xTaylor 18
theorem xr18_0 : block (radChecks 18 x18) 0 80 = true := radBlock_to_block 18 x18 0 80 (by decide +kernel)
theorem xr18_1 : block (radChecks 18 x18) 80 80 = true := radBlock_to_block 18 x18 80 80 (by decide +kernel)
theorem xr18_2 : block (radChecks 18 x18) 160 80 = true := radBlock_to_block 18 x18 160 80 (by decide +kernel)
theorem xr18_3 : block (radChecks 18 x18) 240 80 = true := radBlock_to_block 18 x18 240 80 (by decide +kernel)
theorem xr18_4 : block (radChecks 18 x18) 320 80 = true := radBlock_to_block 18 x18 320 80 (by decide +kernel)
theorem xr18_5 : block (radChecks 18 x18) 400 80 = true := radBlock_to_block 18 x18 400 80 (by decide +kernel)
theorem xr18_6 : block (radChecks 18 x18) 480 80 = true := radBlock_to_block 18 x18 480 80 (by decide +kernel)
theorem xr18_7 : block (radChecks 18 x18) 560 80 = true := radBlock_to_block 18 x18 560 80 (by decide +kernel)
theorem xr18_8 : block (radChecks 18 x18) 640 80 = true := radBlock_to_block 18 x18 640 80 (by decide +kernel)
theorem xr18_9 : block (radChecks 18 x18) 720 80 = true := radBlock_to_block 18 x18 720 80 (by decide +kernel)
theorem xr18_10 : block (radChecks 18 x18) 800 80 = true := radBlock_to_block 18 x18 800 80 (by decide +kernel)
theorem xr18_11 : block (radChecks 18 x18) 880 80 = true := radBlock_to_block 18 x18 880 80 (by decide +kernel)
theorem xr18_12 : block (radChecks 18 x18) 960 65 = true := radBlock_to_block 18 x18 960 65 (by decide +kernel)
theorem xr18 : radialOK (xcell 18) (read x18) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr18_0 xr18_1 rfl rfl) xr18_2 rfl rfl) xr18_3 rfl rfl) xr18_4 rfl rfl) xr18_5 rfl rfl) xr18_6 rfl rfl) xr18_7 rfl rfl) xr18_8 rfl rfl) xr18_9 rfl rfl) xr18_10 rfl rfl) xr18_11 rfl rfl) xr18_12 rfl rfl) (by decide +kernel)

def xv18 : PackedRows := xPacked 18
theorem xt18_0 : block (taylorOK (evenRows (read x18)) xv18) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 0 65 (by decide +kernel)
theorem xt18_1 : block (taylorOK (evenRows (read x18)) xv18) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 65 65 (by decide +kernel)
theorem xt18_2 : block (taylorOK (evenRows (read x18)) xv18) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 130 65 (by decide +kernel)
theorem xt18_3 : block (taylorOK (evenRows (read x18)) xv18) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 195 65 (by decide +kernel)
theorem xt18_4 : block (taylorOK (evenRows (read x18)) xv18) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 260 65 (by decide +kernel)
theorem xt18_5 : block (taylorOK (evenRows (read x18)) xv18) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 325 65 (by decide +kernel)
theorem xt18_6 : block (taylorOK (evenRows (read x18)) xv18) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 390 65 (by decide +kernel)
theorem xt18_7 : block (taylorOK (evenRows (read x18)) xv18) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x18 xv18 455 59 (by decide +kernel)
theorem xt18 : every (taylorOK (evenRows (read x18)) xv18) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt18_0 xt18_1 rfl rfl) xt18_2 rfl rfl) xt18_3 rfl rfl) xt18_4 rfl rfl) xt18_5 rfl rfl) xt18_6 rfl rfl) xt18_7 rfl rfl)
theorem xc18_0 : block (columnOK false false xv18 ws radial18) 0 1 = true := by decide +kernel
theorem xc18_1 : block (columnOK false false xv18 ws radial18) 1 1 = true := by decide +kernel
theorem xc18_2 : block (columnOK false false xv18 ws radial18) 2 1 = true := by decide +kernel
theorem xc18_3 : block (columnOK false false xv18 ws radial18) 3 1 = true := by decide +kernel
theorem xc18_4 : block (columnOK false false xv18 ws radial18) 4 1 = true := by decide +kernel
theorem xc18_5 : block (columnOK false false xv18 ws radial18) 5 1 = true := by decide +kernel
theorem xc18_6 : block (columnOK false false xv18 ws radial18) 6 1 = true := by decide +kernel
theorem xc18_7 : block (columnOK false false xv18 ws radial18) 7 1 = true := by decide +kernel
theorem xc18_8 : block (columnOK false false xv18 ws radial18) 8 1 = true := by decide +kernel
theorem xc18_9 : block (columnOK false false xv18 ws radial18) 9 1 = true := by decide +kernel
theorem xc18_10 : block (columnOK false false xv18 ws radial18) 10 1 = true := by decide +kernel
theorem xc18_11 : block (columnOK false false xv18 ws radial18) 11 1 = true := by decide +kernel
theorem xc18_12 : block (columnOK false false xv18 ws radial18) 12 1 = true := by decide +kernel
theorem xc18_13 : block (columnOK false false xv18 ws radial18) 13 1 = true := by decide +kernel
theorem xc18_14 : block (columnOK false false xv18 ws radial18) 14 1 = true := by decide +kernel
theorem xc18_15 : block (columnOK false false xv18 ws radial18) 15 1 = true := by decide +kernel
theorem xc18_16 : block (columnOK false false xv18 ws radial18) 16 1 = true := by decide +kernel
theorem xc18_17 : block (columnOK false false xv18 ws radial18) 17 1 = true := by decide +kernel
theorem xc18_18 : block (columnOK false false xv18 ws radial18) 18 1 = true := by decide +kernel
theorem xc18_19 : block (columnOK false false xv18 ws radial18) 19 1 = true := by decide +kernel
theorem xc18_20 : block (columnOK false false xv18 ws radial18) 20 1 = true := by decide +kernel
theorem xc18_21 : block (columnOK false false xv18 ws radial18) 21 1 = true := by decide +kernel
theorem xc18_22 : block (columnOK false false xv18 ws radial18) 22 1 = true := by decide +kernel
theorem xc18_23 : block (columnOK false false xv18 ws radial18) 23 1 = true := by decide +kernel
theorem xc18_24 : block (columnOK false false xv18 ws radial18) 24 1 = true := by decide +kernel
theorem xc18_25 : block (columnOK false false xv18 ws radial18) 25 1 = true := by decide +kernel
theorem xc18_26 : block (columnOK false false xv18 ws radial18) 26 1 = true := by decide +kernel
theorem xc18_27 : block (columnOK false false xv18 ws radial18) 27 1 = true := by decide +kernel
theorem xc18_28 : block (columnOK false false xv18 ws radial18) 28 1 = true := by decide +kernel
theorem xc18_29 : block (columnOK false false xv18 ws radial18) 29 1 = true := by decide +kernel
theorem xc18_30 : block (columnOK false false xv18 ws radial18) 30 1 = true := by decide +kernel
theorem xc18_31 : block (columnOK false false xv18 ws radial18) 31 1 = true := by decide +kernel
theorem xc18_32 : block (columnOK false false xv18 ws radial18) 32 1 = true := by decide +kernel
theorem xc18_33 : block (columnOK false false xv18 ws radial18) 33 1 = true := by decide +kernel
theorem xc18_34 : block (columnOK false false xv18 ws radial18) 34 1 = true := by decide +kernel
theorem xc18_35 : block (columnOK false false xv18 ws radial18) 35 1 = true := by decide +kernel
theorem xc18_36 : block (columnOK false false xv18 ws radial18) 36 1 = true := by decide +kernel
theorem xc18_37 : block (columnOK false false xv18 ws radial18) 37 1 = true := by decide +kernel
theorem xc18_38 : block (columnOK false false xv18 ws radial18) 38 1 = true := by decide +kernel
theorem xc18_39 : block (columnOK false false xv18 ws radial18) 39 1 = true := by decide +kernel
theorem xc18_40 : block (columnOK false false xv18 ws radial18) 40 1 = true := by decide +kernel
theorem xc18_41 : block (columnOK false false xv18 ws radial18) 41 1 = true := by decide +kernel
theorem xc18_42 : block (columnOK false false xv18 ws radial18) 42 1 = true := by decide +kernel
theorem xc18_43 : block (columnOK false false xv18 ws radial18) 43 1 = true := by decide +kernel
theorem xc18_44 : block (columnOK false false xv18 ws radial18) 44 1 = true := by decide +kernel
theorem xc18_45 : block (columnOK false false xv18 ws radial18) 45 1 = true := by decide +kernel
theorem xc18_46 : block (columnOK false false xv18 ws radial18) 46 1 = true := by decide +kernel
theorem xc18_47 : block (columnOK false false xv18 ws radial18) 47 1 = true := by decide +kernel
theorem xc18_48 : block (columnOK false false xv18 ws radial18) 48 1 = true := by decide +kernel
theorem xc18_49 : block (columnOK false false xv18 ws radial18) 49 1 = true := by decide +kernel
theorem xc18_50 : block (columnOK false false xv18 ws radial18) 50 1 = true := by decide +kernel
theorem xc18_51 : block (columnOK false false xv18 ws radial18) 51 1 = true := by decide +kernel
theorem xc18_52 : block (columnOK false false xv18 ws radial18) 52 1 = true := by decide +kernel
theorem xc18_53 : block (columnOK false false xv18 ws radial18) 53 1 = true := by decide +kernel
theorem xc18_54 : block (columnOK false false xv18 ws radial18) 54 1 = true := by decide +kernel
theorem xc18_55 : block (columnOK false false xv18 ws radial18) 55 1 = true := by decide +kernel
theorem xc18_56 : block (columnOK false false xv18 ws radial18) 56 1 = true := by decide +kernel
theorem xc18_57 : block (columnOK false false xv18 ws radial18) 57 1 = true := by decide +kernel
theorem xc18_58 : block (columnOK false false xv18 ws radial18) 58 1 = true := by decide +kernel
theorem xc18_59 : block (columnOK false false xv18 ws radial18) 59 1 = true := by decide +kernel
theorem xc18_60 : block (columnOK false false xv18 ws radial18) 60 1 = true := by decide +kernel
theorem xc18 : every (columnOK false false xv18 ws radial18) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc18_0 xc18_1 rfl rfl) xc18_2 rfl rfl) xc18_3 rfl rfl) xc18_4 rfl rfl) xc18_5 rfl rfl) xc18_6 rfl rfl) xc18_7 rfl rfl) xc18_8 rfl rfl) xc18_9 rfl rfl) xc18_10 rfl rfl) xc18_11 rfl rfl) xc18_12 rfl rfl) xc18_13 rfl rfl) xc18_14 rfl rfl) xc18_15 rfl rfl) xc18_16 rfl rfl) xc18_17 rfl rfl) xc18_18 rfl rfl) xc18_19 rfl rfl) xc18_20 rfl rfl) xc18_21 rfl rfl) xc18_22 rfl rfl) xc18_23 rfl rfl) xc18_24 rfl rfl) xc18_25 rfl rfl) xc18_26 rfl rfl) xc18_27 rfl rfl) xc18_28 rfl rfl) xc18_29 rfl rfl) xc18_30 rfl rfl) xc18_31 rfl rfl) xc18_32 rfl rfl) xc18_33 rfl rfl) xc18_34 rfl rfl) xc18_35 rfl rfl) xc18_36 rfl rfl) xc18_37 rfl rfl) xc18_38 rfl rfl) xc18_39 rfl rfl) xc18_40 rfl rfl) xc18_41 rfl rfl) xc18_42 rfl rfl) xc18_43 rfl rfl) xc18_44 rfl rfl) xc18_45 rfl rfl) xc18_46 rfl rfl) xc18_47 rfl rfl) xc18_48 rfl rfl) xc18_49 rfl rfl) xc18_50 rfl rfl) xc18_51 rfl rfl) xc18_52 rfl rfl) xc18_53 rfl rfl) xc18_54 rfl rfl) xc18_55 rfl rfl) xc18_56 rfl rfl) xc18_57 rfl rfl) xc18_58 rfl rfl) xc18_59 rfl rfl) xc18_60 rfl rfl)
theorem xl18 : link 514 false false (evenRows (read x18)) xv18 ws radial18 = true :=
  linkFull xt18 xc18 (by decide +kernel)
