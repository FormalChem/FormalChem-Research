import Stage8Universal.D512.Core.AxesD512_21
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x21 : Data := xTaylor 21
theorem xr21_0 : block (radChecks 21 x21) 0 80 = true := radBlock_to_block 21 x21 0 80 (by decide +kernel)
theorem xr21_1 : block (radChecks 21 x21) 80 80 = true := radBlock_to_block 21 x21 80 80 (by decide +kernel)
theorem xr21_2 : block (radChecks 21 x21) 160 80 = true := radBlock_to_block 21 x21 160 80 (by decide +kernel)
theorem xr21_3 : block (radChecks 21 x21) 240 80 = true := radBlock_to_block 21 x21 240 80 (by decide +kernel)
theorem xr21_4 : block (radChecks 21 x21) 320 80 = true := radBlock_to_block 21 x21 320 80 (by decide +kernel)
theorem xr21_5 : block (radChecks 21 x21) 400 80 = true := radBlock_to_block 21 x21 400 80 (by decide +kernel)
theorem xr21_6 : block (radChecks 21 x21) 480 80 = true := radBlock_to_block 21 x21 480 80 (by decide +kernel)
theorem xr21_7 : block (radChecks 21 x21) 560 80 = true := radBlock_to_block 21 x21 560 80 (by decide +kernel)
theorem xr21_8 : block (radChecks 21 x21) 640 80 = true := radBlock_to_block 21 x21 640 80 (by decide +kernel)
theorem xr21_9 : block (radChecks 21 x21) 720 80 = true := radBlock_to_block 21 x21 720 80 (by decide +kernel)
theorem xr21_10 : block (radChecks 21 x21) 800 80 = true := radBlock_to_block 21 x21 800 80 (by decide +kernel)
theorem xr21_11 : block (radChecks 21 x21) 880 80 = true := radBlock_to_block 21 x21 880 80 (by decide +kernel)
theorem xr21_12 : block (radChecks 21 x21) 960 65 = true := radBlock_to_block 21 x21 960 65 (by decide +kernel)
theorem xr21 : radialOK (xcell 21) (read x21) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr21_0 xr21_1 rfl rfl) xr21_2 rfl rfl) xr21_3 rfl rfl) xr21_4 rfl rfl) xr21_5 rfl rfl) xr21_6 rfl rfl) xr21_7 rfl rfl) xr21_8 rfl rfl) xr21_9 rfl rfl) xr21_10 rfl rfl) xr21_11 rfl rfl) xr21_12 rfl rfl) (by decide +kernel)

def xv21 : PackedRows := xPacked 21
theorem xt21_0 : block (taylorOK (evenRows (read x21)) xv21) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 0 65 (by decide +kernel)
theorem xt21_1 : block (taylorOK (evenRows (read x21)) xv21) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 65 65 (by decide +kernel)
theorem xt21_2 : block (taylorOK (evenRows (read x21)) xv21) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 130 65 (by decide +kernel)
theorem xt21_3 : block (taylorOK (evenRows (read x21)) xv21) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 195 65 (by decide +kernel)
theorem xt21_4 : block (taylorOK (evenRows (read x21)) xv21) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 260 65 (by decide +kernel)
theorem xt21_5 : block (taylorOK (evenRows (read x21)) xv21) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 325 65 (by decide +kernel)
theorem xt21_6 : block (taylorOK (evenRows (read x21)) xv21) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 390 65 (by decide +kernel)
theorem xt21_7 : block (taylorOK (evenRows (read x21)) xv21) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x21 xv21 455 59 (by decide +kernel)
theorem xt21 : every (taylorOK (evenRows (read x21)) xv21) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt21_0 xt21_1 rfl rfl) xt21_2 rfl rfl) xt21_3 rfl rfl) xt21_4 rfl rfl) xt21_5 rfl rfl) xt21_6 rfl rfl) xt21_7 rfl rfl)
theorem xc21_0 : block (columnOK false false xv21 ws radial21) 0 1 = true := by decide +kernel
theorem xc21_1 : block (columnOK false false xv21 ws radial21) 1 1 = true := by decide +kernel
theorem xc21_2 : block (columnOK false false xv21 ws radial21) 2 1 = true := by decide +kernel
theorem xc21_3 : block (columnOK false false xv21 ws radial21) 3 1 = true := by decide +kernel
theorem xc21_4 : block (columnOK false false xv21 ws radial21) 4 1 = true := by decide +kernel
theorem xc21_5 : block (columnOK false false xv21 ws radial21) 5 1 = true := by decide +kernel
theorem xc21_6 : block (columnOK false false xv21 ws radial21) 6 1 = true := by decide +kernel
theorem xc21_7 : block (columnOK false false xv21 ws radial21) 7 1 = true := by decide +kernel
theorem xc21_8 : block (columnOK false false xv21 ws radial21) 8 1 = true := by decide +kernel
theorem xc21_9 : block (columnOK false false xv21 ws radial21) 9 1 = true := by decide +kernel
theorem xc21_10 : block (columnOK false false xv21 ws radial21) 10 1 = true := by decide +kernel
theorem xc21_11 : block (columnOK false false xv21 ws radial21) 11 1 = true := by decide +kernel
theorem xc21_12 : block (columnOK false false xv21 ws radial21) 12 1 = true := by decide +kernel
theorem xc21_13 : block (columnOK false false xv21 ws radial21) 13 1 = true := by decide +kernel
theorem xc21_14 : block (columnOK false false xv21 ws radial21) 14 1 = true := by decide +kernel
theorem xc21_15 : block (columnOK false false xv21 ws radial21) 15 1 = true := by decide +kernel
theorem xc21_16 : block (columnOK false false xv21 ws radial21) 16 1 = true := by decide +kernel
theorem xc21_17 : block (columnOK false false xv21 ws radial21) 17 1 = true := by decide +kernel
theorem xc21_18 : block (columnOK false false xv21 ws radial21) 18 1 = true := by decide +kernel
theorem xc21_19 : block (columnOK false false xv21 ws radial21) 19 1 = true := by decide +kernel
theorem xc21_20 : block (columnOK false false xv21 ws radial21) 20 1 = true := by decide +kernel
theorem xc21_21 : block (columnOK false false xv21 ws radial21) 21 1 = true := by decide +kernel
theorem xc21_22 : block (columnOK false false xv21 ws radial21) 22 1 = true := by decide +kernel
theorem xc21_23 : block (columnOK false false xv21 ws radial21) 23 1 = true := by decide +kernel
theorem xc21_24 : block (columnOK false false xv21 ws radial21) 24 1 = true := by decide +kernel
theorem xc21_25 : block (columnOK false false xv21 ws radial21) 25 1 = true := by decide +kernel
theorem xc21_26 : block (columnOK false false xv21 ws radial21) 26 1 = true := by decide +kernel
theorem xc21_27 : block (columnOK false false xv21 ws radial21) 27 1 = true := by decide +kernel
theorem xc21_28 : block (columnOK false false xv21 ws radial21) 28 1 = true := by decide +kernel
theorem xc21_29 : block (columnOK false false xv21 ws radial21) 29 1 = true := by decide +kernel
theorem xc21_30 : block (columnOK false false xv21 ws radial21) 30 1 = true := by decide +kernel
theorem xc21_31 : block (columnOK false false xv21 ws radial21) 31 1 = true := by decide +kernel
theorem xc21_32 : block (columnOK false false xv21 ws radial21) 32 1 = true := by decide +kernel
theorem xc21_33 : block (columnOK false false xv21 ws radial21) 33 1 = true := by decide +kernel
theorem xc21_34 : block (columnOK false false xv21 ws radial21) 34 1 = true := by decide +kernel
theorem xc21_35 : block (columnOK false false xv21 ws radial21) 35 1 = true := by decide +kernel
theorem xc21_36 : block (columnOK false false xv21 ws radial21) 36 1 = true := by decide +kernel
theorem xc21_37 : block (columnOK false false xv21 ws radial21) 37 1 = true := by decide +kernel
theorem xc21_38 : block (columnOK false false xv21 ws radial21) 38 1 = true := by decide +kernel
theorem xc21_39 : block (columnOK false false xv21 ws radial21) 39 1 = true := by decide +kernel
theorem xc21_40 : block (columnOK false false xv21 ws radial21) 40 1 = true := by decide +kernel
theorem xc21_41 : block (columnOK false false xv21 ws radial21) 41 1 = true := by decide +kernel
theorem xc21_42 : block (columnOK false false xv21 ws radial21) 42 1 = true := by decide +kernel
theorem xc21_43 : block (columnOK false false xv21 ws radial21) 43 1 = true := by decide +kernel
theorem xc21_44 : block (columnOK false false xv21 ws radial21) 44 1 = true := by decide +kernel
theorem xc21_45 : block (columnOK false false xv21 ws radial21) 45 1 = true := by decide +kernel
theorem xc21_46 : block (columnOK false false xv21 ws radial21) 46 1 = true := by decide +kernel
theorem xc21_47 : block (columnOK false false xv21 ws radial21) 47 1 = true := by decide +kernel
theorem xc21_48 : block (columnOK false false xv21 ws radial21) 48 1 = true := by decide +kernel
theorem xc21_49 : block (columnOK false false xv21 ws radial21) 49 1 = true := by decide +kernel
theorem xc21_50 : block (columnOK false false xv21 ws radial21) 50 1 = true := by decide +kernel
theorem xc21_51 : block (columnOK false false xv21 ws radial21) 51 1 = true := by decide +kernel
theorem xc21_52 : block (columnOK false false xv21 ws radial21) 52 1 = true := by decide +kernel
theorem xc21_53 : block (columnOK false false xv21 ws radial21) 53 1 = true := by decide +kernel
theorem xc21_54 : block (columnOK false false xv21 ws radial21) 54 1 = true := by decide +kernel
theorem xc21_55 : block (columnOK false false xv21 ws radial21) 55 1 = true := by decide +kernel
theorem xc21_56 : block (columnOK false false xv21 ws radial21) 56 1 = true := by decide +kernel
theorem xc21_57 : block (columnOK false false xv21 ws radial21) 57 1 = true := by decide +kernel
theorem xc21_58 : block (columnOK false false xv21 ws radial21) 58 1 = true := by decide +kernel
theorem xc21_59 : block (columnOK false false xv21 ws radial21) 59 1 = true := by decide +kernel
theorem xc21_60 : block (columnOK false false xv21 ws radial21) 60 1 = true := by decide +kernel
theorem xc21 : every (columnOK false false xv21 ws radial21) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc21_0 xc21_1 rfl rfl) xc21_2 rfl rfl) xc21_3 rfl rfl) xc21_4 rfl rfl) xc21_5 rfl rfl) xc21_6 rfl rfl) xc21_7 rfl rfl) xc21_8 rfl rfl) xc21_9 rfl rfl) xc21_10 rfl rfl) xc21_11 rfl rfl) xc21_12 rfl rfl) xc21_13 rfl rfl) xc21_14 rfl rfl) xc21_15 rfl rfl) xc21_16 rfl rfl) xc21_17 rfl rfl) xc21_18 rfl rfl) xc21_19 rfl rfl) xc21_20 rfl rfl) xc21_21 rfl rfl) xc21_22 rfl rfl) xc21_23 rfl rfl) xc21_24 rfl rfl) xc21_25 rfl rfl) xc21_26 rfl rfl) xc21_27 rfl rfl) xc21_28 rfl rfl) xc21_29 rfl rfl) xc21_30 rfl rfl) xc21_31 rfl rfl) xc21_32 rfl rfl) xc21_33 rfl rfl) xc21_34 rfl rfl) xc21_35 rfl rfl) xc21_36 rfl rfl) xc21_37 rfl rfl) xc21_38 rfl rfl) xc21_39 rfl rfl) xc21_40 rfl rfl) xc21_41 rfl rfl) xc21_42 rfl rfl) xc21_43 rfl rfl) xc21_44 rfl rfl) xc21_45 rfl rfl) xc21_46 rfl rfl) xc21_47 rfl rfl) xc21_48 rfl rfl) xc21_49 rfl rfl) xc21_50 rfl rfl) xc21_51 rfl rfl) xc21_52 rfl rfl) xc21_53 rfl rfl) xc21_54 rfl rfl) xc21_55 rfl rfl) xc21_56 rfl rfl) xc21_57 rfl rfl) xc21_58 rfl rfl) xc21_59 rfl rfl) xc21_60 rfl rfl)
theorem xl21 : link 514 false false (evenRows (read x21)) xv21 ws radial21 = true :=
  linkFull xt21 xc21 (by decide +kernel)
