import Stage8Universal.D512.Core.AxesD512_1
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x33 : Data := xTaylor 33
theorem xr33_0 : block (radChecks 33 x33) 0 80 = true := radBlock_to_block 33 x33 0 80 (by decide +kernel)
theorem xr33_1 : block (radChecks 33 x33) 80 80 = true := radBlock_to_block 33 x33 80 80 (by decide +kernel)
theorem xr33_2 : block (radChecks 33 x33) 160 80 = true := radBlock_to_block 33 x33 160 80 (by decide +kernel)
theorem xr33_3 : block (radChecks 33 x33) 240 80 = true := radBlock_to_block 33 x33 240 80 (by decide +kernel)
theorem xr33_4 : block (radChecks 33 x33) 320 80 = true := radBlock_to_block 33 x33 320 80 (by decide +kernel)
theorem xr33_5 : block (radChecks 33 x33) 400 80 = true := radBlock_to_block 33 x33 400 80 (by decide +kernel)
theorem xr33_6 : block (radChecks 33 x33) 480 80 = true := radBlock_to_block 33 x33 480 80 (by decide +kernel)
theorem xr33_7 : block (radChecks 33 x33) 560 80 = true := radBlock_to_block 33 x33 560 80 (by decide +kernel)
theorem xr33_8 : block (radChecks 33 x33) 640 80 = true := radBlock_to_block 33 x33 640 80 (by decide +kernel)
theorem xr33_9 : block (radChecks 33 x33) 720 80 = true := radBlock_to_block 33 x33 720 80 (by decide +kernel)
theorem xr33_10 : block (radChecks 33 x33) 800 80 = true := radBlock_to_block 33 x33 800 80 (by decide +kernel)
theorem xr33_11 : block (radChecks 33 x33) 880 80 = true := radBlock_to_block 33 x33 880 80 (by decide +kernel)
theorem xr33_12 : block (radChecks 33 x33) 960 65 = true := radBlock_to_block 33 x33 960 65 (by decide +kernel)
theorem xr33 : radialOK (xcell 33) (read x33) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr33_0 xr33_1 rfl rfl) xr33_2 rfl rfl) xr33_3 rfl rfl) xr33_4 rfl rfl) xr33_5 rfl rfl) xr33_6 rfl rfl) xr33_7 rfl rfl) xr33_8 rfl rfl) xr33_9 rfl rfl) xr33_10 rfl rfl) xr33_11 rfl rfl) xr33_12 rfl rfl) (by decide +kernel)

def xv33 : PackedRows := xPacked 33
theorem xt33_0 : block (taylorOK (evenRows (read x33)) xv33) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 0 65 (by decide +kernel)
theorem xt33_1 : block (taylorOK (evenRows (read x33)) xv33) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 65 65 (by decide +kernel)
theorem xt33_2 : block (taylorOK (evenRows (read x33)) xv33) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 130 65 (by decide +kernel)
theorem xt33_3 : block (taylorOK (evenRows (read x33)) xv33) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 195 65 (by decide +kernel)
theorem xt33_4 : block (taylorOK (evenRows (read x33)) xv33) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 260 65 (by decide +kernel)
theorem xt33_5 : block (taylorOK (evenRows (read x33)) xv33) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 325 65 (by decide +kernel)
theorem xt33_6 : block (taylorOK (evenRows (read x33)) xv33) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 390 65 (by decide +kernel)
theorem xt33_7 : block (taylorOK (evenRows (read x33)) xv33) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x33 xv33 455 59 (by decide +kernel)
theorem xt33 : every (taylorOK (evenRows (read x33)) xv33) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt33_0 xt33_1 rfl rfl) xt33_2 rfl rfl) xt33_3 rfl rfl) xt33_4 rfl rfl) xt33_5 rfl rfl) xt33_6 rfl rfl) xt33_7 rfl rfl)
theorem xc33_0 : block (columnOK false false xv33 ws radial33) 0 1 = true := by decide +kernel
theorem xc33_1 : block (columnOK false false xv33 ws radial33) 1 1 = true := by decide +kernel
theorem xc33_2 : block (columnOK false false xv33 ws radial33) 2 1 = true := by decide +kernel
theorem xc33_3 : block (columnOK false false xv33 ws radial33) 3 1 = true := by decide +kernel
theorem xc33_4 : block (columnOK false false xv33 ws radial33) 4 1 = true := by decide +kernel
theorem xc33_5 : block (columnOK false false xv33 ws radial33) 5 1 = true := by decide +kernel
theorem xc33_6 : block (columnOK false false xv33 ws radial33) 6 1 = true := by decide +kernel
theorem xc33_7 : block (columnOK false false xv33 ws radial33) 7 1 = true := by decide +kernel
theorem xc33_8 : block (columnOK false false xv33 ws radial33) 8 1 = true := by decide +kernel
theorem xc33_9 : block (columnOK false false xv33 ws radial33) 9 1 = true := by decide +kernel
theorem xc33_10 : block (columnOK false false xv33 ws radial33) 10 1 = true := by decide +kernel
theorem xc33_11 : block (columnOK false false xv33 ws radial33) 11 1 = true := by decide +kernel
theorem xc33_12 : block (columnOK false false xv33 ws radial33) 12 1 = true := by decide +kernel
theorem xc33_13 : block (columnOK false false xv33 ws radial33) 13 1 = true := by decide +kernel
theorem xc33_14 : block (columnOK false false xv33 ws radial33) 14 1 = true := by decide +kernel
theorem xc33_15 : block (columnOK false false xv33 ws radial33) 15 1 = true := by decide +kernel
theorem xc33_16 : block (columnOK false false xv33 ws radial33) 16 1 = true := by decide +kernel
theorem xc33_17 : block (columnOK false false xv33 ws radial33) 17 1 = true := by decide +kernel
theorem xc33_18 : block (columnOK false false xv33 ws radial33) 18 1 = true := by decide +kernel
theorem xc33_19 : block (columnOK false false xv33 ws radial33) 19 1 = true := by decide +kernel
theorem xc33_20 : block (columnOK false false xv33 ws radial33) 20 1 = true := by decide +kernel
theorem xc33_21 : block (columnOK false false xv33 ws radial33) 21 1 = true := by decide +kernel
theorem xc33_22 : block (columnOK false false xv33 ws radial33) 22 1 = true := by decide +kernel
theorem xc33_23 : block (columnOK false false xv33 ws radial33) 23 1 = true := by decide +kernel
theorem xc33_24 : block (columnOK false false xv33 ws radial33) 24 1 = true := by decide +kernel
theorem xc33_25 : block (columnOK false false xv33 ws radial33) 25 1 = true := by decide +kernel
theorem xc33_26 : block (columnOK false false xv33 ws radial33) 26 1 = true := by decide +kernel
theorem xc33_27 : block (columnOK false false xv33 ws radial33) 27 1 = true := by decide +kernel
theorem xc33_28 : block (columnOK false false xv33 ws radial33) 28 1 = true := by decide +kernel
theorem xc33_29 : block (columnOK false false xv33 ws radial33) 29 1 = true := by decide +kernel
theorem xc33_30 : block (columnOK false false xv33 ws radial33) 30 1 = true := by decide +kernel
theorem xc33_31 : block (columnOK false false xv33 ws radial33) 31 1 = true := by decide +kernel
theorem xc33_32 : block (columnOK false false xv33 ws radial33) 32 1 = true := by decide +kernel
theorem xc33_33 : block (columnOK false false xv33 ws radial33) 33 1 = true := by decide +kernel
theorem xc33_34 : block (columnOK false false xv33 ws radial33) 34 1 = true := by decide +kernel
theorem xc33_35 : block (columnOK false false xv33 ws radial33) 35 1 = true := by decide +kernel
theorem xc33_36 : block (columnOK false false xv33 ws radial33) 36 1 = true := by decide +kernel
theorem xc33_37 : block (columnOK false false xv33 ws radial33) 37 1 = true := by decide +kernel
theorem xc33_38 : block (columnOK false false xv33 ws radial33) 38 1 = true := by decide +kernel
theorem xc33_39 : block (columnOK false false xv33 ws radial33) 39 1 = true := by decide +kernel
theorem xc33_40 : block (columnOK false false xv33 ws radial33) 40 1 = true := by decide +kernel
theorem xc33_41 : block (columnOK false false xv33 ws radial33) 41 1 = true := by decide +kernel
theorem xc33_42 : block (columnOK false false xv33 ws radial33) 42 1 = true := by decide +kernel
theorem xc33_43 : block (columnOK false false xv33 ws radial33) 43 1 = true := by decide +kernel
theorem xc33_44 : block (columnOK false false xv33 ws radial33) 44 1 = true := by decide +kernel
theorem xc33_45 : block (columnOK false false xv33 ws radial33) 45 1 = true := by decide +kernel
theorem xc33_46 : block (columnOK false false xv33 ws radial33) 46 1 = true := by decide +kernel
theorem xc33_47 : block (columnOK false false xv33 ws radial33) 47 1 = true := by decide +kernel
theorem xc33_48 : block (columnOK false false xv33 ws radial33) 48 1 = true := by decide +kernel
theorem xc33_49 : block (columnOK false false xv33 ws radial33) 49 1 = true := by decide +kernel
theorem xc33_50 : block (columnOK false false xv33 ws radial33) 50 1 = true := by decide +kernel
theorem xc33_51 : block (columnOK false false xv33 ws radial33) 51 1 = true := by decide +kernel
theorem xc33_52 : block (columnOK false false xv33 ws radial33) 52 1 = true := by decide +kernel
theorem xc33_53 : block (columnOK false false xv33 ws radial33) 53 1 = true := by decide +kernel
theorem xc33_54 : block (columnOK false false xv33 ws radial33) 54 1 = true := by decide +kernel
theorem xc33_55 : block (columnOK false false xv33 ws radial33) 55 1 = true := by decide +kernel
theorem xc33_56 : block (columnOK false false xv33 ws radial33) 56 1 = true := by decide +kernel
theorem xc33_57 : block (columnOK false false xv33 ws radial33) 57 1 = true := by decide +kernel
theorem xc33_58 : block (columnOK false false xv33 ws radial33) 58 1 = true := by decide +kernel
theorem xc33_59 : block (columnOK false false xv33 ws radial33) 59 1 = true := by decide +kernel
theorem xc33_60 : block (columnOK false false xv33 ws radial33) 60 1 = true := by decide +kernel
theorem xc33 : every (columnOK false false xv33 ws radial33) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc33_0 xc33_1 rfl rfl) xc33_2 rfl rfl) xc33_3 rfl rfl) xc33_4 rfl rfl) xc33_5 rfl rfl) xc33_6 rfl rfl) xc33_7 rfl rfl) xc33_8 rfl rfl) xc33_9 rfl rfl) xc33_10 rfl rfl) xc33_11 rfl rfl) xc33_12 rfl rfl) xc33_13 rfl rfl) xc33_14 rfl rfl) xc33_15 rfl rfl) xc33_16 rfl rfl) xc33_17 rfl rfl) xc33_18 rfl rfl) xc33_19 rfl rfl) xc33_20 rfl rfl) xc33_21 rfl rfl) xc33_22 rfl rfl) xc33_23 rfl rfl) xc33_24 rfl rfl) xc33_25 rfl rfl) xc33_26 rfl rfl) xc33_27 rfl rfl) xc33_28 rfl rfl) xc33_29 rfl rfl) xc33_30 rfl rfl) xc33_31 rfl rfl) xc33_32 rfl rfl) xc33_33 rfl rfl) xc33_34 rfl rfl) xc33_35 rfl rfl) xc33_36 rfl rfl) xc33_37 rfl rfl) xc33_38 rfl rfl) xc33_39 rfl rfl) xc33_40 rfl rfl) xc33_41 rfl rfl) xc33_42 rfl rfl) xc33_43 rfl rfl) xc33_44 rfl rfl) xc33_45 rfl rfl) xc33_46 rfl rfl) xc33_47 rfl rfl) xc33_48 rfl rfl) xc33_49 rfl rfl) xc33_50 rfl rfl) xc33_51 rfl rfl) xc33_52 rfl rfl) xc33_53 rfl rfl) xc33_54 rfl rfl) xc33_55 rfl rfl) xc33_56 rfl rfl) xc33_57 rfl rfl) xc33_58 rfl rfl) xc33_59 rfl rfl) xc33_60 rfl rfl)
theorem xl33 : link 514 false false (evenRows (read x33)) xv33 ws radial33 = true :=
  linkFull xt33 xc33 (by decide +kernel)
