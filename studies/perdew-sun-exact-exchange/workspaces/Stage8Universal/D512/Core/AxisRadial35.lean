import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x35 : Data := xTaylor 35
theorem xr35_0 : block (radChecks 35 x35) 0 80 = true := radBlock_to_block 35 x35 0 80 (by decide +kernel)
theorem xr35_1 : block (radChecks 35 x35) 80 80 = true := radBlock_to_block 35 x35 80 80 (by decide +kernel)
theorem xr35_2 : block (radChecks 35 x35) 160 80 = true := radBlock_to_block 35 x35 160 80 (by decide +kernel)
theorem xr35_3 : block (radChecks 35 x35) 240 80 = true := radBlock_to_block 35 x35 240 80 (by decide +kernel)
theorem xr35_4 : block (radChecks 35 x35) 320 80 = true := radBlock_to_block 35 x35 320 80 (by decide +kernel)
theorem xr35_5 : block (radChecks 35 x35) 400 80 = true := radBlock_to_block 35 x35 400 80 (by decide +kernel)
theorem xr35_6 : block (radChecks 35 x35) 480 80 = true := radBlock_to_block 35 x35 480 80 (by decide +kernel)
theorem xr35_7 : block (radChecks 35 x35) 560 80 = true := radBlock_to_block 35 x35 560 80 (by decide +kernel)
theorem xr35_8 : block (radChecks 35 x35) 640 80 = true := radBlock_to_block 35 x35 640 80 (by decide +kernel)
theorem xr35_9 : block (radChecks 35 x35) 720 80 = true := radBlock_to_block 35 x35 720 80 (by decide +kernel)
theorem xr35_10 : block (radChecks 35 x35) 800 80 = true := radBlock_to_block 35 x35 800 80 (by decide +kernel)
theorem xr35_11 : block (radChecks 35 x35) 880 80 = true := radBlock_to_block 35 x35 880 80 (by decide +kernel)
theorem xr35_12 : block (radChecks 35 x35) 960 65 = true := radBlock_to_block 35 x35 960 65 (by decide +kernel)
theorem xr35 : radialOK (xcell 35) (read x35) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr35_0 xr35_1 rfl rfl) xr35_2 rfl rfl) xr35_3 rfl rfl) xr35_4 rfl rfl) xr35_5 rfl rfl) xr35_6 rfl rfl) xr35_7 rfl rfl) xr35_8 rfl rfl) xr35_9 rfl rfl) xr35_10 rfl rfl) xr35_11 rfl rfl) xr35_12 rfl rfl) (by decide +kernel)

def xv35 : PackedRows := xPacked 35
theorem xt35_0 : block (taylorOK (evenRows (read x35)) xv35) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 0 65 (by decide +kernel)
theorem xt35_1 : block (taylorOK (evenRows (read x35)) xv35) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 65 65 (by decide +kernel)
theorem xt35_2 : block (taylorOK (evenRows (read x35)) xv35) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 130 65 (by decide +kernel)
theorem xt35_3 : block (taylorOK (evenRows (read x35)) xv35) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 195 65 (by decide +kernel)
theorem xt35_4 : block (taylorOK (evenRows (read x35)) xv35) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 260 65 (by decide +kernel)
theorem xt35_5 : block (taylorOK (evenRows (read x35)) xv35) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 325 65 (by decide +kernel)
theorem xt35_6 : block (taylorOK (evenRows (read x35)) xv35) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 390 65 (by decide +kernel)
theorem xt35_7 : block (taylorOK (evenRows (read x35)) xv35) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x35 xv35 455 59 (by decide +kernel)
theorem xt35 : every (taylorOK (evenRows (read x35)) xv35) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt35_0 xt35_1 rfl rfl) xt35_2 rfl rfl) xt35_3 rfl rfl) xt35_4 rfl rfl) xt35_5 rfl rfl) xt35_6 rfl rfl) xt35_7 rfl rfl)
theorem xc35_0 : block (columnOK false false xv35 ws radial35) 0 1 = true := by decide +kernel
theorem xc35_1 : block (columnOK false false xv35 ws radial35) 1 1 = true := by decide +kernel
theorem xc35_2 : block (columnOK false false xv35 ws radial35) 2 1 = true := by decide +kernel
theorem xc35_3 : block (columnOK false false xv35 ws radial35) 3 1 = true := by decide +kernel
theorem xc35_4 : block (columnOK false false xv35 ws radial35) 4 1 = true := by decide +kernel
theorem xc35_5 : block (columnOK false false xv35 ws radial35) 5 1 = true := by decide +kernel
theorem xc35_6 : block (columnOK false false xv35 ws radial35) 6 1 = true := by decide +kernel
theorem xc35_7 : block (columnOK false false xv35 ws radial35) 7 1 = true := by decide +kernel
theorem xc35_8 : block (columnOK false false xv35 ws radial35) 8 1 = true := by decide +kernel
theorem xc35_9 : block (columnOK false false xv35 ws radial35) 9 1 = true := by decide +kernel
theorem xc35_10 : block (columnOK false false xv35 ws radial35) 10 1 = true := by decide +kernel
theorem xc35_11 : block (columnOK false false xv35 ws radial35) 11 1 = true := by decide +kernel
theorem xc35_12 : block (columnOK false false xv35 ws radial35) 12 1 = true := by decide +kernel
theorem xc35_13 : block (columnOK false false xv35 ws radial35) 13 1 = true := by decide +kernel
theorem xc35_14 : block (columnOK false false xv35 ws radial35) 14 1 = true := by decide +kernel
theorem xc35_15 : block (columnOK false false xv35 ws radial35) 15 1 = true := by decide +kernel
theorem xc35_16 : block (columnOK false false xv35 ws radial35) 16 1 = true := by decide +kernel
theorem xc35_17 : block (columnOK false false xv35 ws radial35) 17 1 = true := by decide +kernel
theorem xc35_18 : block (columnOK false false xv35 ws radial35) 18 1 = true := by decide +kernel
theorem xc35_19 : block (columnOK false false xv35 ws radial35) 19 1 = true := by decide +kernel
theorem xc35_20 : block (columnOK false false xv35 ws radial35) 20 1 = true := by decide +kernel
theorem xc35_21 : block (columnOK false false xv35 ws radial35) 21 1 = true := by decide +kernel
theorem xc35_22 : block (columnOK false false xv35 ws radial35) 22 1 = true := by decide +kernel
theorem xc35_23 : block (columnOK false false xv35 ws radial35) 23 1 = true := by decide +kernel
theorem xc35_24 : block (columnOK false false xv35 ws radial35) 24 1 = true := by decide +kernel
theorem xc35_25 : block (columnOK false false xv35 ws radial35) 25 1 = true := by decide +kernel
theorem xc35_26 : block (columnOK false false xv35 ws radial35) 26 1 = true := by decide +kernel
theorem xc35_27 : block (columnOK false false xv35 ws radial35) 27 1 = true := by decide +kernel
theorem xc35_28 : block (columnOK false false xv35 ws radial35) 28 1 = true := by decide +kernel
theorem xc35_29 : block (columnOK false false xv35 ws radial35) 29 1 = true := by decide +kernel
theorem xc35_30 : block (columnOK false false xv35 ws radial35) 30 1 = true := by decide +kernel
theorem xc35_31 : block (columnOK false false xv35 ws radial35) 31 1 = true := by decide +kernel
theorem xc35_32 : block (columnOK false false xv35 ws radial35) 32 1 = true := by decide +kernel
theorem xc35_33 : block (columnOK false false xv35 ws radial35) 33 1 = true := by decide +kernel
theorem xc35_34 : block (columnOK false false xv35 ws radial35) 34 1 = true := by decide +kernel
theorem xc35_35 : block (columnOK false false xv35 ws radial35) 35 1 = true := by decide +kernel
theorem xc35_36 : block (columnOK false false xv35 ws radial35) 36 1 = true := by decide +kernel
theorem xc35_37 : block (columnOK false false xv35 ws radial35) 37 1 = true := by decide +kernel
theorem xc35_38 : block (columnOK false false xv35 ws radial35) 38 1 = true := by decide +kernel
theorem xc35_39 : block (columnOK false false xv35 ws radial35) 39 1 = true := by decide +kernel
theorem xc35_40 : block (columnOK false false xv35 ws radial35) 40 1 = true := by decide +kernel
theorem xc35_41 : block (columnOK false false xv35 ws radial35) 41 1 = true := by decide +kernel
theorem xc35_42 : block (columnOK false false xv35 ws radial35) 42 1 = true := by decide +kernel
theorem xc35_43 : block (columnOK false false xv35 ws radial35) 43 1 = true := by decide +kernel
theorem xc35_44 : block (columnOK false false xv35 ws radial35) 44 1 = true := by decide +kernel
theorem xc35_45 : block (columnOK false false xv35 ws radial35) 45 1 = true := by decide +kernel
theorem xc35_46 : block (columnOK false false xv35 ws radial35) 46 1 = true := by decide +kernel
theorem xc35_47 : block (columnOK false false xv35 ws radial35) 47 1 = true := by decide +kernel
theorem xc35_48 : block (columnOK false false xv35 ws radial35) 48 1 = true := by decide +kernel
theorem xc35_49 : block (columnOK false false xv35 ws radial35) 49 1 = true := by decide +kernel
theorem xc35_50 : block (columnOK false false xv35 ws radial35) 50 1 = true := by decide +kernel
theorem xc35_51 : block (columnOK false false xv35 ws radial35) 51 1 = true := by decide +kernel
theorem xc35_52 : block (columnOK false false xv35 ws radial35) 52 1 = true := by decide +kernel
theorem xc35_53 : block (columnOK false false xv35 ws radial35) 53 1 = true := by decide +kernel
theorem xc35_54 : block (columnOK false false xv35 ws radial35) 54 1 = true := by decide +kernel
theorem xc35_55 : block (columnOK false false xv35 ws radial35) 55 1 = true := by decide +kernel
theorem xc35_56 : block (columnOK false false xv35 ws radial35) 56 1 = true := by decide +kernel
theorem xc35_57 : block (columnOK false false xv35 ws radial35) 57 1 = true := by decide +kernel
theorem xc35_58 : block (columnOK false false xv35 ws radial35) 58 1 = true := by decide +kernel
theorem xc35_59 : block (columnOK false false xv35 ws radial35) 59 1 = true := by decide +kernel
theorem xc35_60 : block (columnOK false false xv35 ws radial35) 60 1 = true := by decide +kernel
theorem xc35 : every (columnOK false false xv35 ws radial35) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc35_0 xc35_1 rfl rfl) xc35_2 rfl rfl) xc35_3 rfl rfl) xc35_4 rfl rfl) xc35_5 rfl rfl) xc35_6 rfl rfl) xc35_7 rfl rfl) xc35_8 rfl rfl) xc35_9 rfl rfl) xc35_10 rfl rfl) xc35_11 rfl rfl) xc35_12 rfl rfl) xc35_13 rfl rfl) xc35_14 rfl rfl) xc35_15 rfl rfl) xc35_16 rfl rfl) xc35_17 rfl rfl) xc35_18 rfl rfl) xc35_19 rfl rfl) xc35_20 rfl rfl) xc35_21 rfl rfl) xc35_22 rfl rfl) xc35_23 rfl rfl) xc35_24 rfl rfl) xc35_25 rfl rfl) xc35_26 rfl rfl) xc35_27 rfl rfl) xc35_28 rfl rfl) xc35_29 rfl rfl) xc35_30 rfl rfl) xc35_31 rfl rfl) xc35_32 rfl rfl) xc35_33 rfl rfl) xc35_34 rfl rfl) xc35_35 rfl rfl) xc35_36 rfl rfl) xc35_37 rfl rfl) xc35_38 rfl rfl) xc35_39 rfl rfl) xc35_40 rfl rfl) xc35_41 rfl rfl) xc35_42 rfl rfl) xc35_43 rfl rfl) xc35_44 rfl rfl) xc35_45 rfl rfl) xc35_46 rfl rfl) xc35_47 rfl rfl) xc35_48 rfl rfl) xc35_49 rfl rfl) xc35_50 rfl rfl) xc35_51 rfl rfl) xc35_52 rfl rfl) xc35_53 rfl rfl) xc35_54 rfl rfl) xc35_55 rfl rfl) xc35_56 rfl rfl) xc35_57 rfl rfl) xc35_58 rfl rfl) xc35_59 rfl rfl) xc35_60 rfl rfl)
theorem xl35 : link 514 false false (evenRows (read x35)) xv35 ws radial35 = true :=
  linkFull xt35 xc35 (by decide +kernel)
