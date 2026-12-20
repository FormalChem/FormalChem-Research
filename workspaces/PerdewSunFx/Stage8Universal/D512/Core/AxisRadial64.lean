import Stage8Universal.D512.Core.AxesD512_0
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x64 : Data := xTaylor 64
theorem xr64_0 : block (radChecks 64 x64) 0 80 = true := radBlock_to_block 64 x64 0 80 (by decide +kernel)
theorem xr64_1 : block (radChecks 64 x64) 80 80 = true := radBlock_to_block 64 x64 80 80 (by decide +kernel)
theorem xr64_2 : block (radChecks 64 x64) 160 80 = true := radBlock_to_block 64 x64 160 80 (by decide +kernel)
theorem xr64_3 : block (radChecks 64 x64) 240 80 = true := radBlock_to_block 64 x64 240 80 (by decide +kernel)
theorem xr64_4 : block (radChecks 64 x64) 320 80 = true := radBlock_to_block 64 x64 320 80 (by decide +kernel)
theorem xr64_5 : block (radChecks 64 x64) 400 80 = true := radBlock_to_block 64 x64 400 80 (by decide +kernel)
theorem xr64_6 : block (radChecks 64 x64) 480 80 = true := radBlock_to_block 64 x64 480 80 (by decide +kernel)
theorem xr64_7 : block (radChecks 64 x64) 560 80 = true := radBlock_to_block 64 x64 560 80 (by decide +kernel)
theorem xr64_8 : block (radChecks 64 x64) 640 80 = true := radBlock_to_block 64 x64 640 80 (by decide +kernel)
theorem xr64_9 : block (radChecks 64 x64) 720 80 = true := radBlock_to_block 64 x64 720 80 (by decide +kernel)
theorem xr64_10 : block (radChecks 64 x64) 800 80 = true := radBlock_to_block 64 x64 800 80 (by decide +kernel)
theorem xr64_11 : block (radChecks 64 x64) 880 80 = true := radBlock_to_block 64 x64 880 80 (by decide +kernel)
theorem xr64_12 : block (radChecks 64 x64) 960 65 = true := radBlock_to_block 64 x64 960 65 (by decide +kernel)
theorem xr64 : radialOK (xcell 64) (read x64) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr64_0 xr64_1 rfl rfl) xr64_2 rfl rfl) xr64_3 rfl rfl) xr64_4 rfl rfl) xr64_5 rfl rfl) xr64_6 rfl rfl) xr64_7 rfl rfl) xr64_8 rfl rfl) xr64_9 rfl rfl) xr64_10 rfl rfl) xr64_11 rfl rfl) xr64_12 rfl rfl) (by decide +kernel)

def xv64 : PackedRows := xPacked 64
theorem xt64_0 : block (taylorOK (evenRows (read x64)) xv64) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 0 65 (by decide +kernel)
theorem xt64_1 : block (taylorOK (evenRows (read x64)) xv64) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 65 65 (by decide +kernel)
theorem xt64_2 : block (taylorOK (evenRows (read x64)) xv64) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 130 65 (by decide +kernel)
theorem xt64_3 : block (taylorOK (evenRows (read x64)) xv64) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 195 65 (by decide +kernel)
theorem xt64_4 : block (taylorOK (evenRows (read x64)) xv64) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 260 65 (by decide +kernel)
theorem xt64_5 : block (taylorOK (evenRows (read x64)) xv64) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 325 65 (by decide +kernel)
theorem xt64_6 : block (taylorOK (evenRows (read x64)) xv64) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 390 65 (by decide +kernel)
theorem xt64_7 : block (taylorOK (evenRows (read x64)) xv64) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x64 xv64 455 59 (by decide +kernel)
theorem xt64 : every (taylorOK (evenRows (read x64)) xv64) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt64_0 xt64_1 rfl rfl) xt64_2 rfl rfl) xt64_3 rfl rfl) xt64_4 rfl rfl) xt64_5 rfl rfl) xt64_6 rfl rfl) xt64_7 rfl rfl)
theorem xc64_0 : block (columnOK false false xv64 ws radial64) 0 1 = true := by decide +kernel
theorem xc64_1 : block (columnOK false false xv64 ws radial64) 1 1 = true := by decide +kernel
theorem xc64_2 : block (columnOK false false xv64 ws radial64) 2 1 = true := by decide +kernel
theorem xc64_3 : block (columnOK false false xv64 ws radial64) 3 1 = true := by decide +kernel
theorem xc64_4 : block (columnOK false false xv64 ws radial64) 4 1 = true := by decide +kernel
theorem xc64_5 : block (columnOK false false xv64 ws radial64) 5 1 = true := by decide +kernel
theorem xc64_6 : block (columnOK false false xv64 ws radial64) 6 1 = true := by decide +kernel
theorem xc64_7 : block (columnOK false false xv64 ws radial64) 7 1 = true := by decide +kernel
theorem xc64_8 : block (columnOK false false xv64 ws radial64) 8 1 = true := by decide +kernel
theorem xc64_9 : block (columnOK false false xv64 ws radial64) 9 1 = true := by decide +kernel
theorem xc64_10 : block (columnOK false false xv64 ws radial64) 10 1 = true := by decide +kernel
theorem xc64_11 : block (columnOK false false xv64 ws radial64) 11 1 = true := by decide +kernel
theorem xc64_12 : block (columnOK false false xv64 ws radial64) 12 1 = true := by decide +kernel
theorem xc64_13 : block (columnOK false false xv64 ws radial64) 13 1 = true := by decide +kernel
theorem xc64_14 : block (columnOK false false xv64 ws radial64) 14 1 = true := by decide +kernel
theorem xc64_15 : block (columnOK false false xv64 ws radial64) 15 1 = true := by decide +kernel
theorem xc64_16 : block (columnOK false false xv64 ws radial64) 16 1 = true := by decide +kernel
theorem xc64_17 : block (columnOK false false xv64 ws radial64) 17 1 = true := by decide +kernel
theorem xc64_18 : block (columnOK false false xv64 ws radial64) 18 1 = true := by decide +kernel
theorem xc64_19 : block (columnOK false false xv64 ws radial64) 19 1 = true := by decide +kernel
theorem xc64_20 : block (columnOK false false xv64 ws radial64) 20 1 = true := by decide +kernel
theorem xc64_21 : block (columnOK false false xv64 ws radial64) 21 1 = true := by decide +kernel
theorem xc64_22 : block (columnOK false false xv64 ws radial64) 22 1 = true := by decide +kernel
theorem xc64_23 : block (columnOK false false xv64 ws radial64) 23 1 = true := by decide +kernel
theorem xc64_24 : block (columnOK false false xv64 ws radial64) 24 1 = true := by decide +kernel
theorem xc64_25 : block (columnOK false false xv64 ws radial64) 25 1 = true := by decide +kernel
theorem xc64_26 : block (columnOK false false xv64 ws radial64) 26 1 = true := by decide +kernel
theorem xc64_27 : block (columnOK false false xv64 ws radial64) 27 1 = true := by decide +kernel
theorem xc64_28 : block (columnOK false false xv64 ws radial64) 28 1 = true := by decide +kernel
theorem xc64_29 : block (columnOK false false xv64 ws radial64) 29 1 = true := by decide +kernel
theorem xc64_30 : block (columnOK false false xv64 ws radial64) 30 1 = true := by decide +kernel
theorem xc64_31 : block (columnOK false false xv64 ws radial64) 31 1 = true := by decide +kernel
theorem xc64_32 : block (columnOK false false xv64 ws radial64) 32 1 = true := by decide +kernel
theorem xc64_33 : block (columnOK false false xv64 ws radial64) 33 1 = true := by decide +kernel
theorem xc64_34 : block (columnOK false false xv64 ws radial64) 34 1 = true := by decide +kernel
theorem xc64_35 : block (columnOK false false xv64 ws radial64) 35 1 = true := by decide +kernel
theorem xc64_36 : block (columnOK false false xv64 ws radial64) 36 1 = true := by decide +kernel
theorem xc64_37 : block (columnOK false false xv64 ws radial64) 37 1 = true := by decide +kernel
theorem xc64_38 : block (columnOK false false xv64 ws radial64) 38 1 = true := by decide +kernel
theorem xc64_39 : block (columnOK false false xv64 ws radial64) 39 1 = true := by decide +kernel
theorem xc64_40 : block (columnOK false false xv64 ws radial64) 40 1 = true := by decide +kernel
theorem xc64_41 : block (columnOK false false xv64 ws radial64) 41 1 = true := by decide +kernel
theorem xc64_42 : block (columnOK false false xv64 ws radial64) 42 1 = true := by decide +kernel
theorem xc64_43 : block (columnOK false false xv64 ws radial64) 43 1 = true := by decide +kernel
theorem xc64_44 : block (columnOK false false xv64 ws radial64) 44 1 = true := by decide +kernel
theorem xc64_45 : block (columnOK false false xv64 ws radial64) 45 1 = true := by decide +kernel
theorem xc64_46 : block (columnOK false false xv64 ws radial64) 46 1 = true := by decide +kernel
theorem xc64_47 : block (columnOK false false xv64 ws radial64) 47 1 = true := by decide +kernel
theorem xc64_48 : block (columnOK false false xv64 ws radial64) 48 1 = true := by decide +kernel
theorem xc64_49 : block (columnOK false false xv64 ws radial64) 49 1 = true := by decide +kernel
theorem xc64_50 : block (columnOK false false xv64 ws radial64) 50 1 = true := by decide +kernel
theorem xc64_51 : block (columnOK false false xv64 ws radial64) 51 1 = true := by decide +kernel
theorem xc64_52 : block (columnOK false false xv64 ws radial64) 52 1 = true := by decide +kernel
theorem xc64_53 : block (columnOK false false xv64 ws radial64) 53 1 = true := by decide +kernel
theorem xc64_54 : block (columnOK false false xv64 ws radial64) 54 1 = true := by decide +kernel
theorem xc64_55 : block (columnOK false false xv64 ws radial64) 55 1 = true := by decide +kernel
theorem xc64_56 : block (columnOK false false xv64 ws radial64) 56 1 = true := by decide +kernel
theorem xc64_57 : block (columnOK false false xv64 ws radial64) 57 1 = true := by decide +kernel
theorem xc64_58 : block (columnOK false false xv64 ws radial64) 58 1 = true := by decide +kernel
theorem xc64_59 : block (columnOK false false xv64 ws radial64) 59 1 = true := by decide +kernel
theorem xc64_60 : block (columnOK false false xv64 ws radial64) 60 1 = true := by decide +kernel
theorem xc64 : every (columnOK false false xv64 ws radial64) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc64_0 xc64_1 rfl rfl) xc64_2 rfl rfl) xc64_3 rfl rfl) xc64_4 rfl rfl) xc64_5 rfl rfl) xc64_6 rfl rfl) xc64_7 rfl rfl) xc64_8 rfl rfl) xc64_9 rfl rfl) xc64_10 rfl rfl) xc64_11 rfl rfl) xc64_12 rfl rfl) xc64_13 rfl rfl) xc64_14 rfl rfl) xc64_15 rfl rfl) xc64_16 rfl rfl) xc64_17 rfl rfl) xc64_18 rfl rfl) xc64_19 rfl rfl) xc64_20 rfl rfl) xc64_21 rfl rfl) xc64_22 rfl rfl) xc64_23 rfl rfl) xc64_24 rfl rfl) xc64_25 rfl rfl) xc64_26 rfl rfl) xc64_27 rfl rfl) xc64_28 rfl rfl) xc64_29 rfl rfl) xc64_30 rfl rfl) xc64_31 rfl rfl) xc64_32 rfl rfl) xc64_33 rfl rfl) xc64_34 rfl rfl) xc64_35 rfl rfl) xc64_36 rfl rfl) xc64_37 rfl rfl) xc64_38 rfl rfl) xc64_39 rfl rfl) xc64_40 rfl rfl) xc64_41 rfl rfl) xc64_42 rfl rfl) xc64_43 rfl rfl) xc64_44 rfl rfl) xc64_45 rfl rfl) xc64_46 rfl rfl) xc64_47 rfl rfl) xc64_48 rfl rfl) xc64_49 rfl rfl) xc64_50 rfl rfl) xc64_51 rfl rfl) xc64_52 rfl rfl) xc64_53 rfl rfl) xc64_54 rfl rfl) xc64_55 rfl rfl) xc64_56 rfl rfl) xc64_57 rfl rfl) xc64_58 rfl rfl) xc64_59 rfl rfl) xc64_60 rfl rfl)
theorem xl64 : link 514 false false (evenRows (read x64)) xv64 ws radial64 = true :=
  linkFull xt64 xc64 (by decide +kernel)
