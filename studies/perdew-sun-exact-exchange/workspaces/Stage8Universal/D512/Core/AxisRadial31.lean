import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x31 : Data := xTaylor 31
theorem xr31_0 : block (radChecks 31 x31) 0 80 = true := radBlock_to_block 31 x31 0 80 (by decide +kernel)
theorem xr31_1 : block (radChecks 31 x31) 80 80 = true := radBlock_to_block 31 x31 80 80 (by decide +kernel)
theorem xr31_2 : block (radChecks 31 x31) 160 80 = true := radBlock_to_block 31 x31 160 80 (by decide +kernel)
theorem xr31_3 : block (radChecks 31 x31) 240 80 = true := radBlock_to_block 31 x31 240 80 (by decide +kernel)
theorem xr31_4 : block (radChecks 31 x31) 320 80 = true := radBlock_to_block 31 x31 320 80 (by decide +kernel)
theorem xr31_5 : block (radChecks 31 x31) 400 80 = true := radBlock_to_block 31 x31 400 80 (by decide +kernel)
theorem xr31_6 : block (radChecks 31 x31) 480 80 = true := radBlock_to_block 31 x31 480 80 (by decide +kernel)
theorem xr31_7 : block (radChecks 31 x31) 560 80 = true := radBlock_to_block 31 x31 560 80 (by decide +kernel)
theorem xr31_8 : block (radChecks 31 x31) 640 80 = true := radBlock_to_block 31 x31 640 80 (by decide +kernel)
theorem xr31_9 : block (radChecks 31 x31) 720 80 = true := radBlock_to_block 31 x31 720 80 (by decide +kernel)
theorem xr31_10 : block (radChecks 31 x31) 800 80 = true := radBlock_to_block 31 x31 800 80 (by decide +kernel)
theorem xr31_11 : block (radChecks 31 x31) 880 80 = true := radBlock_to_block 31 x31 880 80 (by decide +kernel)
theorem xr31_12 : block (radChecks 31 x31) 960 65 = true := radBlock_to_block 31 x31 960 65 (by decide +kernel)
theorem xr31 : radialOK (xcell 31) (read x31) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr31_0 xr31_1 rfl rfl) xr31_2 rfl rfl) xr31_3 rfl rfl) xr31_4 rfl rfl) xr31_5 rfl rfl) xr31_6 rfl rfl) xr31_7 rfl rfl) xr31_8 rfl rfl) xr31_9 rfl rfl) xr31_10 rfl rfl) xr31_11 rfl rfl) xr31_12 rfl rfl) (by decide +kernel)

def xv31 : PackedRows := xPacked 31
theorem xt31_0 : block (taylorOK (evenRows (read x31)) xv31) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 0 65 (by decide +kernel)
theorem xt31_1 : block (taylorOK (evenRows (read x31)) xv31) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 65 65 (by decide +kernel)
theorem xt31_2 : block (taylorOK (evenRows (read x31)) xv31) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 130 65 (by decide +kernel)
theorem xt31_3 : block (taylorOK (evenRows (read x31)) xv31) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 195 65 (by decide +kernel)
theorem xt31_4 : block (taylorOK (evenRows (read x31)) xv31) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 260 65 (by decide +kernel)
theorem xt31_5 : block (taylorOK (evenRows (read x31)) xv31) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 325 65 (by decide +kernel)
theorem xt31_6 : block (taylorOK (evenRows (read x31)) xv31) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 390 65 (by decide +kernel)
theorem xt31_7 : block (taylorOK (evenRows (read x31)) xv31) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x31 xv31 455 59 (by decide +kernel)
theorem xt31 : every (taylorOK (evenRows (read x31)) xv31) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt31_0 xt31_1 rfl rfl) xt31_2 rfl rfl) xt31_3 rfl rfl) xt31_4 rfl rfl) xt31_5 rfl rfl) xt31_6 rfl rfl) xt31_7 rfl rfl)
theorem xc31_0 : block (columnOK false false xv31 ws radial31) 0 1 = true := by decide +kernel
theorem xc31_1 : block (columnOK false false xv31 ws radial31) 1 1 = true := by decide +kernel
theorem xc31_2 : block (columnOK false false xv31 ws radial31) 2 1 = true := by decide +kernel
theorem xc31_3 : block (columnOK false false xv31 ws radial31) 3 1 = true := by decide +kernel
theorem xc31_4 : block (columnOK false false xv31 ws radial31) 4 1 = true := by decide +kernel
theorem xc31_5 : block (columnOK false false xv31 ws radial31) 5 1 = true := by decide +kernel
theorem xc31_6 : block (columnOK false false xv31 ws radial31) 6 1 = true := by decide +kernel
theorem xc31_7 : block (columnOK false false xv31 ws radial31) 7 1 = true := by decide +kernel
theorem xc31_8 : block (columnOK false false xv31 ws radial31) 8 1 = true := by decide +kernel
theorem xc31_9 : block (columnOK false false xv31 ws radial31) 9 1 = true := by decide +kernel
theorem xc31_10 : block (columnOK false false xv31 ws radial31) 10 1 = true := by decide +kernel
theorem xc31_11 : block (columnOK false false xv31 ws radial31) 11 1 = true := by decide +kernel
theorem xc31_12 : block (columnOK false false xv31 ws radial31) 12 1 = true := by decide +kernel
theorem xc31_13 : block (columnOK false false xv31 ws radial31) 13 1 = true := by decide +kernel
theorem xc31_14 : block (columnOK false false xv31 ws radial31) 14 1 = true := by decide +kernel
theorem xc31_15 : block (columnOK false false xv31 ws radial31) 15 1 = true := by decide +kernel
theorem xc31_16 : block (columnOK false false xv31 ws radial31) 16 1 = true := by decide +kernel
theorem xc31_17 : block (columnOK false false xv31 ws radial31) 17 1 = true := by decide +kernel
theorem xc31_18 : block (columnOK false false xv31 ws radial31) 18 1 = true := by decide +kernel
theorem xc31_19 : block (columnOK false false xv31 ws radial31) 19 1 = true := by decide +kernel
theorem xc31_20 : block (columnOK false false xv31 ws radial31) 20 1 = true := by decide +kernel
theorem xc31_21 : block (columnOK false false xv31 ws radial31) 21 1 = true := by decide +kernel
theorem xc31_22 : block (columnOK false false xv31 ws radial31) 22 1 = true := by decide +kernel
theorem xc31_23 : block (columnOK false false xv31 ws radial31) 23 1 = true := by decide +kernel
theorem xc31_24 : block (columnOK false false xv31 ws radial31) 24 1 = true := by decide +kernel
theorem xc31_25 : block (columnOK false false xv31 ws radial31) 25 1 = true := by decide +kernel
theorem xc31_26 : block (columnOK false false xv31 ws radial31) 26 1 = true := by decide +kernel
theorem xc31_27 : block (columnOK false false xv31 ws radial31) 27 1 = true := by decide +kernel
theorem xc31_28 : block (columnOK false false xv31 ws radial31) 28 1 = true := by decide +kernel
theorem xc31_29 : block (columnOK false false xv31 ws radial31) 29 1 = true := by decide +kernel
theorem xc31_30 : block (columnOK false false xv31 ws radial31) 30 1 = true := by decide +kernel
theorem xc31_31 : block (columnOK false false xv31 ws radial31) 31 1 = true := by decide +kernel
theorem xc31_32 : block (columnOK false false xv31 ws radial31) 32 1 = true := by decide +kernel
theorem xc31_33 : block (columnOK false false xv31 ws radial31) 33 1 = true := by decide +kernel
theorem xc31_34 : block (columnOK false false xv31 ws radial31) 34 1 = true := by decide +kernel
theorem xc31_35 : block (columnOK false false xv31 ws radial31) 35 1 = true := by decide +kernel
theorem xc31_36 : block (columnOK false false xv31 ws radial31) 36 1 = true := by decide +kernel
theorem xc31_37 : block (columnOK false false xv31 ws radial31) 37 1 = true := by decide +kernel
theorem xc31_38 : block (columnOK false false xv31 ws radial31) 38 1 = true := by decide +kernel
theorem xc31_39 : block (columnOK false false xv31 ws radial31) 39 1 = true := by decide +kernel
theorem xc31_40 : block (columnOK false false xv31 ws radial31) 40 1 = true := by decide +kernel
theorem xc31_41 : block (columnOK false false xv31 ws radial31) 41 1 = true := by decide +kernel
theorem xc31_42 : block (columnOK false false xv31 ws radial31) 42 1 = true := by decide +kernel
theorem xc31_43 : block (columnOK false false xv31 ws radial31) 43 1 = true := by decide +kernel
theorem xc31_44 : block (columnOK false false xv31 ws radial31) 44 1 = true := by decide +kernel
theorem xc31_45 : block (columnOK false false xv31 ws radial31) 45 1 = true := by decide +kernel
theorem xc31_46 : block (columnOK false false xv31 ws radial31) 46 1 = true := by decide +kernel
theorem xc31_47 : block (columnOK false false xv31 ws radial31) 47 1 = true := by decide +kernel
theorem xc31_48 : block (columnOK false false xv31 ws radial31) 48 1 = true := by decide +kernel
theorem xc31_49 : block (columnOK false false xv31 ws radial31) 49 1 = true := by decide +kernel
theorem xc31_50 : block (columnOK false false xv31 ws radial31) 50 1 = true := by decide +kernel
theorem xc31_51 : block (columnOK false false xv31 ws radial31) 51 1 = true := by decide +kernel
theorem xc31_52 : block (columnOK false false xv31 ws radial31) 52 1 = true := by decide +kernel
theorem xc31_53 : block (columnOK false false xv31 ws radial31) 53 1 = true := by decide +kernel
theorem xc31_54 : block (columnOK false false xv31 ws radial31) 54 1 = true := by decide +kernel
theorem xc31_55 : block (columnOK false false xv31 ws radial31) 55 1 = true := by decide +kernel
theorem xc31_56 : block (columnOK false false xv31 ws radial31) 56 1 = true := by decide +kernel
theorem xc31_57 : block (columnOK false false xv31 ws radial31) 57 1 = true := by decide +kernel
theorem xc31_58 : block (columnOK false false xv31 ws radial31) 58 1 = true := by decide +kernel
theorem xc31_59 : block (columnOK false false xv31 ws radial31) 59 1 = true := by decide +kernel
theorem xc31_60 : block (columnOK false false xv31 ws radial31) 60 1 = true := by decide +kernel
theorem xc31 : every (columnOK false false xv31 ws radial31) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc31_0 xc31_1 rfl rfl) xc31_2 rfl rfl) xc31_3 rfl rfl) xc31_4 rfl rfl) xc31_5 rfl rfl) xc31_6 rfl rfl) xc31_7 rfl rfl) xc31_8 rfl rfl) xc31_9 rfl rfl) xc31_10 rfl rfl) xc31_11 rfl rfl) xc31_12 rfl rfl) xc31_13 rfl rfl) xc31_14 rfl rfl) xc31_15 rfl rfl) xc31_16 rfl rfl) xc31_17 rfl rfl) xc31_18 rfl rfl) xc31_19 rfl rfl) xc31_20 rfl rfl) xc31_21 rfl rfl) xc31_22 rfl rfl) xc31_23 rfl rfl) xc31_24 rfl rfl) xc31_25 rfl rfl) xc31_26 rfl rfl) xc31_27 rfl rfl) xc31_28 rfl rfl) xc31_29 rfl rfl) xc31_30 rfl rfl) xc31_31 rfl rfl) xc31_32 rfl rfl) xc31_33 rfl rfl) xc31_34 rfl rfl) xc31_35 rfl rfl) xc31_36 rfl rfl) xc31_37 rfl rfl) xc31_38 rfl rfl) xc31_39 rfl rfl) xc31_40 rfl rfl) xc31_41 rfl rfl) xc31_42 rfl rfl) xc31_43 rfl rfl) xc31_44 rfl rfl) xc31_45 rfl rfl) xc31_46 rfl rfl) xc31_47 rfl rfl) xc31_48 rfl rfl) xc31_49 rfl rfl) xc31_50 rfl rfl) xc31_51 rfl rfl) xc31_52 rfl rfl) xc31_53 rfl rfl) xc31_54 rfl rfl) xc31_55 rfl rfl) xc31_56 rfl rfl) xc31_57 rfl rfl) xc31_58 rfl rfl) xc31_59 rfl rfl) xc31_60 rfl rfl)
theorem xl31 : link 514 false false (evenRows (read x31)) xv31 ws radial31 = true :=
  linkFull xt31 xc31 (by decide +kernel)
