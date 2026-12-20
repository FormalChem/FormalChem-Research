import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x27 : Data := xTaylor 27
theorem xr27_0 : block (radChecks 27 x27) 0 80 = true := radBlock_to_block 27 x27 0 80 (by decide +kernel)
theorem xr27_1 : block (radChecks 27 x27) 80 80 = true := radBlock_to_block 27 x27 80 80 (by decide +kernel)
theorem xr27_2 : block (radChecks 27 x27) 160 80 = true := radBlock_to_block 27 x27 160 80 (by decide +kernel)
theorem xr27_3 : block (radChecks 27 x27) 240 80 = true := radBlock_to_block 27 x27 240 80 (by decide +kernel)
theorem xr27_4 : block (radChecks 27 x27) 320 80 = true := radBlock_to_block 27 x27 320 80 (by decide +kernel)
theorem xr27_5 : block (radChecks 27 x27) 400 80 = true := radBlock_to_block 27 x27 400 80 (by decide +kernel)
theorem xr27_6 : block (radChecks 27 x27) 480 80 = true := radBlock_to_block 27 x27 480 80 (by decide +kernel)
theorem xr27_7 : block (radChecks 27 x27) 560 80 = true := radBlock_to_block 27 x27 560 80 (by decide +kernel)
theorem xr27_8 : block (radChecks 27 x27) 640 80 = true := radBlock_to_block 27 x27 640 80 (by decide +kernel)
theorem xr27_9 : block (radChecks 27 x27) 720 80 = true := radBlock_to_block 27 x27 720 80 (by decide +kernel)
theorem xr27_10 : block (radChecks 27 x27) 800 80 = true := radBlock_to_block 27 x27 800 80 (by decide +kernel)
theorem xr27_11 : block (radChecks 27 x27) 880 80 = true := radBlock_to_block 27 x27 880 80 (by decide +kernel)
theorem xr27_12 : block (radChecks 27 x27) 960 65 = true := radBlock_to_block 27 x27 960 65 (by decide +kernel)
theorem xr27 : radialOK (xcell 27) (read x27) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr27_0 xr27_1 rfl rfl) xr27_2 rfl rfl) xr27_3 rfl rfl) xr27_4 rfl rfl) xr27_5 rfl rfl) xr27_6 rfl rfl) xr27_7 rfl rfl) xr27_8 rfl rfl) xr27_9 rfl rfl) xr27_10 rfl rfl) xr27_11 rfl rfl) xr27_12 rfl rfl) (by decide +kernel)

def xv27 : PackedRows := xPacked 27
theorem xt27_0 : block (taylorOK (evenRows (read x27)) xv27) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 0 65 (by decide +kernel)
theorem xt27_1 : block (taylorOK (evenRows (read x27)) xv27) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 65 65 (by decide +kernel)
theorem xt27_2 : block (taylorOK (evenRows (read x27)) xv27) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 130 65 (by decide +kernel)
theorem xt27_3 : block (taylorOK (evenRows (read x27)) xv27) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 195 65 (by decide +kernel)
theorem xt27_4 : block (taylorOK (evenRows (read x27)) xv27) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 260 65 (by decide +kernel)
theorem xt27_5 : block (taylorOK (evenRows (read x27)) xv27) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 325 65 (by decide +kernel)
theorem xt27_6 : block (taylorOK (evenRows (read x27)) xv27) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 390 65 (by decide +kernel)
theorem xt27_7 : block (taylorOK (evenRows (read x27)) xv27) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x27 xv27 455 59 (by decide +kernel)
theorem xt27 : every (taylorOK (evenRows (read x27)) xv27) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt27_0 xt27_1 rfl rfl) xt27_2 rfl rfl) xt27_3 rfl rfl) xt27_4 rfl rfl) xt27_5 rfl rfl) xt27_6 rfl rfl) xt27_7 rfl rfl)
theorem xc27_0 : block (columnOK false false xv27 ws radial27) 0 1 = true := by decide +kernel
theorem xc27_1 : block (columnOK false false xv27 ws radial27) 1 1 = true := by decide +kernel
theorem xc27_2 : block (columnOK false false xv27 ws radial27) 2 1 = true := by decide +kernel
theorem xc27_3 : block (columnOK false false xv27 ws radial27) 3 1 = true := by decide +kernel
theorem xc27_4 : block (columnOK false false xv27 ws radial27) 4 1 = true := by decide +kernel
theorem xc27_5 : block (columnOK false false xv27 ws radial27) 5 1 = true := by decide +kernel
theorem xc27_6 : block (columnOK false false xv27 ws radial27) 6 1 = true := by decide +kernel
theorem xc27_7 : block (columnOK false false xv27 ws radial27) 7 1 = true := by decide +kernel
theorem xc27_8 : block (columnOK false false xv27 ws radial27) 8 1 = true := by decide +kernel
theorem xc27_9 : block (columnOK false false xv27 ws radial27) 9 1 = true := by decide +kernel
theorem xc27_10 : block (columnOK false false xv27 ws radial27) 10 1 = true := by decide +kernel
theorem xc27_11 : block (columnOK false false xv27 ws radial27) 11 1 = true := by decide +kernel
theorem xc27_12 : block (columnOK false false xv27 ws radial27) 12 1 = true := by decide +kernel
theorem xc27_13 : block (columnOK false false xv27 ws radial27) 13 1 = true := by decide +kernel
theorem xc27_14 : block (columnOK false false xv27 ws radial27) 14 1 = true := by decide +kernel
theorem xc27_15 : block (columnOK false false xv27 ws radial27) 15 1 = true := by decide +kernel
theorem xc27_16 : block (columnOK false false xv27 ws radial27) 16 1 = true := by decide +kernel
theorem xc27_17 : block (columnOK false false xv27 ws radial27) 17 1 = true := by decide +kernel
theorem xc27_18 : block (columnOK false false xv27 ws radial27) 18 1 = true := by decide +kernel
theorem xc27_19 : block (columnOK false false xv27 ws radial27) 19 1 = true := by decide +kernel
theorem xc27_20 : block (columnOK false false xv27 ws radial27) 20 1 = true := by decide +kernel
theorem xc27_21 : block (columnOK false false xv27 ws radial27) 21 1 = true := by decide +kernel
theorem xc27_22 : block (columnOK false false xv27 ws radial27) 22 1 = true := by decide +kernel
theorem xc27_23 : block (columnOK false false xv27 ws radial27) 23 1 = true := by decide +kernel
theorem xc27_24 : block (columnOK false false xv27 ws radial27) 24 1 = true := by decide +kernel
theorem xc27_25 : block (columnOK false false xv27 ws radial27) 25 1 = true := by decide +kernel
theorem xc27_26 : block (columnOK false false xv27 ws radial27) 26 1 = true := by decide +kernel
theorem xc27_27 : block (columnOK false false xv27 ws radial27) 27 1 = true := by decide +kernel
theorem xc27_28 : block (columnOK false false xv27 ws radial27) 28 1 = true := by decide +kernel
theorem xc27_29 : block (columnOK false false xv27 ws radial27) 29 1 = true := by decide +kernel
theorem xc27_30 : block (columnOK false false xv27 ws radial27) 30 1 = true := by decide +kernel
theorem xc27_31 : block (columnOK false false xv27 ws radial27) 31 1 = true := by decide +kernel
theorem xc27_32 : block (columnOK false false xv27 ws radial27) 32 1 = true := by decide +kernel
theorem xc27_33 : block (columnOK false false xv27 ws radial27) 33 1 = true := by decide +kernel
theorem xc27_34 : block (columnOK false false xv27 ws radial27) 34 1 = true := by decide +kernel
theorem xc27_35 : block (columnOK false false xv27 ws radial27) 35 1 = true := by decide +kernel
theorem xc27_36 : block (columnOK false false xv27 ws radial27) 36 1 = true := by decide +kernel
theorem xc27_37 : block (columnOK false false xv27 ws radial27) 37 1 = true := by decide +kernel
theorem xc27_38 : block (columnOK false false xv27 ws radial27) 38 1 = true := by decide +kernel
theorem xc27_39 : block (columnOK false false xv27 ws radial27) 39 1 = true := by decide +kernel
theorem xc27_40 : block (columnOK false false xv27 ws radial27) 40 1 = true := by decide +kernel
theorem xc27_41 : block (columnOK false false xv27 ws radial27) 41 1 = true := by decide +kernel
theorem xc27_42 : block (columnOK false false xv27 ws radial27) 42 1 = true := by decide +kernel
theorem xc27_43 : block (columnOK false false xv27 ws radial27) 43 1 = true := by decide +kernel
theorem xc27_44 : block (columnOK false false xv27 ws radial27) 44 1 = true := by decide +kernel
theorem xc27_45 : block (columnOK false false xv27 ws radial27) 45 1 = true := by decide +kernel
theorem xc27_46 : block (columnOK false false xv27 ws radial27) 46 1 = true := by decide +kernel
theorem xc27_47 : block (columnOK false false xv27 ws radial27) 47 1 = true := by decide +kernel
theorem xc27_48 : block (columnOK false false xv27 ws radial27) 48 1 = true := by decide +kernel
theorem xc27_49 : block (columnOK false false xv27 ws radial27) 49 1 = true := by decide +kernel
theorem xc27_50 : block (columnOK false false xv27 ws radial27) 50 1 = true := by decide +kernel
theorem xc27_51 : block (columnOK false false xv27 ws radial27) 51 1 = true := by decide +kernel
theorem xc27_52 : block (columnOK false false xv27 ws radial27) 52 1 = true := by decide +kernel
theorem xc27_53 : block (columnOK false false xv27 ws radial27) 53 1 = true := by decide +kernel
theorem xc27_54 : block (columnOK false false xv27 ws radial27) 54 1 = true := by decide +kernel
theorem xc27_55 : block (columnOK false false xv27 ws radial27) 55 1 = true := by decide +kernel
theorem xc27_56 : block (columnOK false false xv27 ws radial27) 56 1 = true := by decide +kernel
theorem xc27_57 : block (columnOK false false xv27 ws radial27) 57 1 = true := by decide +kernel
theorem xc27_58 : block (columnOK false false xv27 ws radial27) 58 1 = true := by decide +kernel
theorem xc27_59 : block (columnOK false false xv27 ws radial27) 59 1 = true := by decide +kernel
theorem xc27_60 : block (columnOK false false xv27 ws radial27) 60 1 = true := by decide +kernel
theorem xc27 : every (columnOK false false xv27 ws radial27) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc27_0 xc27_1 rfl rfl) xc27_2 rfl rfl) xc27_3 rfl rfl) xc27_4 rfl rfl) xc27_5 rfl rfl) xc27_6 rfl rfl) xc27_7 rfl rfl) xc27_8 rfl rfl) xc27_9 rfl rfl) xc27_10 rfl rfl) xc27_11 rfl rfl) xc27_12 rfl rfl) xc27_13 rfl rfl) xc27_14 rfl rfl) xc27_15 rfl rfl) xc27_16 rfl rfl) xc27_17 rfl rfl) xc27_18 rfl rfl) xc27_19 rfl rfl) xc27_20 rfl rfl) xc27_21 rfl rfl) xc27_22 rfl rfl) xc27_23 rfl rfl) xc27_24 rfl rfl) xc27_25 rfl rfl) xc27_26 rfl rfl) xc27_27 rfl rfl) xc27_28 rfl rfl) xc27_29 rfl rfl) xc27_30 rfl rfl) xc27_31 rfl rfl) xc27_32 rfl rfl) xc27_33 rfl rfl) xc27_34 rfl rfl) xc27_35 rfl rfl) xc27_36 rfl rfl) xc27_37 rfl rfl) xc27_38 rfl rfl) xc27_39 rfl rfl) xc27_40 rfl rfl) xc27_41 rfl rfl) xc27_42 rfl rfl) xc27_43 rfl rfl) xc27_44 rfl rfl) xc27_45 rfl rfl) xc27_46 rfl rfl) xc27_47 rfl rfl) xc27_48 rfl rfl) xc27_49 rfl rfl) xc27_50 rfl rfl) xc27_51 rfl rfl) xc27_52 rfl rfl) xc27_53 rfl rfl) xc27_54 rfl rfl) xc27_55 rfl rfl) xc27_56 rfl rfl) xc27_57 rfl rfl) xc27_58 rfl rfl) xc27_59 rfl rfl) xc27_60 rfl rfl)
theorem xl27 : link 514 false false (evenRows (read x27)) xv27 ws radial27 = true :=
  linkFull xt27 xc27 (by decide +kernel)
