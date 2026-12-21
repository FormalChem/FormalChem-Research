import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x77 : Data := xTaylor 77
theorem xr77_0 : block (radChecks 77 x77) 0 80 = true := radBlock_to_block 77 x77 0 80 (by decide +kernel)
theorem xr77_1 : block (radChecks 77 x77) 80 80 = true := radBlock_to_block 77 x77 80 80 (by decide +kernel)
theorem xr77_2 : block (radChecks 77 x77) 160 80 = true := radBlock_to_block 77 x77 160 80 (by decide +kernel)
theorem xr77_3 : block (radChecks 77 x77) 240 80 = true := radBlock_to_block 77 x77 240 80 (by decide +kernel)
theorem xr77_4 : block (radChecks 77 x77) 320 80 = true := radBlock_to_block 77 x77 320 80 (by decide +kernel)
theorem xr77_5 : block (radChecks 77 x77) 400 80 = true := radBlock_to_block 77 x77 400 80 (by decide +kernel)
theorem xr77_6 : block (radChecks 77 x77) 480 80 = true := radBlock_to_block 77 x77 480 80 (by decide +kernel)
theorem xr77_7 : block (radChecks 77 x77) 560 80 = true := radBlock_to_block 77 x77 560 80 (by decide +kernel)
theorem xr77_8 : block (radChecks 77 x77) 640 80 = true := radBlock_to_block 77 x77 640 80 (by decide +kernel)
theorem xr77_9 : block (radChecks 77 x77) 720 80 = true := radBlock_to_block 77 x77 720 80 (by decide +kernel)
theorem xr77_10 : block (radChecks 77 x77) 800 80 = true := radBlock_to_block 77 x77 800 80 (by decide +kernel)
theorem xr77_11 : block (radChecks 77 x77) 880 80 = true := radBlock_to_block 77 x77 880 80 (by decide +kernel)
theorem xr77_12 : block (radChecks 77 x77) 960 65 = true := radBlock_to_block 77 x77 960 65 (by decide +kernel)
theorem xr77 : radialOK (xcell 77) (read x77) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr77_0 xr77_1 rfl rfl) xr77_2 rfl rfl) xr77_3 rfl rfl) xr77_4 rfl rfl) xr77_5 rfl rfl) xr77_6 rfl rfl) xr77_7 rfl rfl) xr77_8 rfl rfl) xr77_9 rfl rfl) xr77_10 rfl rfl) xr77_11 rfl rfl) xr77_12 rfl rfl) (by decide +kernel)

def xv77 : PackedRows := xPacked 77
theorem xt77_0 : block (taylorOK (evenRows (read x77)) xv77) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 0 65 (by decide +kernel)
theorem xt77_1 : block (taylorOK (evenRows (read x77)) xv77) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 65 65 (by decide +kernel)
theorem xt77_2 : block (taylorOK (evenRows (read x77)) xv77) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 130 65 (by decide +kernel)
theorem xt77_3 : block (taylorOK (evenRows (read x77)) xv77) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 195 65 (by decide +kernel)
theorem xt77_4 : block (taylorOK (evenRows (read x77)) xv77) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 260 65 (by decide +kernel)
theorem xt77_5 : block (taylorOK (evenRows (read x77)) xv77) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 325 65 (by decide +kernel)
theorem xt77_6 : block (taylorOK (evenRows (read x77)) xv77) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 390 65 (by decide +kernel)
theorem xt77_7 : block (taylorOK (evenRows (read x77)) xv77) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x77 xv77 455 59 (by decide +kernel)
theorem xt77 : every (taylorOK (evenRows (read x77)) xv77) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt77_0 xt77_1 rfl rfl) xt77_2 rfl rfl) xt77_3 rfl rfl) xt77_4 rfl rfl) xt77_5 rfl rfl) xt77_6 rfl rfl) xt77_7 rfl rfl)
theorem xc77_0 : block (columnOK false false xv77 ws radial77) 0 1 = true := by decide +kernel
theorem xc77_1 : block (columnOK false false xv77 ws radial77) 1 1 = true := by decide +kernel
theorem xc77_2 : block (columnOK false false xv77 ws radial77) 2 1 = true := by decide +kernel
theorem xc77_3 : block (columnOK false false xv77 ws radial77) 3 1 = true := by decide +kernel
theorem xc77_4 : block (columnOK false false xv77 ws radial77) 4 1 = true := by decide +kernel
theorem xc77_5 : block (columnOK false false xv77 ws radial77) 5 1 = true := by decide +kernel
theorem xc77_6 : block (columnOK false false xv77 ws radial77) 6 1 = true := by decide +kernel
theorem xc77_7 : block (columnOK false false xv77 ws radial77) 7 1 = true := by decide +kernel
theorem xc77_8 : block (columnOK false false xv77 ws radial77) 8 1 = true := by decide +kernel
theorem xc77_9 : block (columnOK false false xv77 ws radial77) 9 1 = true := by decide +kernel
theorem xc77_10 : block (columnOK false false xv77 ws radial77) 10 1 = true := by decide +kernel
theorem xc77_11 : block (columnOK false false xv77 ws radial77) 11 1 = true := by decide +kernel
theorem xc77_12 : block (columnOK false false xv77 ws radial77) 12 1 = true := by decide +kernel
theorem xc77_13 : block (columnOK false false xv77 ws radial77) 13 1 = true := by decide +kernel
theorem xc77_14 : block (columnOK false false xv77 ws radial77) 14 1 = true := by decide +kernel
theorem xc77_15 : block (columnOK false false xv77 ws radial77) 15 1 = true := by decide +kernel
theorem xc77_16 : block (columnOK false false xv77 ws radial77) 16 1 = true := by decide +kernel
theorem xc77_17 : block (columnOK false false xv77 ws radial77) 17 1 = true := by decide +kernel
theorem xc77_18 : block (columnOK false false xv77 ws radial77) 18 1 = true := by decide +kernel
theorem xc77_19 : block (columnOK false false xv77 ws radial77) 19 1 = true := by decide +kernel
theorem xc77_20 : block (columnOK false false xv77 ws radial77) 20 1 = true := by decide +kernel
theorem xc77_21 : block (columnOK false false xv77 ws radial77) 21 1 = true := by decide +kernel
theorem xc77_22 : block (columnOK false false xv77 ws radial77) 22 1 = true := by decide +kernel
theorem xc77_23 : block (columnOK false false xv77 ws radial77) 23 1 = true := by decide +kernel
theorem xc77_24 : block (columnOK false false xv77 ws radial77) 24 1 = true := by decide +kernel
theorem xc77_25 : block (columnOK false false xv77 ws radial77) 25 1 = true := by decide +kernel
theorem xc77_26 : block (columnOK false false xv77 ws radial77) 26 1 = true := by decide +kernel
theorem xc77_27 : block (columnOK false false xv77 ws radial77) 27 1 = true := by decide +kernel
theorem xc77_28 : block (columnOK false false xv77 ws radial77) 28 1 = true := by decide +kernel
theorem xc77_29 : block (columnOK false false xv77 ws radial77) 29 1 = true := by decide +kernel
theorem xc77_30 : block (columnOK false false xv77 ws radial77) 30 1 = true := by decide +kernel
theorem xc77_31 : block (columnOK false false xv77 ws radial77) 31 1 = true := by decide +kernel
theorem xc77_32 : block (columnOK false false xv77 ws radial77) 32 1 = true := by decide +kernel
theorem xc77_33 : block (columnOK false false xv77 ws radial77) 33 1 = true := by decide +kernel
theorem xc77_34 : block (columnOK false false xv77 ws radial77) 34 1 = true := by decide +kernel
theorem xc77_35 : block (columnOK false false xv77 ws radial77) 35 1 = true := by decide +kernel
theorem xc77_36 : block (columnOK false false xv77 ws radial77) 36 1 = true := by decide +kernel
theorem xc77_37 : block (columnOK false false xv77 ws radial77) 37 1 = true := by decide +kernel
theorem xc77_38 : block (columnOK false false xv77 ws radial77) 38 1 = true := by decide +kernel
theorem xc77_39 : block (columnOK false false xv77 ws radial77) 39 1 = true := by decide +kernel
theorem xc77_40 : block (columnOK false false xv77 ws radial77) 40 1 = true := by decide +kernel
theorem xc77_41 : block (columnOK false false xv77 ws radial77) 41 1 = true := by decide +kernel
theorem xc77_42 : block (columnOK false false xv77 ws radial77) 42 1 = true := by decide +kernel
theorem xc77_43 : block (columnOK false false xv77 ws radial77) 43 1 = true := by decide +kernel
theorem xc77_44 : block (columnOK false false xv77 ws radial77) 44 1 = true := by decide +kernel
theorem xc77_45 : block (columnOK false false xv77 ws radial77) 45 1 = true := by decide +kernel
theorem xc77_46 : block (columnOK false false xv77 ws radial77) 46 1 = true := by decide +kernel
theorem xc77_47 : block (columnOK false false xv77 ws radial77) 47 1 = true := by decide +kernel
theorem xc77_48 : block (columnOK false false xv77 ws radial77) 48 1 = true := by decide +kernel
theorem xc77_49 : block (columnOK false false xv77 ws radial77) 49 1 = true := by decide +kernel
theorem xc77_50 : block (columnOK false false xv77 ws radial77) 50 1 = true := by decide +kernel
theorem xc77_51 : block (columnOK false false xv77 ws radial77) 51 1 = true := by decide +kernel
theorem xc77_52 : block (columnOK false false xv77 ws radial77) 52 1 = true := by decide +kernel
theorem xc77_53 : block (columnOK false false xv77 ws radial77) 53 1 = true := by decide +kernel
theorem xc77_54 : block (columnOK false false xv77 ws radial77) 54 1 = true := by decide +kernel
theorem xc77_55 : block (columnOK false false xv77 ws radial77) 55 1 = true := by decide +kernel
theorem xc77_56 : block (columnOK false false xv77 ws radial77) 56 1 = true := by decide +kernel
theorem xc77_57 : block (columnOK false false xv77 ws radial77) 57 1 = true := by decide +kernel
theorem xc77_58 : block (columnOK false false xv77 ws radial77) 58 1 = true := by decide +kernel
theorem xc77_59 : block (columnOK false false xv77 ws radial77) 59 1 = true := by decide +kernel
theorem xc77_60 : block (columnOK false false xv77 ws radial77) 60 1 = true := by decide +kernel
theorem xc77 : every (columnOK false false xv77 ws radial77) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc77_0 xc77_1 rfl rfl) xc77_2 rfl rfl) xc77_3 rfl rfl) xc77_4 rfl rfl) xc77_5 rfl rfl) xc77_6 rfl rfl) xc77_7 rfl rfl) xc77_8 rfl rfl) xc77_9 rfl rfl) xc77_10 rfl rfl) xc77_11 rfl rfl) xc77_12 rfl rfl) xc77_13 rfl rfl) xc77_14 rfl rfl) xc77_15 rfl rfl) xc77_16 rfl rfl) xc77_17 rfl rfl) xc77_18 rfl rfl) xc77_19 rfl rfl) xc77_20 rfl rfl) xc77_21 rfl rfl) xc77_22 rfl rfl) xc77_23 rfl rfl) xc77_24 rfl rfl) xc77_25 rfl rfl) xc77_26 rfl rfl) xc77_27 rfl rfl) xc77_28 rfl rfl) xc77_29 rfl rfl) xc77_30 rfl rfl) xc77_31 rfl rfl) xc77_32 rfl rfl) xc77_33 rfl rfl) xc77_34 rfl rfl) xc77_35 rfl rfl) xc77_36 rfl rfl) xc77_37 rfl rfl) xc77_38 rfl rfl) xc77_39 rfl rfl) xc77_40 rfl rfl) xc77_41 rfl rfl) xc77_42 rfl rfl) xc77_43 rfl rfl) xc77_44 rfl rfl) xc77_45 rfl rfl) xc77_46 rfl rfl) xc77_47 rfl rfl) xc77_48 rfl rfl) xc77_49 rfl rfl) xc77_50 rfl rfl) xc77_51 rfl rfl) xc77_52 rfl rfl) xc77_53 rfl rfl) xc77_54 rfl rfl) xc77_55 rfl rfl) xc77_56 rfl rfl) xc77_57 rfl rfl) xc77_58 rfl rfl) xc77_59 rfl rfl) xc77_60 rfl rfl)
theorem xl77 : link 514 false false (evenRows (read x77)) xv77 ws radial77 = true :=
  linkFull xt77 xc77 (by decide +kernel)
