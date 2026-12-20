import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x89 : Data := xTaylor 89
theorem xr89_0 : block (radChecks 89 x89) 0 80 = true := radBlock_to_block 89 x89 0 80 (by decide +kernel)
theorem xr89_1 : block (radChecks 89 x89) 80 80 = true := radBlock_to_block 89 x89 80 80 (by decide +kernel)
theorem xr89_2 : block (radChecks 89 x89) 160 80 = true := radBlock_to_block 89 x89 160 80 (by decide +kernel)
theorem xr89_3 : block (radChecks 89 x89) 240 80 = true := radBlock_to_block 89 x89 240 80 (by decide +kernel)
theorem xr89_4 : block (radChecks 89 x89) 320 80 = true := radBlock_to_block 89 x89 320 80 (by decide +kernel)
theorem xr89_5 : block (radChecks 89 x89) 400 80 = true := radBlock_to_block 89 x89 400 80 (by decide +kernel)
theorem xr89_6 : block (radChecks 89 x89) 480 80 = true := radBlock_to_block 89 x89 480 80 (by decide +kernel)
theorem xr89_7 : block (radChecks 89 x89) 560 80 = true := radBlock_to_block 89 x89 560 80 (by decide +kernel)
theorem xr89_8 : block (radChecks 89 x89) 640 80 = true := radBlock_to_block 89 x89 640 80 (by decide +kernel)
theorem xr89_9 : block (radChecks 89 x89) 720 80 = true := radBlock_to_block 89 x89 720 80 (by decide +kernel)
theorem xr89_10 : block (radChecks 89 x89) 800 80 = true := radBlock_to_block 89 x89 800 80 (by decide +kernel)
theorem xr89_11 : block (radChecks 89 x89) 880 80 = true := radBlock_to_block 89 x89 880 80 (by decide +kernel)
theorem xr89_12 : block (radChecks 89 x89) 960 65 = true := radBlock_to_block 89 x89 960 65 (by decide +kernel)
theorem xr89 : radialOK (xcell 89) (read x89) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr89_0 xr89_1 rfl rfl) xr89_2 rfl rfl) xr89_3 rfl rfl) xr89_4 rfl rfl) xr89_5 rfl rfl) xr89_6 rfl rfl) xr89_7 rfl rfl) xr89_8 rfl rfl) xr89_9 rfl rfl) xr89_10 rfl rfl) xr89_11 rfl rfl) xr89_12 rfl rfl) (by decide +kernel)

def xv89 : PackedRows := xPacked 89
theorem xt89_0 : block (taylorOK (evenRows (read x89)) xv89) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 0 65 (by decide +kernel)
theorem xt89_1 : block (taylorOK (evenRows (read x89)) xv89) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 65 65 (by decide +kernel)
theorem xt89_2 : block (taylorOK (evenRows (read x89)) xv89) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 130 65 (by decide +kernel)
theorem xt89_3 : block (taylorOK (evenRows (read x89)) xv89) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 195 65 (by decide +kernel)
theorem xt89_4 : block (taylorOK (evenRows (read x89)) xv89) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 260 65 (by decide +kernel)
theorem xt89_5 : block (taylorOK (evenRows (read x89)) xv89) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 325 65 (by decide +kernel)
theorem xt89_6 : block (taylorOK (evenRows (read x89)) xv89) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 390 65 (by decide +kernel)
theorem xt89_7 : block (taylorOK (evenRows (read x89)) xv89) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x89 xv89 455 59 (by decide +kernel)
theorem xt89 : every (taylorOK (evenRows (read x89)) xv89) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt89_0 xt89_1 rfl rfl) xt89_2 rfl rfl) xt89_3 rfl rfl) xt89_4 rfl rfl) xt89_5 rfl rfl) xt89_6 rfl rfl) xt89_7 rfl rfl)
theorem xc89_0 : block (columnOK false false xv89 ws radial89) 0 1 = true := by decide +kernel
theorem xc89_1 : block (columnOK false false xv89 ws radial89) 1 1 = true := by decide +kernel
theorem xc89_2 : block (columnOK false false xv89 ws radial89) 2 1 = true := by decide +kernel
theorem xc89_3 : block (columnOK false false xv89 ws radial89) 3 1 = true := by decide +kernel
theorem xc89_4 : block (columnOK false false xv89 ws radial89) 4 1 = true := by decide +kernel
theorem xc89_5 : block (columnOK false false xv89 ws radial89) 5 1 = true := by decide +kernel
theorem xc89_6 : block (columnOK false false xv89 ws radial89) 6 1 = true := by decide +kernel
theorem xc89_7 : block (columnOK false false xv89 ws radial89) 7 1 = true := by decide +kernel
theorem xc89_8 : block (columnOK false false xv89 ws radial89) 8 1 = true := by decide +kernel
theorem xc89_9 : block (columnOK false false xv89 ws radial89) 9 1 = true := by decide +kernel
theorem xc89_10 : block (columnOK false false xv89 ws radial89) 10 1 = true := by decide +kernel
theorem xc89_11 : block (columnOK false false xv89 ws radial89) 11 1 = true := by decide +kernel
theorem xc89_12 : block (columnOK false false xv89 ws radial89) 12 1 = true := by decide +kernel
theorem xc89_13 : block (columnOK false false xv89 ws radial89) 13 1 = true := by decide +kernel
theorem xc89_14 : block (columnOK false false xv89 ws radial89) 14 1 = true := by decide +kernel
theorem xc89_15 : block (columnOK false false xv89 ws radial89) 15 1 = true := by decide +kernel
theorem xc89_16 : block (columnOK false false xv89 ws radial89) 16 1 = true := by decide +kernel
theorem xc89_17 : block (columnOK false false xv89 ws radial89) 17 1 = true := by decide +kernel
theorem xc89_18 : block (columnOK false false xv89 ws radial89) 18 1 = true := by decide +kernel
theorem xc89_19 : block (columnOK false false xv89 ws radial89) 19 1 = true := by decide +kernel
theorem xc89_20 : block (columnOK false false xv89 ws radial89) 20 1 = true := by decide +kernel
theorem xc89_21 : block (columnOK false false xv89 ws radial89) 21 1 = true := by decide +kernel
theorem xc89_22 : block (columnOK false false xv89 ws radial89) 22 1 = true := by decide +kernel
theorem xc89_23 : block (columnOK false false xv89 ws radial89) 23 1 = true := by decide +kernel
theorem xc89_24 : block (columnOK false false xv89 ws radial89) 24 1 = true := by decide +kernel
theorem xc89_25 : block (columnOK false false xv89 ws radial89) 25 1 = true := by decide +kernel
theorem xc89_26 : block (columnOK false false xv89 ws radial89) 26 1 = true := by decide +kernel
theorem xc89_27 : block (columnOK false false xv89 ws radial89) 27 1 = true := by decide +kernel
theorem xc89_28 : block (columnOK false false xv89 ws radial89) 28 1 = true := by decide +kernel
theorem xc89_29 : block (columnOK false false xv89 ws radial89) 29 1 = true := by decide +kernel
theorem xc89_30 : block (columnOK false false xv89 ws radial89) 30 1 = true := by decide +kernel
theorem xc89_31 : block (columnOK false false xv89 ws radial89) 31 1 = true := by decide +kernel
theorem xc89_32 : block (columnOK false false xv89 ws radial89) 32 1 = true := by decide +kernel
theorem xc89_33 : block (columnOK false false xv89 ws radial89) 33 1 = true := by decide +kernel
theorem xc89_34 : block (columnOK false false xv89 ws radial89) 34 1 = true := by decide +kernel
theorem xc89_35 : block (columnOK false false xv89 ws radial89) 35 1 = true := by decide +kernel
theorem xc89_36 : block (columnOK false false xv89 ws radial89) 36 1 = true := by decide +kernel
theorem xc89_37 : block (columnOK false false xv89 ws radial89) 37 1 = true := by decide +kernel
theorem xc89_38 : block (columnOK false false xv89 ws radial89) 38 1 = true := by decide +kernel
theorem xc89_39 : block (columnOK false false xv89 ws radial89) 39 1 = true := by decide +kernel
theorem xc89_40 : block (columnOK false false xv89 ws radial89) 40 1 = true := by decide +kernel
theorem xc89_41 : block (columnOK false false xv89 ws radial89) 41 1 = true := by decide +kernel
theorem xc89_42 : block (columnOK false false xv89 ws radial89) 42 1 = true := by decide +kernel
theorem xc89_43 : block (columnOK false false xv89 ws radial89) 43 1 = true := by decide +kernel
theorem xc89_44 : block (columnOK false false xv89 ws radial89) 44 1 = true := by decide +kernel
theorem xc89_45 : block (columnOK false false xv89 ws radial89) 45 1 = true := by decide +kernel
theorem xc89_46 : block (columnOK false false xv89 ws radial89) 46 1 = true := by decide +kernel
theorem xc89_47 : block (columnOK false false xv89 ws radial89) 47 1 = true := by decide +kernel
theorem xc89_48 : block (columnOK false false xv89 ws radial89) 48 1 = true := by decide +kernel
theorem xc89_49 : block (columnOK false false xv89 ws radial89) 49 1 = true := by decide +kernel
theorem xc89_50 : block (columnOK false false xv89 ws radial89) 50 1 = true := by decide +kernel
theorem xc89_51 : block (columnOK false false xv89 ws radial89) 51 1 = true := by decide +kernel
theorem xc89_52 : block (columnOK false false xv89 ws radial89) 52 1 = true := by decide +kernel
theorem xc89_53 : block (columnOK false false xv89 ws radial89) 53 1 = true := by decide +kernel
theorem xc89_54 : block (columnOK false false xv89 ws radial89) 54 1 = true := by decide +kernel
theorem xc89_55 : block (columnOK false false xv89 ws radial89) 55 1 = true := by decide +kernel
theorem xc89_56 : block (columnOK false false xv89 ws radial89) 56 1 = true := by decide +kernel
theorem xc89_57 : block (columnOK false false xv89 ws radial89) 57 1 = true := by decide +kernel
theorem xc89_58 : block (columnOK false false xv89 ws radial89) 58 1 = true := by decide +kernel
theorem xc89_59 : block (columnOK false false xv89 ws radial89) 59 1 = true := by decide +kernel
theorem xc89_60 : block (columnOK false false xv89 ws radial89) 60 1 = true := by decide +kernel
theorem xc89 : every (columnOK false false xv89 ws radial89) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc89_0 xc89_1 rfl rfl) xc89_2 rfl rfl) xc89_3 rfl rfl) xc89_4 rfl rfl) xc89_5 rfl rfl) xc89_6 rfl rfl) xc89_7 rfl rfl) xc89_8 rfl rfl) xc89_9 rfl rfl) xc89_10 rfl rfl) xc89_11 rfl rfl) xc89_12 rfl rfl) xc89_13 rfl rfl) xc89_14 rfl rfl) xc89_15 rfl rfl) xc89_16 rfl rfl) xc89_17 rfl rfl) xc89_18 rfl rfl) xc89_19 rfl rfl) xc89_20 rfl rfl) xc89_21 rfl rfl) xc89_22 rfl rfl) xc89_23 rfl rfl) xc89_24 rfl rfl) xc89_25 rfl rfl) xc89_26 rfl rfl) xc89_27 rfl rfl) xc89_28 rfl rfl) xc89_29 rfl rfl) xc89_30 rfl rfl) xc89_31 rfl rfl) xc89_32 rfl rfl) xc89_33 rfl rfl) xc89_34 rfl rfl) xc89_35 rfl rfl) xc89_36 rfl rfl) xc89_37 rfl rfl) xc89_38 rfl rfl) xc89_39 rfl rfl) xc89_40 rfl rfl) xc89_41 rfl rfl) xc89_42 rfl rfl) xc89_43 rfl rfl) xc89_44 rfl rfl) xc89_45 rfl rfl) xc89_46 rfl rfl) xc89_47 rfl rfl) xc89_48 rfl rfl) xc89_49 rfl rfl) xc89_50 rfl rfl) xc89_51 rfl rfl) xc89_52 rfl rfl) xc89_53 rfl rfl) xc89_54 rfl rfl) xc89_55 rfl rfl) xc89_56 rfl rfl) xc89_57 rfl rfl) xc89_58 rfl rfl) xc89_59 rfl rfl) xc89_60 rfl rfl)
theorem xl89 : link 514 false false (evenRows (read x89)) xv89 ws radial89 = true :=
  linkFull xt89 xc89 (by decide +kernel)
