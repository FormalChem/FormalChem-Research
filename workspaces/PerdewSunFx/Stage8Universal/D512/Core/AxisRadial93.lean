import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x93 : Data := xTaylor 93
theorem xr93_0 : block (radChecks 93 x93) 0 80 = true := radBlock_to_block 93 x93 0 80 (by decide +kernel)
theorem xr93_1 : block (radChecks 93 x93) 80 80 = true := radBlock_to_block 93 x93 80 80 (by decide +kernel)
theorem xr93_2 : block (radChecks 93 x93) 160 80 = true := radBlock_to_block 93 x93 160 80 (by decide +kernel)
theorem xr93_3 : block (radChecks 93 x93) 240 80 = true := radBlock_to_block 93 x93 240 80 (by decide +kernel)
theorem xr93_4 : block (radChecks 93 x93) 320 80 = true := radBlock_to_block 93 x93 320 80 (by decide +kernel)
theorem xr93_5 : block (radChecks 93 x93) 400 80 = true := radBlock_to_block 93 x93 400 80 (by decide +kernel)
theorem xr93_6 : block (radChecks 93 x93) 480 80 = true := radBlock_to_block 93 x93 480 80 (by decide +kernel)
theorem xr93_7 : block (radChecks 93 x93) 560 80 = true := radBlock_to_block 93 x93 560 80 (by decide +kernel)
theorem xr93_8 : block (radChecks 93 x93) 640 80 = true := radBlock_to_block 93 x93 640 80 (by decide +kernel)
theorem xr93_9 : block (radChecks 93 x93) 720 80 = true := radBlock_to_block 93 x93 720 80 (by decide +kernel)
theorem xr93_10 : block (radChecks 93 x93) 800 80 = true := radBlock_to_block 93 x93 800 80 (by decide +kernel)
theorem xr93_11 : block (radChecks 93 x93) 880 80 = true := radBlock_to_block 93 x93 880 80 (by decide +kernel)
theorem xr93_12 : block (radChecks 93 x93) 960 65 = true := radBlock_to_block 93 x93 960 65 (by decide +kernel)
theorem xr93 : radialOK (xcell 93) (read x93) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr93_0 xr93_1 rfl rfl) xr93_2 rfl rfl) xr93_3 rfl rfl) xr93_4 rfl rfl) xr93_5 rfl rfl) xr93_6 rfl rfl) xr93_7 rfl rfl) xr93_8 rfl rfl) xr93_9 rfl rfl) xr93_10 rfl rfl) xr93_11 rfl rfl) xr93_12 rfl rfl) (by decide +kernel)

def xv93 : PackedRows := xPacked 93
theorem xt93_0 : block (taylorOK (evenRows (read x93)) xv93) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 0 65 (by decide +kernel)
theorem xt93_1 : block (taylorOK (evenRows (read x93)) xv93) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 65 65 (by decide +kernel)
theorem xt93_2 : block (taylorOK (evenRows (read x93)) xv93) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 130 65 (by decide +kernel)
theorem xt93_3 : block (taylorOK (evenRows (read x93)) xv93) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 195 65 (by decide +kernel)
theorem xt93_4 : block (taylorOK (evenRows (read x93)) xv93) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 260 65 (by decide +kernel)
theorem xt93_5 : block (taylorOK (evenRows (read x93)) xv93) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 325 65 (by decide +kernel)
theorem xt93_6 : block (taylorOK (evenRows (read x93)) xv93) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 390 65 (by decide +kernel)
theorem xt93_7 : block (taylorOK (evenRows (read x93)) xv93) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x93 xv93 455 59 (by decide +kernel)
theorem xt93 : every (taylorOK (evenRows (read x93)) xv93) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt93_0 xt93_1 rfl rfl) xt93_2 rfl rfl) xt93_3 rfl rfl) xt93_4 rfl rfl) xt93_5 rfl rfl) xt93_6 rfl rfl) xt93_7 rfl rfl)
theorem xc93_0 : block (columnOK false false xv93 ws radial93) 0 1 = true := by decide +kernel
theorem xc93_1 : block (columnOK false false xv93 ws radial93) 1 1 = true := by decide +kernel
theorem xc93_2 : block (columnOK false false xv93 ws radial93) 2 1 = true := by decide +kernel
theorem xc93_3 : block (columnOK false false xv93 ws radial93) 3 1 = true := by decide +kernel
theorem xc93_4 : block (columnOK false false xv93 ws radial93) 4 1 = true := by decide +kernel
theorem xc93_5 : block (columnOK false false xv93 ws radial93) 5 1 = true := by decide +kernel
theorem xc93_6 : block (columnOK false false xv93 ws radial93) 6 1 = true := by decide +kernel
theorem xc93_7 : block (columnOK false false xv93 ws radial93) 7 1 = true := by decide +kernel
theorem xc93_8 : block (columnOK false false xv93 ws radial93) 8 1 = true := by decide +kernel
theorem xc93_9 : block (columnOK false false xv93 ws radial93) 9 1 = true := by decide +kernel
theorem xc93_10 : block (columnOK false false xv93 ws radial93) 10 1 = true := by decide +kernel
theorem xc93_11 : block (columnOK false false xv93 ws radial93) 11 1 = true := by decide +kernel
theorem xc93_12 : block (columnOK false false xv93 ws radial93) 12 1 = true := by decide +kernel
theorem xc93_13 : block (columnOK false false xv93 ws radial93) 13 1 = true := by decide +kernel
theorem xc93_14 : block (columnOK false false xv93 ws radial93) 14 1 = true := by decide +kernel
theorem xc93_15 : block (columnOK false false xv93 ws radial93) 15 1 = true := by decide +kernel
theorem xc93_16 : block (columnOK false false xv93 ws radial93) 16 1 = true := by decide +kernel
theorem xc93_17 : block (columnOK false false xv93 ws radial93) 17 1 = true := by decide +kernel
theorem xc93_18 : block (columnOK false false xv93 ws radial93) 18 1 = true := by decide +kernel
theorem xc93_19 : block (columnOK false false xv93 ws radial93) 19 1 = true := by decide +kernel
theorem xc93_20 : block (columnOK false false xv93 ws radial93) 20 1 = true := by decide +kernel
theorem xc93_21 : block (columnOK false false xv93 ws radial93) 21 1 = true := by decide +kernel
theorem xc93_22 : block (columnOK false false xv93 ws radial93) 22 1 = true := by decide +kernel
theorem xc93_23 : block (columnOK false false xv93 ws radial93) 23 1 = true := by decide +kernel
theorem xc93_24 : block (columnOK false false xv93 ws radial93) 24 1 = true := by decide +kernel
theorem xc93_25 : block (columnOK false false xv93 ws radial93) 25 1 = true := by decide +kernel
theorem xc93_26 : block (columnOK false false xv93 ws radial93) 26 1 = true := by decide +kernel
theorem xc93_27 : block (columnOK false false xv93 ws radial93) 27 1 = true := by decide +kernel
theorem xc93_28 : block (columnOK false false xv93 ws radial93) 28 1 = true := by decide +kernel
theorem xc93_29 : block (columnOK false false xv93 ws radial93) 29 1 = true := by decide +kernel
theorem xc93_30 : block (columnOK false false xv93 ws radial93) 30 1 = true := by decide +kernel
theorem xc93_31 : block (columnOK false false xv93 ws radial93) 31 1 = true := by decide +kernel
theorem xc93_32 : block (columnOK false false xv93 ws radial93) 32 1 = true := by decide +kernel
theorem xc93_33 : block (columnOK false false xv93 ws radial93) 33 1 = true := by decide +kernel
theorem xc93_34 : block (columnOK false false xv93 ws radial93) 34 1 = true := by decide +kernel
theorem xc93_35 : block (columnOK false false xv93 ws radial93) 35 1 = true := by decide +kernel
theorem xc93_36 : block (columnOK false false xv93 ws radial93) 36 1 = true := by decide +kernel
theorem xc93_37 : block (columnOK false false xv93 ws radial93) 37 1 = true := by decide +kernel
theorem xc93_38 : block (columnOK false false xv93 ws radial93) 38 1 = true := by decide +kernel
theorem xc93_39 : block (columnOK false false xv93 ws radial93) 39 1 = true := by decide +kernel
theorem xc93_40 : block (columnOK false false xv93 ws radial93) 40 1 = true := by decide +kernel
theorem xc93_41 : block (columnOK false false xv93 ws radial93) 41 1 = true := by decide +kernel
theorem xc93_42 : block (columnOK false false xv93 ws radial93) 42 1 = true := by decide +kernel
theorem xc93_43 : block (columnOK false false xv93 ws radial93) 43 1 = true := by decide +kernel
theorem xc93_44 : block (columnOK false false xv93 ws radial93) 44 1 = true := by decide +kernel
theorem xc93_45 : block (columnOK false false xv93 ws radial93) 45 1 = true := by decide +kernel
theorem xc93_46 : block (columnOK false false xv93 ws radial93) 46 1 = true := by decide +kernel
theorem xc93_47 : block (columnOK false false xv93 ws radial93) 47 1 = true := by decide +kernel
theorem xc93_48 : block (columnOK false false xv93 ws radial93) 48 1 = true := by decide +kernel
theorem xc93_49 : block (columnOK false false xv93 ws radial93) 49 1 = true := by decide +kernel
theorem xc93_50 : block (columnOK false false xv93 ws radial93) 50 1 = true := by decide +kernel
theorem xc93_51 : block (columnOK false false xv93 ws radial93) 51 1 = true := by decide +kernel
theorem xc93_52 : block (columnOK false false xv93 ws radial93) 52 1 = true := by decide +kernel
theorem xc93_53 : block (columnOK false false xv93 ws radial93) 53 1 = true := by decide +kernel
theorem xc93_54 : block (columnOK false false xv93 ws radial93) 54 1 = true := by decide +kernel
theorem xc93_55 : block (columnOK false false xv93 ws radial93) 55 1 = true := by decide +kernel
theorem xc93_56 : block (columnOK false false xv93 ws radial93) 56 1 = true := by decide +kernel
theorem xc93_57 : block (columnOK false false xv93 ws radial93) 57 1 = true := by decide +kernel
theorem xc93_58 : block (columnOK false false xv93 ws radial93) 58 1 = true := by decide +kernel
theorem xc93_59 : block (columnOK false false xv93 ws radial93) 59 1 = true := by decide +kernel
theorem xc93_60 : block (columnOK false false xv93 ws radial93) 60 1 = true := by decide +kernel
theorem xc93 : every (columnOK false false xv93 ws radial93) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc93_0 xc93_1 rfl rfl) xc93_2 rfl rfl) xc93_3 rfl rfl) xc93_4 rfl rfl) xc93_5 rfl rfl) xc93_6 rfl rfl) xc93_7 rfl rfl) xc93_8 rfl rfl) xc93_9 rfl rfl) xc93_10 rfl rfl) xc93_11 rfl rfl) xc93_12 rfl rfl) xc93_13 rfl rfl) xc93_14 rfl rfl) xc93_15 rfl rfl) xc93_16 rfl rfl) xc93_17 rfl rfl) xc93_18 rfl rfl) xc93_19 rfl rfl) xc93_20 rfl rfl) xc93_21 rfl rfl) xc93_22 rfl rfl) xc93_23 rfl rfl) xc93_24 rfl rfl) xc93_25 rfl rfl) xc93_26 rfl rfl) xc93_27 rfl rfl) xc93_28 rfl rfl) xc93_29 rfl rfl) xc93_30 rfl rfl) xc93_31 rfl rfl) xc93_32 rfl rfl) xc93_33 rfl rfl) xc93_34 rfl rfl) xc93_35 rfl rfl) xc93_36 rfl rfl) xc93_37 rfl rfl) xc93_38 rfl rfl) xc93_39 rfl rfl) xc93_40 rfl rfl) xc93_41 rfl rfl) xc93_42 rfl rfl) xc93_43 rfl rfl) xc93_44 rfl rfl) xc93_45 rfl rfl) xc93_46 rfl rfl) xc93_47 rfl rfl) xc93_48 rfl rfl) xc93_49 rfl rfl) xc93_50 rfl rfl) xc93_51 rfl rfl) xc93_52 rfl rfl) xc93_53 rfl rfl) xc93_54 rfl rfl) xc93_55 rfl rfl) xc93_56 rfl rfl) xc93_57 rfl rfl) xc93_58 rfl rfl) xc93_59 rfl rfl) xc93_60 rfl rfl)
theorem xl93 : link 514 false false (evenRows (read x93)) xv93 ws radial93 = true :=
  linkFull xt93 xc93 (by decide +kernel)
