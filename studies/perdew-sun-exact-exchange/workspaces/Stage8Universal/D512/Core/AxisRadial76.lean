import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x76 : Data := xTaylor 76
theorem xr76_0 : block (radChecks 76 x76) 0 80 = true := radBlock_to_block 76 x76 0 80 (by decide +kernel)
theorem xr76_1 : block (radChecks 76 x76) 80 80 = true := radBlock_to_block 76 x76 80 80 (by decide +kernel)
theorem xr76_2 : block (radChecks 76 x76) 160 80 = true := radBlock_to_block 76 x76 160 80 (by decide +kernel)
theorem xr76_3 : block (radChecks 76 x76) 240 80 = true := radBlock_to_block 76 x76 240 80 (by decide +kernel)
theorem xr76_4 : block (radChecks 76 x76) 320 80 = true := radBlock_to_block 76 x76 320 80 (by decide +kernel)
theorem xr76_5 : block (radChecks 76 x76) 400 80 = true := radBlock_to_block 76 x76 400 80 (by decide +kernel)
theorem xr76_6 : block (radChecks 76 x76) 480 80 = true := radBlock_to_block 76 x76 480 80 (by decide +kernel)
theorem xr76_7 : block (radChecks 76 x76) 560 80 = true := radBlock_to_block 76 x76 560 80 (by decide +kernel)
theorem xr76_8 : block (radChecks 76 x76) 640 80 = true := radBlock_to_block 76 x76 640 80 (by decide +kernel)
theorem xr76_9 : block (radChecks 76 x76) 720 80 = true := radBlock_to_block 76 x76 720 80 (by decide +kernel)
theorem xr76_10 : block (radChecks 76 x76) 800 80 = true := radBlock_to_block 76 x76 800 80 (by decide +kernel)
theorem xr76_11 : block (radChecks 76 x76) 880 80 = true := radBlock_to_block 76 x76 880 80 (by decide +kernel)
theorem xr76_12 : block (radChecks 76 x76) 960 65 = true := radBlock_to_block 76 x76 960 65 (by decide +kernel)
theorem xr76 : radialOK (xcell 76) (read x76) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr76_0 xr76_1 rfl rfl) xr76_2 rfl rfl) xr76_3 rfl rfl) xr76_4 rfl rfl) xr76_5 rfl rfl) xr76_6 rfl rfl) xr76_7 rfl rfl) xr76_8 rfl rfl) xr76_9 rfl rfl) xr76_10 rfl rfl) xr76_11 rfl rfl) xr76_12 rfl rfl) (by decide +kernel)

def xv76 : PackedRows := xPacked 76
theorem xt76_0 : block (taylorOK (evenRows (read x76)) xv76) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 0 65 (by decide +kernel)
theorem xt76_1 : block (taylorOK (evenRows (read x76)) xv76) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 65 65 (by decide +kernel)
theorem xt76_2 : block (taylorOK (evenRows (read x76)) xv76) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 130 65 (by decide +kernel)
theorem xt76_3 : block (taylorOK (evenRows (read x76)) xv76) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 195 65 (by decide +kernel)
theorem xt76_4 : block (taylorOK (evenRows (read x76)) xv76) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 260 65 (by decide +kernel)
theorem xt76_5 : block (taylorOK (evenRows (read x76)) xv76) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 325 65 (by decide +kernel)
theorem xt76_6 : block (taylorOK (evenRows (read x76)) xv76) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 390 65 (by decide +kernel)
theorem xt76_7 : block (taylorOK (evenRows (read x76)) xv76) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x76 xv76 455 59 (by decide +kernel)
theorem xt76 : every (taylorOK (evenRows (read x76)) xv76) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt76_0 xt76_1 rfl rfl) xt76_2 rfl rfl) xt76_3 rfl rfl) xt76_4 rfl rfl) xt76_5 rfl rfl) xt76_6 rfl rfl) xt76_7 rfl rfl)
theorem xc76_0 : block (columnOK false false xv76 ws radial76) 0 1 = true := by decide +kernel
theorem xc76_1 : block (columnOK false false xv76 ws radial76) 1 1 = true := by decide +kernel
theorem xc76_2 : block (columnOK false false xv76 ws radial76) 2 1 = true := by decide +kernel
theorem xc76_3 : block (columnOK false false xv76 ws radial76) 3 1 = true := by decide +kernel
theorem xc76_4 : block (columnOK false false xv76 ws radial76) 4 1 = true := by decide +kernel
theorem xc76_5 : block (columnOK false false xv76 ws radial76) 5 1 = true := by decide +kernel
theorem xc76_6 : block (columnOK false false xv76 ws radial76) 6 1 = true := by decide +kernel
theorem xc76_7 : block (columnOK false false xv76 ws radial76) 7 1 = true := by decide +kernel
theorem xc76_8 : block (columnOK false false xv76 ws radial76) 8 1 = true := by decide +kernel
theorem xc76_9 : block (columnOK false false xv76 ws radial76) 9 1 = true := by decide +kernel
theorem xc76_10 : block (columnOK false false xv76 ws radial76) 10 1 = true := by decide +kernel
theorem xc76_11 : block (columnOK false false xv76 ws radial76) 11 1 = true := by decide +kernel
theorem xc76_12 : block (columnOK false false xv76 ws radial76) 12 1 = true := by decide +kernel
theorem xc76_13 : block (columnOK false false xv76 ws radial76) 13 1 = true := by decide +kernel
theorem xc76_14 : block (columnOK false false xv76 ws radial76) 14 1 = true := by decide +kernel
theorem xc76_15 : block (columnOK false false xv76 ws radial76) 15 1 = true := by decide +kernel
theorem xc76_16 : block (columnOK false false xv76 ws radial76) 16 1 = true := by decide +kernel
theorem xc76_17 : block (columnOK false false xv76 ws radial76) 17 1 = true := by decide +kernel
theorem xc76_18 : block (columnOK false false xv76 ws radial76) 18 1 = true := by decide +kernel
theorem xc76_19 : block (columnOK false false xv76 ws radial76) 19 1 = true := by decide +kernel
theorem xc76_20 : block (columnOK false false xv76 ws radial76) 20 1 = true := by decide +kernel
theorem xc76_21 : block (columnOK false false xv76 ws radial76) 21 1 = true := by decide +kernel
theorem xc76_22 : block (columnOK false false xv76 ws radial76) 22 1 = true := by decide +kernel
theorem xc76_23 : block (columnOK false false xv76 ws radial76) 23 1 = true := by decide +kernel
theorem xc76_24 : block (columnOK false false xv76 ws radial76) 24 1 = true := by decide +kernel
theorem xc76_25 : block (columnOK false false xv76 ws radial76) 25 1 = true := by decide +kernel
theorem xc76_26 : block (columnOK false false xv76 ws radial76) 26 1 = true := by decide +kernel
theorem xc76_27 : block (columnOK false false xv76 ws radial76) 27 1 = true := by decide +kernel
theorem xc76_28 : block (columnOK false false xv76 ws radial76) 28 1 = true := by decide +kernel
theorem xc76_29 : block (columnOK false false xv76 ws radial76) 29 1 = true := by decide +kernel
theorem xc76_30 : block (columnOK false false xv76 ws radial76) 30 1 = true := by decide +kernel
theorem xc76_31 : block (columnOK false false xv76 ws radial76) 31 1 = true := by decide +kernel
theorem xc76_32 : block (columnOK false false xv76 ws radial76) 32 1 = true := by decide +kernel
theorem xc76_33 : block (columnOK false false xv76 ws radial76) 33 1 = true := by decide +kernel
theorem xc76_34 : block (columnOK false false xv76 ws radial76) 34 1 = true := by decide +kernel
theorem xc76_35 : block (columnOK false false xv76 ws radial76) 35 1 = true := by decide +kernel
theorem xc76_36 : block (columnOK false false xv76 ws radial76) 36 1 = true := by decide +kernel
theorem xc76_37 : block (columnOK false false xv76 ws radial76) 37 1 = true := by decide +kernel
theorem xc76_38 : block (columnOK false false xv76 ws radial76) 38 1 = true := by decide +kernel
theorem xc76_39 : block (columnOK false false xv76 ws radial76) 39 1 = true := by decide +kernel
theorem xc76_40 : block (columnOK false false xv76 ws radial76) 40 1 = true := by decide +kernel
theorem xc76_41 : block (columnOK false false xv76 ws radial76) 41 1 = true := by decide +kernel
theorem xc76_42 : block (columnOK false false xv76 ws radial76) 42 1 = true := by decide +kernel
theorem xc76_43 : block (columnOK false false xv76 ws radial76) 43 1 = true := by decide +kernel
theorem xc76_44 : block (columnOK false false xv76 ws radial76) 44 1 = true := by decide +kernel
theorem xc76_45 : block (columnOK false false xv76 ws radial76) 45 1 = true := by decide +kernel
theorem xc76_46 : block (columnOK false false xv76 ws radial76) 46 1 = true := by decide +kernel
theorem xc76_47 : block (columnOK false false xv76 ws radial76) 47 1 = true := by decide +kernel
theorem xc76_48 : block (columnOK false false xv76 ws radial76) 48 1 = true := by decide +kernel
theorem xc76_49 : block (columnOK false false xv76 ws radial76) 49 1 = true := by decide +kernel
theorem xc76_50 : block (columnOK false false xv76 ws radial76) 50 1 = true := by decide +kernel
theorem xc76_51 : block (columnOK false false xv76 ws radial76) 51 1 = true := by decide +kernel
theorem xc76_52 : block (columnOK false false xv76 ws radial76) 52 1 = true := by decide +kernel
theorem xc76_53 : block (columnOK false false xv76 ws radial76) 53 1 = true := by decide +kernel
theorem xc76_54 : block (columnOK false false xv76 ws radial76) 54 1 = true := by decide +kernel
theorem xc76_55 : block (columnOK false false xv76 ws radial76) 55 1 = true := by decide +kernel
theorem xc76_56 : block (columnOK false false xv76 ws radial76) 56 1 = true := by decide +kernel
theorem xc76_57 : block (columnOK false false xv76 ws radial76) 57 1 = true := by decide +kernel
theorem xc76_58 : block (columnOK false false xv76 ws radial76) 58 1 = true := by decide +kernel
theorem xc76_59 : block (columnOK false false xv76 ws radial76) 59 1 = true := by decide +kernel
theorem xc76_60 : block (columnOK false false xv76 ws radial76) 60 1 = true := by decide +kernel
theorem xc76 : every (columnOK false false xv76 ws radial76) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc76_0 xc76_1 rfl rfl) xc76_2 rfl rfl) xc76_3 rfl rfl) xc76_4 rfl rfl) xc76_5 rfl rfl) xc76_6 rfl rfl) xc76_7 rfl rfl) xc76_8 rfl rfl) xc76_9 rfl rfl) xc76_10 rfl rfl) xc76_11 rfl rfl) xc76_12 rfl rfl) xc76_13 rfl rfl) xc76_14 rfl rfl) xc76_15 rfl rfl) xc76_16 rfl rfl) xc76_17 rfl rfl) xc76_18 rfl rfl) xc76_19 rfl rfl) xc76_20 rfl rfl) xc76_21 rfl rfl) xc76_22 rfl rfl) xc76_23 rfl rfl) xc76_24 rfl rfl) xc76_25 rfl rfl) xc76_26 rfl rfl) xc76_27 rfl rfl) xc76_28 rfl rfl) xc76_29 rfl rfl) xc76_30 rfl rfl) xc76_31 rfl rfl) xc76_32 rfl rfl) xc76_33 rfl rfl) xc76_34 rfl rfl) xc76_35 rfl rfl) xc76_36 rfl rfl) xc76_37 rfl rfl) xc76_38 rfl rfl) xc76_39 rfl rfl) xc76_40 rfl rfl) xc76_41 rfl rfl) xc76_42 rfl rfl) xc76_43 rfl rfl) xc76_44 rfl rfl) xc76_45 rfl rfl) xc76_46 rfl rfl) xc76_47 rfl rfl) xc76_48 rfl rfl) xc76_49 rfl rfl) xc76_50 rfl rfl) xc76_51 rfl rfl) xc76_52 rfl rfl) xc76_53 rfl rfl) xc76_54 rfl rfl) xc76_55 rfl rfl) xc76_56 rfl rfl) xc76_57 rfl rfl) xc76_58 rfl rfl) xc76_59 rfl rfl) xc76_60 rfl rfl)
theorem xl76 : link 514 false false (evenRows (read x76)) xv76 ws radial76 = true :=
  linkFull xt76 xc76 (by decide +kernel)
