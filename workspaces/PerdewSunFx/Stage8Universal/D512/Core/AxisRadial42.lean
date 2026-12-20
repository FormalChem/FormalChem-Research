import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x42 : Data := xTaylor 42
theorem xr42_0 : block (radChecks 42 x42) 0 80 = true := radBlock_to_block 42 x42 0 80 (by decide +kernel)
theorem xr42_1 : block (radChecks 42 x42) 80 80 = true := radBlock_to_block 42 x42 80 80 (by decide +kernel)
theorem xr42_2 : block (radChecks 42 x42) 160 80 = true := radBlock_to_block 42 x42 160 80 (by decide +kernel)
theorem xr42_3 : block (radChecks 42 x42) 240 80 = true := radBlock_to_block 42 x42 240 80 (by decide +kernel)
theorem xr42_4 : block (radChecks 42 x42) 320 80 = true := radBlock_to_block 42 x42 320 80 (by decide +kernel)
theorem xr42_5 : block (radChecks 42 x42) 400 80 = true := radBlock_to_block 42 x42 400 80 (by decide +kernel)
theorem xr42_6 : block (radChecks 42 x42) 480 80 = true := radBlock_to_block 42 x42 480 80 (by decide +kernel)
theorem xr42_7 : block (radChecks 42 x42) 560 80 = true := radBlock_to_block 42 x42 560 80 (by decide +kernel)
theorem xr42_8 : block (radChecks 42 x42) 640 80 = true := radBlock_to_block 42 x42 640 80 (by decide +kernel)
theorem xr42_9 : block (radChecks 42 x42) 720 80 = true := radBlock_to_block 42 x42 720 80 (by decide +kernel)
theorem xr42_10 : block (radChecks 42 x42) 800 80 = true := radBlock_to_block 42 x42 800 80 (by decide +kernel)
theorem xr42_11 : block (radChecks 42 x42) 880 80 = true := radBlock_to_block 42 x42 880 80 (by decide +kernel)
theorem xr42_12 : block (radChecks 42 x42) 960 65 = true := radBlock_to_block 42 x42 960 65 (by decide +kernel)
theorem xr42 : radialOK (xcell 42) (read x42) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr42_0 xr42_1 rfl rfl) xr42_2 rfl rfl) xr42_3 rfl rfl) xr42_4 rfl rfl) xr42_5 rfl rfl) xr42_6 rfl rfl) xr42_7 rfl rfl) xr42_8 rfl rfl) xr42_9 rfl rfl) xr42_10 rfl rfl) xr42_11 rfl rfl) xr42_12 rfl rfl) (by decide +kernel)

def xv42 : PackedRows := xPacked 42
theorem xt42_0 : block (taylorOK (evenRows (read x42)) xv42) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 0 65 (by decide +kernel)
theorem xt42_1 : block (taylorOK (evenRows (read x42)) xv42) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 65 65 (by decide +kernel)
theorem xt42_2 : block (taylorOK (evenRows (read x42)) xv42) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 130 65 (by decide +kernel)
theorem xt42_3 : block (taylorOK (evenRows (read x42)) xv42) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 195 65 (by decide +kernel)
theorem xt42_4 : block (taylorOK (evenRows (read x42)) xv42) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 260 65 (by decide +kernel)
theorem xt42_5 : block (taylorOK (evenRows (read x42)) xv42) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 325 65 (by decide +kernel)
theorem xt42_6 : block (taylorOK (evenRows (read x42)) xv42) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 390 65 (by decide +kernel)
theorem xt42_7 : block (taylorOK (evenRows (read x42)) xv42) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x42 xv42 455 59 (by decide +kernel)
theorem xt42 : every (taylorOK (evenRows (read x42)) xv42) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt42_0 xt42_1 rfl rfl) xt42_2 rfl rfl) xt42_3 rfl rfl) xt42_4 rfl rfl) xt42_5 rfl rfl) xt42_6 rfl rfl) xt42_7 rfl rfl)
theorem xc42_0 : block (columnOK false false xv42 ws radial42) 0 1 = true := by decide +kernel
theorem xc42_1 : block (columnOK false false xv42 ws radial42) 1 1 = true := by decide +kernel
theorem xc42_2 : block (columnOK false false xv42 ws radial42) 2 1 = true := by decide +kernel
theorem xc42_3 : block (columnOK false false xv42 ws radial42) 3 1 = true := by decide +kernel
theorem xc42_4 : block (columnOK false false xv42 ws radial42) 4 1 = true := by decide +kernel
theorem xc42_5 : block (columnOK false false xv42 ws radial42) 5 1 = true := by decide +kernel
theorem xc42_6 : block (columnOK false false xv42 ws radial42) 6 1 = true := by decide +kernel
theorem xc42_7 : block (columnOK false false xv42 ws radial42) 7 1 = true := by decide +kernel
theorem xc42_8 : block (columnOK false false xv42 ws radial42) 8 1 = true := by decide +kernel
theorem xc42_9 : block (columnOK false false xv42 ws radial42) 9 1 = true := by decide +kernel
theorem xc42_10 : block (columnOK false false xv42 ws radial42) 10 1 = true := by decide +kernel
theorem xc42_11 : block (columnOK false false xv42 ws radial42) 11 1 = true := by decide +kernel
theorem xc42_12 : block (columnOK false false xv42 ws radial42) 12 1 = true := by decide +kernel
theorem xc42_13 : block (columnOK false false xv42 ws radial42) 13 1 = true := by decide +kernel
theorem xc42_14 : block (columnOK false false xv42 ws radial42) 14 1 = true := by decide +kernel
theorem xc42_15 : block (columnOK false false xv42 ws radial42) 15 1 = true := by decide +kernel
theorem xc42_16 : block (columnOK false false xv42 ws radial42) 16 1 = true := by decide +kernel
theorem xc42_17 : block (columnOK false false xv42 ws radial42) 17 1 = true := by decide +kernel
theorem xc42_18 : block (columnOK false false xv42 ws radial42) 18 1 = true := by decide +kernel
theorem xc42_19 : block (columnOK false false xv42 ws radial42) 19 1 = true := by decide +kernel
theorem xc42_20 : block (columnOK false false xv42 ws radial42) 20 1 = true := by decide +kernel
theorem xc42_21 : block (columnOK false false xv42 ws radial42) 21 1 = true := by decide +kernel
theorem xc42_22 : block (columnOK false false xv42 ws radial42) 22 1 = true := by decide +kernel
theorem xc42_23 : block (columnOK false false xv42 ws radial42) 23 1 = true := by decide +kernel
theorem xc42_24 : block (columnOK false false xv42 ws radial42) 24 1 = true := by decide +kernel
theorem xc42_25 : block (columnOK false false xv42 ws radial42) 25 1 = true := by decide +kernel
theorem xc42_26 : block (columnOK false false xv42 ws radial42) 26 1 = true := by decide +kernel
theorem xc42_27 : block (columnOK false false xv42 ws radial42) 27 1 = true := by decide +kernel
theorem xc42_28 : block (columnOK false false xv42 ws radial42) 28 1 = true := by decide +kernel
theorem xc42_29 : block (columnOK false false xv42 ws radial42) 29 1 = true := by decide +kernel
theorem xc42_30 : block (columnOK false false xv42 ws radial42) 30 1 = true := by decide +kernel
theorem xc42_31 : block (columnOK false false xv42 ws radial42) 31 1 = true := by decide +kernel
theorem xc42_32 : block (columnOK false false xv42 ws radial42) 32 1 = true := by decide +kernel
theorem xc42_33 : block (columnOK false false xv42 ws radial42) 33 1 = true := by decide +kernel
theorem xc42_34 : block (columnOK false false xv42 ws radial42) 34 1 = true := by decide +kernel
theorem xc42_35 : block (columnOK false false xv42 ws radial42) 35 1 = true := by decide +kernel
theorem xc42_36 : block (columnOK false false xv42 ws radial42) 36 1 = true := by decide +kernel
theorem xc42_37 : block (columnOK false false xv42 ws radial42) 37 1 = true := by decide +kernel
theorem xc42_38 : block (columnOK false false xv42 ws radial42) 38 1 = true := by decide +kernel
theorem xc42_39 : block (columnOK false false xv42 ws radial42) 39 1 = true := by decide +kernel
theorem xc42_40 : block (columnOK false false xv42 ws radial42) 40 1 = true := by decide +kernel
theorem xc42_41 : block (columnOK false false xv42 ws radial42) 41 1 = true := by decide +kernel
theorem xc42_42 : block (columnOK false false xv42 ws radial42) 42 1 = true := by decide +kernel
theorem xc42_43 : block (columnOK false false xv42 ws radial42) 43 1 = true := by decide +kernel
theorem xc42_44 : block (columnOK false false xv42 ws radial42) 44 1 = true := by decide +kernel
theorem xc42_45 : block (columnOK false false xv42 ws radial42) 45 1 = true := by decide +kernel
theorem xc42_46 : block (columnOK false false xv42 ws radial42) 46 1 = true := by decide +kernel
theorem xc42_47 : block (columnOK false false xv42 ws radial42) 47 1 = true := by decide +kernel
theorem xc42_48 : block (columnOK false false xv42 ws radial42) 48 1 = true := by decide +kernel
theorem xc42_49 : block (columnOK false false xv42 ws radial42) 49 1 = true := by decide +kernel
theorem xc42_50 : block (columnOK false false xv42 ws radial42) 50 1 = true := by decide +kernel
theorem xc42_51 : block (columnOK false false xv42 ws radial42) 51 1 = true := by decide +kernel
theorem xc42_52 : block (columnOK false false xv42 ws radial42) 52 1 = true := by decide +kernel
theorem xc42_53 : block (columnOK false false xv42 ws radial42) 53 1 = true := by decide +kernel
theorem xc42_54 : block (columnOK false false xv42 ws radial42) 54 1 = true := by decide +kernel
theorem xc42_55 : block (columnOK false false xv42 ws radial42) 55 1 = true := by decide +kernel
theorem xc42_56 : block (columnOK false false xv42 ws radial42) 56 1 = true := by decide +kernel
theorem xc42_57 : block (columnOK false false xv42 ws radial42) 57 1 = true := by decide +kernel
theorem xc42_58 : block (columnOK false false xv42 ws radial42) 58 1 = true := by decide +kernel
theorem xc42_59 : block (columnOK false false xv42 ws radial42) 59 1 = true := by decide +kernel
theorem xc42_60 : block (columnOK false false xv42 ws radial42) 60 1 = true := by decide +kernel
theorem xc42 : every (columnOK false false xv42 ws radial42) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc42_0 xc42_1 rfl rfl) xc42_2 rfl rfl) xc42_3 rfl rfl) xc42_4 rfl rfl) xc42_5 rfl rfl) xc42_6 rfl rfl) xc42_7 rfl rfl) xc42_8 rfl rfl) xc42_9 rfl rfl) xc42_10 rfl rfl) xc42_11 rfl rfl) xc42_12 rfl rfl) xc42_13 rfl rfl) xc42_14 rfl rfl) xc42_15 rfl rfl) xc42_16 rfl rfl) xc42_17 rfl rfl) xc42_18 rfl rfl) xc42_19 rfl rfl) xc42_20 rfl rfl) xc42_21 rfl rfl) xc42_22 rfl rfl) xc42_23 rfl rfl) xc42_24 rfl rfl) xc42_25 rfl rfl) xc42_26 rfl rfl) xc42_27 rfl rfl) xc42_28 rfl rfl) xc42_29 rfl rfl) xc42_30 rfl rfl) xc42_31 rfl rfl) xc42_32 rfl rfl) xc42_33 rfl rfl) xc42_34 rfl rfl) xc42_35 rfl rfl) xc42_36 rfl rfl) xc42_37 rfl rfl) xc42_38 rfl rfl) xc42_39 rfl rfl) xc42_40 rfl rfl) xc42_41 rfl rfl) xc42_42 rfl rfl) xc42_43 rfl rfl) xc42_44 rfl rfl) xc42_45 rfl rfl) xc42_46 rfl rfl) xc42_47 rfl rfl) xc42_48 rfl rfl) xc42_49 rfl rfl) xc42_50 rfl rfl) xc42_51 rfl rfl) xc42_52 rfl rfl) xc42_53 rfl rfl) xc42_54 rfl rfl) xc42_55 rfl rfl) xc42_56 rfl rfl) xc42_57 rfl rfl) xc42_58 rfl rfl) xc42_59 rfl rfl) xc42_60 rfl rfl)
theorem xl42 : link 514 false false (evenRows (read x42)) xv42 ws radial42 = true :=
  linkFull xt42 xc42 (by decide +kernel)
