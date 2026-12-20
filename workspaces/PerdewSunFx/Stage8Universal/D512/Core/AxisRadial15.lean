import Stage8Universal.D512.Core.AxesD512_15
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x15 : Data := xTaylor 15
theorem xr15_0 : block (radChecks 15 x15) 0 80 = true := radBlock_to_block 15 x15 0 80 (by decide +kernel)
theorem xr15_1 : block (radChecks 15 x15) 80 80 = true := radBlock_to_block 15 x15 80 80 (by decide +kernel)
theorem xr15_2 : block (radChecks 15 x15) 160 80 = true := radBlock_to_block 15 x15 160 80 (by decide +kernel)
theorem xr15_3 : block (radChecks 15 x15) 240 80 = true := radBlock_to_block 15 x15 240 80 (by decide +kernel)
theorem xr15_4 : block (radChecks 15 x15) 320 80 = true := radBlock_to_block 15 x15 320 80 (by decide +kernel)
theorem xr15_5 : block (radChecks 15 x15) 400 80 = true := radBlock_to_block 15 x15 400 80 (by decide +kernel)
theorem xr15_6 : block (radChecks 15 x15) 480 80 = true := radBlock_to_block 15 x15 480 80 (by decide +kernel)
theorem xr15_7 : block (radChecks 15 x15) 560 80 = true := radBlock_to_block 15 x15 560 80 (by decide +kernel)
theorem xr15_8 : block (radChecks 15 x15) 640 80 = true := radBlock_to_block 15 x15 640 80 (by decide +kernel)
theorem xr15_9 : block (radChecks 15 x15) 720 80 = true := radBlock_to_block 15 x15 720 80 (by decide +kernel)
theorem xr15_10 : block (radChecks 15 x15) 800 80 = true := radBlock_to_block 15 x15 800 80 (by decide +kernel)
theorem xr15_11 : block (radChecks 15 x15) 880 80 = true := radBlock_to_block 15 x15 880 80 (by decide +kernel)
theorem xr15_12 : block (radChecks 15 x15) 960 65 = true := radBlock_to_block 15 x15 960 65 (by decide +kernel)
theorem xr15 : radialOK (xcell 15) (read x15) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr15_0 xr15_1 rfl rfl) xr15_2 rfl rfl) xr15_3 rfl rfl) xr15_4 rfl rfl) xr15_5 rfl rfl) xr15_6 rfl rfl) xr15_7 rfl rfl) xr15_8 rfl rfl) xr15_9 rfl rfl) xr15_10 rfl rfl) xr15_11 rfl rfl) xr15_12 rfl rfl) (by decide +kernel)

def xv15 : PackedRows := xPacked 15
theorem xt15_0 : block (taylorOK (evenRows (read x15)) xv15) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 0 65 (by decide +kernel)
theorem xt15_1 : block (taylorOK (evenRows (read x15)) xv15) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 65 65 (by decide +kernel)
theorem xt15_2 : block (taylorOK (evenRows (read x15)) xv15) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 130 65 (by decide +kernel)
theorem xt15_3 : block (taylorOK (evenRows (read x15)) xv15) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 195 65 (by decide +kernel)
theorem xt15_4 : block (taylorOK (evenRows (read x15)) xv15) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 260 65 (by decide +kernel)
theorem xt15_5 : block (taylorOK (evenRows (read x15)) xv15) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 325 65 (by decide +kernel)
theorem xt15_6 : block (taylorOK (evenRows (read x15)) xv15) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 390 65 (by decide +kernel)
theorem xt15_7 : block (taylorOK (evenRows (read x15)) xv15) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x15 xv15 455 59 (by decide +kernel)
theorem xt15 : every (taylorOK (evenRows (read x15)) xv15) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt15_0 xt15_1 rfl rfl) xt15_2 rfl rfl) xt15_3 rfl rfl) xt15_4 rfl rfl) xt15_5 rfl rfl) xt15_6 rfl rfl) xt15_7 rfl rfl)
theorem xc15_0 : block (columnOK false false xv15 ws radial15) 0 1 = true := by decide +kernel
theorem xc15_1 : block (columnOK false false xv15 ws radial15) 1 1 = true := by decide +kernel
theorem xc15_2 : block (columnOK false false xv15 ws radial15) 2 1 = true := by decide +kernel
theorem xc15_3 : block (columnOK false false xv15 ws radial15) 3 1 = true := by decide +kernel
theorem xc15_4 : block (columnOK false false xv15 ws radial15) 4 1 = true := by decide +kernel
theorem xc15_5 : block (columnOK false false xv15 ws radial15) 5 1 = true := by decide +kernel
theorem xc15_6 : block (columnOK false false xv15 ws radial15) 6 1 = true := by decide +kernel
theorem xc15_7 : block (columnOK false false xv15 ws radial15) 7 1 = true := by decide +kernel
theorem xc15_8 : block (columnOK false false xv15 ws radial15) 8 1 = true := by decide +kernel
theorem xc15_9 : block (columnOK false false xv15 ws radial15) 9 1 = true := by decide +kernel
theorem xc15_10 : block (columnOK false false xv15 ws radial15) 10 1 = true := by decide +kernel
theorem xc15_11 : block (columnOK false false xv15 ws radial15) 11 1 = true := by decide +kernel
theorem xc15_12 : block (columnOK false false xv15 ws radial15) 12 1 = true := by decide +kernel
theorem xc15_13 : block (columnOK false false xv15 ws radial15) 13 1 = true := by decide +kernel
theorem xc15_14 : block (columnOK false false xv15 ws radial15) 14 1 = true := by decide +kernel
theorem xc15_15 : block (columnOK false false xv15 ws radial15) 15 1 = true := by decide +kernel
theorem xc15_16 : block (columnOK false false xv15 ws radial15) 16 1 = true := by decide +kernel
theorem xc15_17 : block (columnOK false false xv15 ws radial15) 17 1 = true := by decide +kernel
theorem xc15_18 : block (columnOK false false xv15 ws radial15) 18 1 = true := by decide +kernel
theorem xc15_19 : block (columnOK false false xv15 ws radial15) 19 1 = true := by decide +kernel
theorem xc15_20 : block (columnOK false false xv15 ws radial15) 20 1 = true := by decide +kernel
theorem xc15_21 : block (columnOK false false xv15 ws radial15) 21 1 = true := by decide +kernel
theorem xc15_22 : block (columnOK false false xv15 ws radial15) 22 1 = true := by decide +kernel
theorem xc15_23 : block (columnOK false false xv15 ws radial15) 23 1 = true := by decide +kernel
theorem xc15_24 : block (columnOK false false xv15 ws radial15) 24 1 = true := by decide +kernel
theorem xc15_25 : block (columnOK false false xv15 ws radial15) 25 1 = true := by decide +kernel
theorem xc15_26 : block (columnOK false false xv15 ws radial15) 26 1 = true := by decide +kernel
theorem xc15_27 : block (columnOK false false xv15 ws radial15) 27 1 = true := by decide +kernel
theorem xc15_28 : block (columnOK false false xv15 ws radial15) 28 1 = true := by decide +kernel
theorem xc15_29 : block (columnOK false false xv15 ws radial15) 29 1 = true := by decide +kernel
theorem xc15_30 : block (columnOK false false xv15 ws radial15) 30 1 = true := by decide +kernel
theorem xc15_31 : block (columnOK false false xv15 ws radial15) 31 1 = true := by decide +kernel
theorem xc15_32 : block (columnOK false false xv15 ws radial15) 32 1 = true := by decide +kernel
theorem xc15_33 : block (columnOK false false xv15 ws radial15) 33 1 = true := by decide +kernel
theorem xc15_34 : block (columnOK false false xv15 ws radial15) 34 1 = true := by decide +kernel
theorem xc15_35 : block (columnOK false false xv15 ws radial15) 35 1 = true := by decide +kernel
theorem xc15_36 : block (columnOK false false xv15 ws radial15) 36 1 = true := by decide +kernel
theorem xc15_37 : block (columnOK false false xv15 ws radial15) 37 1 = true := by decide +kernel
theorem xc15_38 : block (columnOK false false xv15 ws radial15) 38 1 = true := by decide +kernel
theorem xc15_39 : block (columnOK false false xv15 ws radial15) 39 1 = true := by decide +kernel
theorem xc15_40 : block (columnOK false false xv15 ws radial15) 40 1 = true := by decide +kernel
theorem xc15_41 : block (columnOK false false xv15 ws radial15) 41 1 = true := by decide +kernel
theorem xc15_42 : block (columnOK false false xv15 ws radial15) 42 1 = true := by decide +kernel
theorem xc15_43 : block (columnOK false false xv15 ws radial15) 43 1 = true := by decide +kernel
theorem xc15_44 : block (columnOK false false xv15 ws radial15) 44 1 = true := by decide +kernel
theorem xc15_45 : block (columnOK false false xv15 ws radial15) 45 1 = true := by decide +kernel
theorem xc15_46 : block (columnOK false false xv15 ws radial15) 46 1 = true := by decide +kernel
theorem xc15_47 : block (columnOK false false xv15 ws radial15) 47 1 = true := by decide +kernel
theorem xc15_48 : block (columnOK false false xv15 ws radial15) 48 1 = true := by decide +kernel
theorem xc15_49 : block (columnOK false false xv15 ws radial15) 49 1 = true := by decide +kernel
theorem xc15_50 : block (columnOK false false xv15 ws radial15) 50 1 = true := by decide +kernel
theorem xc15_51 : block (columnOK false false xv15 ws radial15) 51 1 = true := by decide +kernel
theorem xc15_52 : block (columnOK false false xv15 ws radial15) 52 1 = true := by decide +kernel
theorem xc15_53 : block (columnOK false false xv15 ws radial15) 53 1 = true := by decide +kernel
theorem xc15_54 : block (columnOK false false xv15 ws radial15) 54 1 = true := by decide +kernel
theorem xc15_55 : block (columnOK false false xv15 ws radial15) 55 1 = true := by decide +kernel
theorem xc15_56 : block (columnOK false false xv15 ws radial15) 56 1 = true := by decide +kernel
theorem xc15_57 : block (columnOK false false xv15 ws radial15) 57 1 = true := by decide +kernel
theorem xc15_58 : block (columnOK false false xv15 ws radial15) 58 1 = true := by decide +kernel
theorem xc15_59 : block (columnOK false false xv15 ws radial15) 59 1 = true := by decide +kernel
theorem xc15_60 : block (columnOK false false xv15 ws radial15) 60 1 = true := by decide +kernel
theorem xc15 : every (columnOK false false xv15 ws radial15) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc15_0 xc15_1 rfl rfl) xc15_2 rfl rfl) xc15_3 rfl rfl) xc15_4 rfl rfl) xc15_5 rfl rfl) xc15_6 rfl rfl) xc15_7 rfl rfl) xc15_8 rfl rfl) xc15_9 rfl rfl) xc15_10 rfl rfl) xc15_11 rfl rfl) xc15_12 rfl rfl) xc15_13 rfl rfl) xc15_14 rfl rfl) xc15_15 rfl rfl) xc15_16 rfl rfl) xc15_17 rfl rfl) xc15_18 rfl rfl) xc15_19 rfl rfl) xc15_20 rfl rfl) xc15_21 rfl rfl) xc15_22 rfl rfl) xc15_23 rfl rfl) xc15_24 rfl rfl) xc15_25 rfl rfl) xc15_26 rfl rfl) xc15_27 rfl rfl) xc15_28 rfl rfl) xc15_29 rfl rfl) xc15_30 rfl rfl) xc15_31 rfl rfl) xc15_32 rfl rfl) xc15_33 rfl rfl) xc15_34 rfl rfl) xc15_35 rfl rfl) xc15_36 rfl rfl) xc15_37 rfl rfl) xc15_38 rfl rfl) xc15_39 rfl rfl) xc15_40 rfl rfl) xc15_41 rfl rfl) xc15_42 rfl rfl) xc15_43 rfl rfl) xc15_44 rfl rfl) xc15_45 rfl rfl) xc15_46 rfl rfl) xc15_47 rfl rfl) xc15_48 rfl rfl) xc15_49 rfl rfl) xc15_50 rfl rfl) xc15_51 rfl rfl) xc15_52 rfl rfl) xc15_53 rfl rfl) xc15_54 rfl rfl) xc15_55 rfl rfl) xc15_56 rfl rfl) xc15_57 rfl rfl) xc15_58 rfl rfl) xc15_59 rfl rfl) xc15_60 rfl rfl)
theorem xl15 : link 514 false false (evenRows (read x15)) xv15 ws radial15 = true :=
  linkFull xt15 xc15 (by decide +kernel)
