import Stage8Universal.D512.Core.AxesD512_23
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x87 : Data := xTaylor 87
theorem xr87_0 : block (radChecks 87 x87) 0 80 = true := radBlock_to_block 87 x87 0 80 (by decide +kernel)
theorem xr87_1 : block (radChecks 87 x87) 80 80 = true := radBlock_to_block 87 x87 80 80 (by decide +kernel)
theorem xr87_2 : block (radChecks 87 x87) 160 80 = true := radBlock_to_block 87 x87 160 80 (by decide +kernel)
theorem xr87_3 : block (radChecks 87 x87) 240 80 = true := radBlock_to_block 87 x87 240 80 (by decide +kernel)
theorem xr87_4 : block (radChecks 87 x87) 320 80 = true := radBlock_to_block 87 x87 320 80 (by decide +kernel)
theorem xr87_5 : block (radChecks 87 x87) 400 80 = true := radBlock_to_block 87 x87 400 80 (by decide +kernel)
theorem xr87_6 : block (radChecks 87 x87) 480 80 = true := radBlock_to_block 87 x87 480 80 (by decide +kernel)
theorem xr87_7 : block (radChecks 87 x87) 560 80 = true := radBlock_to_block 87 x87 560 80 (by decide +kernel)
theorem xr87_8 : block (radChecks 87 x87) 640 80 = true := radBlock_to_block 87 x87 640 80 (by decide +kernel)
theorem xr87_9 : block (radChecks 87 x87) 720 80 = true := radBlock_to_block 87 x87 720 80 (by decide +kernel)
theorem xr87_10 : block (radChecks 87 x87) 800 80 = true := radBlock_to_block 87 x87 800 80 (by decide +kernel)
theorem xr87_11 : block (radChecks 87 x87) 880 80 = true := radBlock_to_block 87 x87 880 80 (by decide +kernel)
theorem xr87_12 : block (radChecks 87 x87) 960 65 = true := radBlock_to_block 87 x87 960 65 (by decide +kernel)
theorem xr87 : radialOK (xcell 87) (read x87) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr87_0 xr87_1 rfl rfl) xr87_2 rfl rfl) xr87_3 rfl rfl) xr87_4 rfl rfl) xr87_5 rfl rfl) xr87_6 rfl rfl) xr87_7 rfl rfl) xr87_8 rfl rfl) xr87_9 rfl rfl) xr87_10 rfl rfl) xr87_11 rfl rfl) xr87_12 rfl rfl) (by decide +kernel)

def xv87 : PackedRows := xPacked 87
theorem xt87_0 : block (taylorOK (evenRows (read x87)) xv87) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 0 65 (by decide +kernel)
theorem xt87_1 : block (taylorOK (evenRows (read x87)) xv87) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 65 65 (by decide +kernel)
theorem xt87_2 : block (taylorOK (evenRows (read x87)) xv87) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 130 65 (by decide +kernel)
theorem xt87_3 : block (taylorOK (evenRows (read x87)) xv87) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 195 65 (by decide +kernel)
theorem xt87_4 : block (taylorOK (evenRows (read x87)) xv87) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 260 65 (by decide +kernel)
theorem xt87_5 : block (taylorOK (evenRows (read x87)) xv87) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 325 65 (by decide +kernel)
theorem xt87_6 : block (taylorOK (evenRows (read x87)) xv87) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 390 65 (by decide +kernel)
theorem xt87_7 : block (taylorOK (evenRows (read x87)) xv87) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x87 xv87 455 59 (by decide +kernel)
theorem xt87 : every (taylorOK (evenRows (read x87)) xv87) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt87_0 xt87_1 rfl rfl) xt87_2 rfl rfl) xt87_3 rfl rfl) xt87_4 rfl rfl) xt87_5 rfl rfl) xt87_6 rfl rfl) xt87_7 rfl rfl)
theorem xc87_0 : block (columnOK false false xv87 ws radial87) 0 1 = true := by decide +kernel
theorem xc87_1 : block (columnOK false false xv87 ws radial87) 1 1 = true := by decide +kernel
theorem xc87_2 : block (columnOK false false xv87 ws radial87) 2 1 = true := by decide +kernel
theorem xc87_3 : block (columnOK false false xv87 ws radial87) 3 1 = true := by decide +kernel
theorem xc87_4 : block (columnOK false false xv87 ws radial87) 4 1 = true := by decide +kernel
theorem xc87_5 : block (columnOK false false xv87 ws radial87) 5 1 = true := by decide +kernel
theorem xc87_6 : block (columnOK false false xv87 ws radial87) 6 1 = true := by decide +kernel
theorem xc87_7 : block (columnOK false false xv87 ws radial87) 7 1 = true := by decide +kernel
theorem xc87_8 : block (columnOK false false xv87 ws radial87) 8 1 = true := by decide +kernel
theorem xc87_9 : block (columnOK false false xv87 ws radial87) 9 1 = true := by decide +kernel
theorem xc87_10 : block (columnOK false false xv87 ws radial87) 10 1 = true := by decide +kernel
theorem xc87_11 : block (columnOK false false xv87 ws radial87) 11 1 = true := by decide +kernel
theorem xc87_12 : block (columnOK false false xv87 ws radial87) 12 1 = true := by decide +kernel
theorem xc87_13 : block (columnOK false false xv87 ws radial87) 13 1 = true := by decide +kernel
theorem xc87_14 : block (columnOK false false xv87 ws radial87) 14 1 = true := by decide +kernel
theorem xc87_15 : block (columnOK false false xv87 ws radial87) 15 1 = true := by decide +kernel
theorem xc87_16 : block (columnOK false false xv87 ws radial87) 16 1 = true := by decide +kernel
theorem xc87_17 : block (columnOK false false xv87 ws radial87) 17 1 = true := by decide +kernel
theorem xc87_18 : block (columnOK false false xv87 ws radial87) 18 1 = true := by decide +kernel
theorem xc87_19 : block (columnOK false false xv87 ws radial87) 19 1 = true := by decide +kernel
theorem xc87_20 : block (columnOK false false xv87 ws radial87) 20 1 = true := by decide +kernel
theorem xc87_21 : block (columnOK false false xv87 ws radial87) 21 1 = true := by decide +kernel
theorem xc87_22 : block (columnOK false false xv87 ws radial87) 22 1 = true := by decide +kernel
theorem xc87_23 : block (columnOK false false xv87 ws radial87) 23 1 = true := by decide +kernel
theorem xc87_24 : block (columnOK false false xv87 ws radial87) 24 1 = true := by decide +kernel
theorem xc87_25 : block (columnOK false false xv87 ws radial87) 25 1 = true := by decide +kernel
theorem xc87_26 : block (columnOK false false xv87 ws radial87) 26 1 = true := by decide +kernel
theorem xc87_27 : block (columnOK false false xv87 ws radial87) 27 1 = true := by decide +kernel
theorem xc87_28 : block (columnOK false false xv87 ws radial87) 28 1 = true := by decide +kernel
theorem xc87_29 : block (columnOK false false xv87 ws radial87) 29 1 = true := by decide +kernel
theorem xc87_30 : block (columnOK false false xv87 ws radial87) 30 1 = true := by decide +kernel
theorem xc87_31 : block (columnOK false false xv87 ws radial87) 31 1 = true := by decide +kernel
theorem xc87_32 : block (columnOK false false xv87 ws radial87) 32 1 = true := by decide +kernel
theorem xc87_33 : block (columnOK false false xv87 ws radial87) 33 1 = true := by decide +kernel
theorem xc87_34 : block (columnOK false false xv87 ws radial87) 34 1 = true := by decide +kernel
theorem xc87_35 : block (columnOK false false xv87 ws radial87) 35 1 = true := by decide +kernel
theorem xc87_36 : block (columnOK false false xv87 ws radial87) 36 1 = true := by decide +kernel
theorem xc87_37 : block (columnOK false false xv87 ws radial87) 37 1 = true := by decide +kernel
theorem xc87_38 : block (columnOK false false xv87 ws radial87) 38 1 = true := by decide +kernel
theorem xc87_39 : block (columnOK false false xv87 ws radial87) 39 1 = true := by decide +kernel
theorem xc87_40 : block (columnOK false false xv87 ws radial87) 40 1 = true := by decide +kernel
theorem xc87_41 : block (columnOK false false xv87 ws radial87) 41 1 = true := by decide +kernel
theorem xc87_42 : block (columnOK false false xv87 ws radial87) 42 1 = true := by decide +kernel
theorem xc87_43 : block (columnOK false false xv87 ws radial87) 43 1 = true := by decide +kernel
theorem xc87_44 : block (columnOK false false xv87 ws radial87) 44 1 = true := by decide +kernel
theorem xc87_45 : block (columnOK false false xv87 ws radial87) 45 1 = true := by decide +kernel
theorem xc87_46 : block (columnOK false false xv87 ws radial87) 46 1 = true := by decide +kernel
theorem xc87_47 : block (columnOK false false xv87 ws radial87) 47 1 = true := by decide +kernel
theorem xc87_48 : block (columnOK false false xv87 ws radial87) 48 1 = true := by decide +kernel
theorem xc87_49 : block (columnOK false false xv87 ws radial87) 49 1 = true := by decide +kernel
theorem xc87_50 : block (columnOK false false xv87 ws radial87) 50 1 = true := by decide +kernel
theorem xc87_51 : block (columnOK false false xv87 ws radial87) 51 1 = true := by decide +kernel
theorem xc87_52 : block (columnOK false false xv87 ws radial87) 52 1 = true := by decide +kernel
theorem xc87_53 : block (columnOK false false xv87 ws radial87) 53 1 = true := by decide +kernel
theorem xc87_54 : block (columnOK false false xv87 ws radial87) 54 1 = true := by decide +kernel
theorem xc87_55 : block (columnOK false false xv87 ws radial87) 55 1 = true := by decide +kernel
theorem xc87_56 : block (columnOK false false xv87 ws radial87) 56 1 = true := by decide +kernel
theorem xc87_57 : block (columnOK false false xv87 ws radial87) 57 1 = true := by decide +kernel
theorem xc87_58 : block (columnOK false false xv87 ws radial87) 58 1 = true := by decide +kernel
theorem xc87_59 : block (columnOK false false xv87 ws radial87) 59 1 = true := by decide +kernel
theorem xc87_60 : block (columnOK false false xv87 ws radial87) 60 1 = true := by decide +kernel
theorem xc87 : every (columnOK false false xv87 ws radial87) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc87_0 xc87_1 rfl rfl) xc87_2 rfl rfl) xc87_3 rfl rfl) xc87_4 rfl rfl) xc87_5 rfl rfl) xc87_6 rfl rfl) xc87_7 rfl rfl) xc87_8 rfl rfl) xc87_9 rfl rfl) xc87_10 rfl rfl) xc87_11 rfl rfl) xc87_12 rfl rfl) xc87_13 rfl rfl) xc87_14 rfl rfl) xc87_15 rfl rfl) xc87_16 rfl rfl) xc87_17 rfl rfl) xc87_18 rfl rfl) xc87_19 rfl rfl) xc87_20 rfl rfl) xc87_21 rfl rfl) xc87_22 rfl rfl) xc87_23 rfl rfl) xc87_24 rfl rfl) xc87_25 rfl rfl) xc87_26 rfl rfl) xc87_27 rfl rfl) xc87_28 rfl rfl) xc87_29 rfl rfl) xc87_30 rfl rfl) xc87_31 rfl rfl) xc87_32 rfl rfl) xc87_33 rfl rfl) xc87_34 rfl rfl) xc87_35 rfl rfl) xc87_36 rfl rfl) xc87_37 rfl rfl) xc87_38 rfl rfl) xc87_39 rfl rfl) xc87_40 rfl rfl) xc87_41 rfl rfl) xc87_42 rfl rfl) xc87_43 rfl rfl) xc87_44 rfl rfl) xc87_45 rfl rfl) xc87_46 rfl rfl) xc87_47 rfl rfl) xc87_48 rfl rfl) xc87_49 rfl rfl) xc87_50 rfl rfl) xc87_51 rfl rfl) xc87_52 rfl rfl) xc87_53 rfl rfl) xc87_54 rfl rfl) xc87_55 rfl rfl) xc87_56 rfl rfl) xc87_57 rfl rfl) xc87_58 rfl rfl) xc87_59 rfl rfl) xc87_60 rfl rfl)
theorem xl87 : link 514 false false (evenRows (read x87)) xv87 ws radial87 = true :=
  linkFull xt87 xc87 (by decide +kernel)
