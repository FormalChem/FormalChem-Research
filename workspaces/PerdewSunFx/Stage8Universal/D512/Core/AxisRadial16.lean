import Stage8Universal.D512.Core.AxesD512_16
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x16 : Data := xTaylor 16
theorem xr16_0 : block (radChecks 16 x16) 0 80 = true := radBlock_to_block 16 x16 0 80 (by decide +kernel)
theorem xr16_1 : block (radChecks 16 x16) 80 80 = true := radBlock_to_block 16 x16 80 80 (by decide +kernel)
theorem xr16_2 : block (radChecks 16 x16) 160 80 = true := radBlock_to_block 16 x16 160 80 (by decide +kernel)
theorem xr16_3 : block (radChecks 16 x16) 240 80 = true := radBlock_to_block 16 x16 240 80 (by decide +kernel)
theorem xr16_4 : block (radChecks 16 x16) 320 80 = true := radBlock_to_block 16 x16 320 80 (by decide +kernel)
theorem xr16_5 : block (radChecks 16 x16) 400 80 = true := radBlock_to_block 16 x16 400 80 (by decide +kernel)
theorem xr16_6 : block (radChecks 16 x16) 480 80 = true := radBlock_to_block 16 x16 480 80 (by decide +kernel)
theorem xr16_7 : block (radChecks 16 x16) 560 80 = true := radBlock_to_block 16 x16 560 80 (by decide +kernel)
theorem xr16_8 : block (radChecks 16 x16) 640 80 = true := radBlock_to_block 16 x16 640 80 (by decide +kernel)
theorem xr16_9 : block (radChecks 16 x16) 720 80 = true := radBlock_to_block 16 x16 720 80 (by decide +kernel)
theorem xr16_10 : block (radChecks 16 x16) 800 80 = true := radBlock_to_block 16 x16 800 80 (by decide +kernel)
theorem xr16_11 : block (radChecks 16 x16) 880 80 = true := radBlock_to_block 16 x16 880 80 (by decide +kernel)
theorem xr16_12 : block (radChecks 16 x16) 960 65 = true := radBlock_to_block 16 x16 960 65 (by decide +kernel)
theorem xr16 : radialOK (xcell 16) (read x16) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr16_0 xr16_1 rfl rfl) xr16_2 rfl rfl) xr16_3 rfl rfl) xr16_4 rfl rfl) xr16_5 rfl rfl) xr16_6 rfl rfl) xr16_7 rfl rfl) xr16_8 rfl rfl) xr16_9 rfl rfl) xr16_10 rfl rfl) xr16_11 rfl rfl) xr16_12 rfl rfl) (by decide +kernel)

def xv16 : PackedRows := xPacked 16
theorem xt16_0 : block (taylorOK (evenRows (read x16)) xv16) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 0 65 (by decide +kernel)
theorem xt16_1 : block (taylorOK (evenRows (read x16)) xv16) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 65 65 (by decide +kernel)
theorem xt16_2 : block (taylorOK (evenRows (read x16)) xv16) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 130 65 (by decide +kernel)
theorem xt16_3 : block (taylorOK (evenRows (read x16)) xv16) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 195 65 (by decide +kernel)
theorem xt16_4 : block (taylorOK (evenRows (read x16)) xv16) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 260 65 (by decide +kernel)
theorem xt16_5 : block (taylorOK (evenRows (read x16)) xv16) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 325 65 (by decide +kernel)
theorem xt16_6 : block (taylorOK (evenRows (read x16)) xv16) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 390 65 (by decide +kernel)
theorem xt16_7 : block (taylorOK (evenRows (read x16)) xv16) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x16 xv16 455 59 (by decide +kernel)
theorem xt16 : every (taylorOK (evenRows (read x16)) xv16) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt16_0 xt16_1 rfl rfl) xt16_2 rfl rfl) xt16_3 rfl rfl) xt16_4 rfl rfl) xt16_5 rfl rfl) xt16_6 rfl rfl) xt16_7 rfl rfl)
theorem xc16_0 : block (columnOK false false xv16 ws radial16) 0 1 = true := by decide +kernel
theorem xc16_1 : block (columnOK false false xv16 ws radial16) 1 1 = true := by decide +kernel
theorem xc16_2 : block (columnOK false false xv16 ws radial16) 2 1 = true := by decide +kernel
theorem xc16_3 : block (columnOK false false xv16 ws radial16) 3 1 = true := by decide +kernel
theorem xc16_4 : block (columnOK false false xv16 ws radial16) 4 1 = true := by decide +kernel
theorem xc16_5 : block (columnOK false false xv16 ws radial16) 5 1 = true := by decide +kernel
theorem xc16_6 : block (columnOK false false xv16 ws radial16) 6 1 = true := by decide +kernel
theorem xc16_7 : block (columnOK false false xv16 ws radial16) 7 1 = true := by decide +kernel
theorem xc16_8 : block (columnOK false false xv16 ws radial16) 8 1 = true := by decide +kernel
theorem xc16_9 : block (columnOK false false xv16 ws radial16) 9 1 = true := by decide +kernel
theorem xc16_10 : block (columnOK false false xv16 ws radial16) 10 1 = true := by decide +kernel
theorem xc16_11 : block (columnOK false false xv16 ws radial16) 11 1 = true := by decide +kernel
theorem xc16_12 : block (columnOK false false xv16 ws radial16) 12 1 = true := by decide +kernel
theorem xc16_13 : block (columnOK false false xv16 ws radial16) 13 1 = true := by decide +kernel
theorem xc16_14 : block (columnOK false false xv16 ws radial16) 14 1 = true := by decide +kernel
theorem xc16_15 : block (columnOK false false xv16 ws radial16) 15 1 = true := by decide +kernel
theorem xc16_16 : block (columnOK false false xv16 ws radial16) 16 1 = true := by decide +kernel
theorem xc16_17 : block (columnOK false false xv16 ws radial16) 17 1 = true := by decide +kernel
theorem xc16_18 : block (columnOK false false xv16 ws radial16) 18 1 = true := by decide +kernel
theorem xc16_19 : block (columnOK false false xv16 ws radial16) 19 1 = true := by decide +kernel
theorem xc16_20 : block (columnOK false false xv16 ws radial16) 20 1 = true := by decide +kernel
theorem xc16_21 : block (columnOK false false xv16 ws radial16) 21 1 = true := by decide +kernel
theorem xc16_22 : block (columnOK false false xv16 ws radial16) 22 1 = true := by decide +kernel
theorem xc16_23 : block (columnOK false false xv16 ws radial16) 23 1 = true := by decide +kernel
theorem xc16_24 : block (columnOK false false xv16 ws radial16) 24 1 = true := by decide +kernel
theorem xc16_25 : block (columnOK false false xv16 ws radial16) 25 1 = true := by decide +kernel
theorem xc16_26 : block (columnOK false false xv16 ws radial16) 26 1 = true := by decide +kernel
theorem xc16_27 : block (columnOK false false xv16 ws radial16) 27 1 = true := by decide +kernel
theorem xc16_28 : block (columnOK false false xv16 ws radial16) 28 1 = true := by decide +kernel
theorem xc16_29 : block (columnOK false false xv16 ws radial16) 29 1 = true := by decide +kernel
theorem xc16_30 : block (columnOK false false xv16 ws radial16) 30 1 = true := by decide +kernel
theorem xc16_31 : block (columnOK false false xv16 ws radial16) 31 1 = true := by decide +kernel
theorem xc16_32 : block (columnOK false false xv16 ws radial16) 32 1 = true := by decide +kernel
theorem xc16_33 : block (columnOK false false xv16 ws radial16) 33 1 = true := by decide +kernel
theorem xc16_34 : block (columnOK false false xv16 ws radial16) 34 1 = true := by decide +kernel
theorem xc16_35 : block (columnOK false false xv16 ws radial16) 35 1 = true := by decide +kernel
theorem xc16_36 : block (columnOK false false xv16 ws radial16) 36 1 = true := by decide +kernel
theorem xc16_37 : block (columnOK false false xv16 ws radial16) 37 1 = true := by decide +kernel
theorem xc16_38 : block (columnOK false false xv16 ws radial16) 38 1 = true := by decide +kernel
theorem xc16_39 : block (columnOK false false xv16 ws radial16) 39 1 = true := by decide +kernel
theorem xc16_40 : block (columnOK false false xv16 ws radial16) 40 1 = true := by decide +kernel
theorem xc16_41 : block (columnOK false false xv16 ws radial16) 41 1 = true := by decide +kernel
theorem xc16_42 : block (columnOK false false xv16 ws radial16) 42 1 = true := by decide +kernel
theorem xc16_43 : block (columnOK false false xv16 ws radial16) 43 1 = true := by decide +kernel
theorem xc16_44 : block (columnOK false false xv16 ws radial16) 44 1 = true := by decide +kernel
theorem xc16_45 : block (columnOK false false xv16 ws radial16) 45 1 = true := by decide +kernel
theorem xc16_46 : block (columnOK false false xv16 ws radial16) 46 1 = true := by decide +kernel
theorem xc16_47 : block (columnOK false false xv16 ws radial16) 47 1 = true := by decide +kernel
theorem xc16_48 : block (columnOK false false xv16 ws radial16) 48 1 = true := by decide +kernel
theorem xc16_49 : block (columnOK false false xv16 ws radial16) 49 1 = true := by decide +kernel
theorem xc16_50 : block (columnOK false false xv16 ws radial16) 50 1 = true := by decide +kernel
theorem xc16_51 : block (columnOK false false xv16 ws radial16) 51 1 = true := by decide +kernel
theorem xc16_52 : block (columnOK false false xv16 ws radial16) 52 1 = true := by decide +kernel
theorem xc16_53 : block (columnOK false false xv16 ws radial16) 53 1 = true := by decide +kernel
theorem xc16_54 : block (columnOK false false xv16 ws radial16) 54 1 = true := by decide +kernel
theorem xc16_55 : block (columnOK false false xv16 ws radial16) 55 1 = true := by decide +kernel
theorem xc16_56 : block (columnOK false false xv16 ws radial16) 56 1 = true := by decide +kernel
theorem xc16_57 : block (columnOK false false xv16 ws radial16) 57 1 = true := by decide +kernel
theorem xc16_58 : block (columnOK false false xv16 ws radial16) 58 1 = true := by decide +kernel
theorem xc16_59 : block (columnOK false false xv16 ws radial16) 59 1 = true := by decide +kernel
theorem xc16_60 : block (columnOK false false xv16 ws radial16) 60 1 = true := by decide +kernel
theorem xc16 : every (columnOK false false xv16 ws radial16) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc16_0 xc16_1 rfl rfl) xc16_2 rfl rfl) xc16_3 rfl rfl) xc16_4 rfl rfl) xc16_5 rfl rfl) xc16_6 rfl rfl) xc16_7 rfl rfl) xc16_8 rfl rfl) xc16_9 rfl rfl) xc16_10 rfl rfl) xc16_11 rfl rfl) xc16_12 rfl rfl) xc16_13 rfl rfl) xc16_14 rfl rfl) xc16_15 rfl rfl) xc16_16 rfl rfl) xc16_17 rfl rfl) xc16_18 rfl rfl) xc16_19 rfl rfl) xc16_20 rfl rfl) xc16_21 rfl rfl) xc16_22 rfl rfl) xc16_23 rfl rfl) xc16_24 rfl rfl) xc16_25 rfl rfl) xc16_26 rfl rfl) xc16_27 rfl rfl) xc16_28 rfl rfl) xc16_29 rfl rfl) xc16_30 rfl rfl) xc16_31 rfl rfl) xc16_32 rfl rfl) xc16_33 rfl rfl) xc16_34 rfl rfl) xc16_35 rfl rfl) xc16_36 rfl rfl) xc16_37 rfl rfl) xc16_38 rfl rfl) xc16_39 rfl rfl) xc16_40 rfl rfl) xc16_41 rfl rfl) xc16_42 rfl rfl) xc16_43 rfl rfl) xc16_44 rfl rfl) xc16_45 rfl rfl) xc16_46 rfl rfl) xc16_47 rfl rfl) xc16_48 rfl rfl) xc16_49 rfl rfl) xc16_50 rfl rfl) xc16_51 rfl rfl) xc16_52 rfl rfl) xc16_53 rfl rfl) xc16_54 rfl rfl) xc16_55 rfl rfl) xc16_56 rfl rfl) xc16_57 rfl rfl) xc16_58 rfl rfl) xc16_59 rfl rfl) xc16_60 rfl rfl)
theorem xl16 : link 514 false false (evenRows (read x16)) xv16 ws radial16 = true :=
  linkFull xt16 xc16 (by decide +kernel)
