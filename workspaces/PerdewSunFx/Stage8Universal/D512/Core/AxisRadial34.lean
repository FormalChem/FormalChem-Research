import Stage8Universal.D512.Core.AxesD512_2
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x34 : Data := xTaylor 34
theorem xr34_0 : block (radChecks 34 x34) 0 80 = true := radBlock_to_block 34 x34 0 80 (by decide +kernel)
theorem xr34_1 : block (radChecks 34 x34) 80 80 = true := radBlock_to_block 34 x34 80 80 (by decide +kernel)
theorem xr34_2 : block (radChecks 34 x34) 160 80 = true := radBlock_to_block 34 x34 160 80 (by decide +kernel)
theorem xr34_3 : block (radChecks 34 x34) 240 80 = true := radBlock_to_block 34 x34 240 80 (by decide +kernel)
theorem xr34_4 : block (radChecks 34 x34) 320 80 = true := radBlock_to_block 34 x34 320 80 (by decide +kernel)
theorem xr34_5 : block (radChecks 34 x34) 400 80 = true := radBlock_to_block 34 x34 400 80 (by decide +kernel)
theorem xr34_6 : block (radChecks 34 x34) 480 80 = true := radBlock_to_block 34 x34 480 80 (by decide +kernel)
theorem xr34_7 : block (radChecks 34 x34) 560 80 = true := radBlock_to_block 34 x34 560 80 (by decide +kernel)
theorem xr34_8 : block (radChecks 34 x34) 640 80 = true := radBlock_to_block 34 x34 640 80 (by decide +kernel)
theorem xr34_9 : block (radChecks 34 x34) 720 80 = true := radBlock_to_block 34 x34 720 80 (by decide +kernel)
theorem xr34_10 : block (radChecks 34 x34) 800 80 = true := radBlock_to_block 34 x34 800 80 (by decide +kernel)
theorem xr34_11 : block (radChecks 34 x34) 880 80 = true := radBlock_to_block 34 x34 880 80 (by decide +kernel)
theorem xr34_12 : block (radChecks 34 x34) 960 65 = true := radBlock_to_block 34 x34 960 65 (by decide +kernel)
theorem xr34 : radialOK (xcell 34) (read x34) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr34_0 xr34_1 rfl rfl) xr34_2 rfl rfl) xr34_3 rfl rfl) xr34_4 rfl rfl) xr34_5 rfl rfl) xr34_6 rfl rfl) xr34_7 rfl rfl) xr34_8 rfl rfl) xr34_9 rfl rfl) xr34_10 rfl rfl) xr34_11 rfl rfl) xr34_12 rfl rfl) (by decide +kernel)

def xv34 : PackedRows := xPacked 34
theorem xt34_0 : block (taylorOK (evenRows (read x34)) xv34) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 0 65 (by decide +kernel)
theorem xt34_1 : block (taylorOK (evenRows (read x34)) xv34) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 65 65 (by decide +kernel)
theorem xt34_2 : block (taylorOK (evenRows (read x34)) xv34) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 130 65 (by decide +kernel)
theorem xt34_3 : block (taylorOK (evenRows (read x34)) xv34) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 195 65 (by decide +kernel)
theorem xt34_4 : block (taylorOK (evenRows (read x34)) xv34) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 260 65 (by decide +kernel)
theorem xt34_5 : block (taylorOK (evenRows (read x34)) xv34) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 325 65 (by decide +kernel)
theorem xt34_6 : block (taylorOK (evenRows (read x34)) xv34) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 390 65 (by decide +kernel)
theorem xt34_7 : block (taylorOK (evenRows (read x34)) xv34) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x34 xv34 455 59 (by decide +kernel)
theorem xt34 : every (taylorOK (evenRows (read x34)) xv34) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt34_0 xt34_1 rfl rfl) xt34_2 rfl rfl) xt34_3 rfl rfl) xt34_4 rfl rfl) xt34_5 rfl rfl) xt34_6 rfl rfl) xt34_7 rfl rfl)
theorem xc34_0 : block (columnOK false false xv34 ws radial34) 0 1 = true := by decide +kernel
theorem xc34_1 : block (columnOK false false xv34 ws radial34) 1 1 = true := by decide +kernel
theorem xc34_2 : block (columnOK false false xv34 ws radial34) 2 1 = true := by decide +kernel
theorem xc34_3 : block (columnOK false false xv34 ws radial34) 3 1 = true := by decide +kernel
theorem xc34_4 : block (columnOK false false xv34 ws radial34) 4 1 = true := by decide +kernel
theorem xc34_5 : block (columnOK false false xv34 ws radial34) 5 1 = true := by decide +kernel
theorem xc34_6 : block (columnOK false false xv34 ws radial34) 6 1 = true := by decide +kernel
theorem xc34_7 : block (columnOK false false xv34 ws radial34) 7 1 = true := by decide +kernel
theorem xc34_8 : block (columnOK false false xv34 ws radial34) 8 1 = true := by decide +kernel
theorem xc34_9 : block (columnOK false false xv34 ws radial34) 9 1 = true := by decide +kernel
theorem xc34_10 : block (columnOK false false xv34 ws radial34) 10 1 = true := by decide +kernel
theorem xc34_11 : block (columnOK false false xv34 ws radial34) 11 1 = true := by decide +kernel
theorem xc34_12 : block (columnOK false false xv34 ws radial34) 12 1 = true := by decide +kernel
theorem xc34_13 : block (columnOK false false xv34 ws radial34) 13 1 = true := by decide +kernel
theorem xc34_14 : block (columnOK false false xv34 ws radial34) 14 1 = true := by decide +kernel
theorem xc34_15 : block (columnOK false false xv34 ws radial34) 15 1 = true := by decide +kernel
theorem xc34_16 : block (columnOK false false xv34 ws radial34) 16 1 = true := by decide +kernel
theorem xc34_17 : block (columnOK false false xv34 ws radial34) 17 1 = true := by decide +kernel
theorem xc34_18 : block (columnOK false false xv34 ws radial34) 18 1 = true := by decide +kernel
theorem xc34_19 : block (columnOK false false xv34 ws radial34) 19 1 = true := by decide +kernel
theorem xc34_20 : block (columnOK false false xv34 ws radial34) 20 1 = true := by decide +kernel
theorem xc34_21 : block (columnOK false false xv34 ws radial34) 21 1 = true := by decide +kernel
theorem xc34_22 : block (columnOK false false xv34 ws radial34) 22 1 = true := by decide +kernel
theorem xc34_23 : block (columnOK false false xv34 ws radial34) 23 1 = true := by decide +kernel
theorem xc34_24 : block (columnOK false false xv34 ws radial34) 24 1 = true := by decide +kernel
theorem xc34_25 : block (columnOK false false xv34 ws radial34) 25 1 = true := by decide +kernel
theorem xc34_26 : block (columnOK false false xv34 ws radial34) 26 1 = true := by decide +kernel
theorem xc34_27 : block (columnOK false false xv34 ws radial34) 27 1 = true := by decide +kernel
theorem xc34_28 : block (columnOK false false xv34 ws radial34) 28 1 = true := by decide +kernel
theorem xc34_29 : block (columnOK false false xv34 ws radial34) 29 1 = true := by decide +kernel
theorem xc34_30 : block (columnOK false false xv34 ws radial34) 30 1 = true := by decide +kernel
theorem xc34_31 : block (columnOK false false xv34 ws radial34) 31 1 = true := by decide +kernel
theorem xc34_32 : block (columnOK false false xv34 ws radial34) 32 1 = true := by decide +kernel
theorem xc34_33 : block (columnOK false false xv34 ws radial34) 33 1 = true := by decide +kernel
theorem xc34_34 : block (columnOK false false xv34 ws radial34) 34 1 = true := by decide +kernel
theorem xc34_35 : block (columnOK false false xv34 ws radial34) 35 1 = true := by decide +kernel
theorem xc34_36 : block (columnOK false false xv34 ws radial34) 36 1 = true := by decide +kernel
theorem xc34_37 : block (columnOK false false xv34 ws radial34) 37 1 = true := by decide +kernel
theorem xc34_38 : block (columnOK false false xv34 ws radial34) 38 1 = true := by decide +kernel
theorem xc34_39 : block (columnOK false false xv34 ws radial34) 39 1 = true := by decide +kernel
theorem xc34_40 : block (columnOK false false xv34 ws radial34) 40 1 = true := by decide +kernel
theorem xc34_41 : block (columnOK false false xv34 ws radial34) 41 1 = true := by decide +kernel
theorem xc34_42 : block (columnOK false false xv34 ws radial34) 42 1 = true := by decide +kernel
theorem xc34_43 : block (columnOK false false xv34 ws radial34) 43 1 = true := by decide +kernel
theorem xc34_44 : block (columnOK false false xv34 ws radial34) 44 1 = true := by decide +kernel
theorem xc34_45 : block (columnOK false false xv34 ws radial34) 45 1 = true := by decide +kernel
theorem xc34_46 : block (columnOK false false xv34 ws radial34) 46 1 = true := by decide +kernel
theorem xc34_47 : block (columnOK false false xv34 ws radial34) 47 1 = true := by decide +kernel
theorem xc34_48 : block (columnOK false false xv34 ws radial34) 48 1 = true := by decide +kernel
theorem xc34_49 : block (columnOK false false xv34 ws radial34) 49 1 = true := by decide +kernel
theorem xc34_50 : block (columnOK false false xv34 ws radial34) 50 1 = true := by decide +kernel
theorem xc34_51 : block (columnOK false false xv34 ws radial34) 51 1 = true := by decide +kernel
theorem xc34_52 : block (columnOK false false xv34 ws radial34) 52 1 = true := by decide +kernel
theorem xc34_53 : block (columnOK false false xv34 ws radial34) 53 1 = true := by decide +kernel
theorem xc34_54 : block (columnOK false false xv34 ws radial34) 54 1 = true := by decide +kernel
theorem xc34_55 : block (columnOK false false xv34 ws radial34) 55 1 = true := by decide +kernel
theorem xc34_56 : block (columnOK false false xv34 ws radial34) 56 1 = true := by decide +kernel
theorem xc34_57 : block (columnOK false false xv34 ws radial34) 57 1 = true := by decide +kernel
theorem xc34_58 : block (columnOK false false xv34 ws radial34) 58 1 = true := by decide +kernel
theorem xc34_59 : block (columnOK false false xv34 ws radial34) 59 1 = true := by decide +kernel
theorem xc34_60 : block (columnOK false false xv34 ws radial34) 60 1 = true := by decide +kernel
theorem xc34 : every (columnOK false false xv34 ws radial34) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc34_0 xc34_1 rfl rfl) xc34_2 rfl rfl) xc34_3 rfl rfl) xc34_4 rfl rfl) xc34_5 rfl rfl) xc34_6 rfl rfl) xc34_7 rfl rfl) xc34_8 rfl rfl) xc34_9 rfl rfl) xc34_10 rfl rfl) xc34_11 rfl rfl) xc34_12 rfl rfl) xc34_13 rfl rfl) xc34_14 rfl rfl) xc34_15 rfl rfl) xc34_16 rfl rfl) xc34_17 rfl rfl) xc34_18 rfl rfl) xc34_19 rfl rfl) xc34_20 rfl rfl) xc34_21 rfl rfl) xc34_22 rfl rfl) xc34_23 rfl rfl) xc34_24 rfl rfl) xc34_25 rfl rfl) xc34_26 rfl rfl) xc34_27 rfl rfl) xc34_28 rfl rfl) xc34_29 rfl rfl) xc34_30 rfl rfl) xc34_31 rfl rfl) xc34_32 rfl rfl) xc34_33 rfl rfl) xc34_34 rfl rfl) xc34_35 rfl rfl) xc34_36 rfl rfl) xc34_37 rfl rfl) xc34_38 rfl rfl) xc34_39 rfl rfl) xc34_40 rfl rfl) xc34_41 rfl rfl) xc34_42 rfl rfl) xc34_43 rfl rfl) xc34_44 rfl rfl) xc34_45 rfl rfl) xc34_46 rfl rfl) xc34_47 rfl rfl) xc34_48 rfl rfl) xc34_49 rfl rfl) xc34_50 rfl rfl) xc34_51 rfl rfl) xc34_52 rfl rfl) xc34_53 rfl rfl) xc34_54 rfl rfl) xc34_55 rfl rfl) xc34_56 rfl rfl) xc34_57 rfl rfl) xc34_58 rfl rfl) xc34_59 rfl rfl) xc34_60 rfl rfl)
theorem xl34 : link 514 false false (evenRows (read x34)) xv34 ws radial34 = true :=
  linkFull xt34 xc34 (by decide +kernel)
