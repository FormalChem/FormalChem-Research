import Stage8Universal.D512.Core.AxesD512_13
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x13 : Data := xTaylor 13
theorem xr13_0 : block (radChecks 13 x13) 0 80 = true := radBlock_to_block 13 x13 0 80 (by decide +kernel)
theorem xr13_1 : block (radChecks 13 x13) 80 80 = true := radBlock_to_block 13 x13 80 80 (by decide +kernel)
theorem xr13_2 : block (radChecks 13 x13) 160 80 = true := radBlock_to_block 13 x13 160 80 (by decide +kernel)
theorem xr13_3 : block (radChecks 13 x13) 240 80 = true := radBlock_to_block 13 x13 240 80 (by decide +kernel)
theorem xr13_4 : block (radChecks 13 x13) 320 80 = true := radBlock_to_block 13 x13 320 80 (by decide +kernel)
theorem xr13_5 : block (radChecks 13 x13) 400 80 = true := radBlock_to_block 13 x13 400 80 (by decide +kernel)
theorem xr13_6 : block (radChecks 13 x13) 480 80 = true := radBlock_to_block 13 x13 480 80 (by decide +kernel)
theorem xr13_7 : block (radChecks 13 x13) 560 80 = true := radBlock_to_block 13 x13 560 80 (by decide +kernel)
theorem xr13_8 : block (radChecks 13 x13) 640 80 = true := radBlock_to_block 13 x13 640 80 (by decide +kernel)
theorem xr13_9 : block (radChecks 13 x13) 720 80 = true := radBlock_to_block 13 x13 720 80 (by decide +kernel)
theorem xr13_10 : block (radChecks 13 x13) 800 80 = true := radBlock_to_block 13 x13 800 80 (by decide +kernel)
theorem xr13_11 : block (radChecks 13 x13) 880 80 = true := radBlock_to_block 13 x13 880 80 (by decide +kernel)
theorem xr13_12 : block (radChecks 13 x13) 960 65 = true := radBlock_to_block 13 x13 960 65 (by decide +kernel)
theorem xr13 : radialOK (xcell 13) (read x13) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr13_0 xr13_1 rfl rfl) xr13_2 rfl rfl) xr13_3 rfl rfl) xr13_4 rfl rfl) xr13_5 rfl rfl) xr13_6 rfl rfl) xr13_7 rfl rfl) xr13_8 rfl rfl) xr13_9 rfl rfl) xr13_10 rfl rfl) xr13_11 rfl rfl) xr13_12 rfl rfl) (by decide +kernel)

def xv13 : PackedRows := xPacked 13
theorem xt13_0 : block (taylorOK (evenRows (read x13)) xv13) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 0 65 (by decide +kernel)
theorem xt13_1 : block (taylorOK (evenRows (read x13)) xv13) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 65 65 (by decide +kernel)
theorem xt13_2 : block (taylorOK (evenRows (read x13)) xv13) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 130 65 (by decide +kernel)
theorem xt13_3 : block (taylorOK (evenRows (read x13)) xv13) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 195 65 (by decide +kernel)
theorem xt13_4 : block (taylorOK (evenRows (read x13)) xv13) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 260 65 (by decide +kernel)
theorem xt13_5 : block (taylorOK (evenRows (read x13)) xv13) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 325 65 (by decide +kernel)
theorem xt13_6 : block (taylorOK (evenRows (read x13)) xv13) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 390 65 (by decide +kernel)
theorem xt13_7 : block (taylorOK (evenRows (read x13)) xv13) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x13 xv13 455 59 (by decide +kernel)
theorem xt13 : every (taylorOK (evenRows (read x13)) xv13) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt13_0 xt13_1 rfl rfl) xt13_2 rfl rfl) xt13_3 rfl rfl) xt13_4 rfl rfl) xt13_5 rfl rfl) xt13_6 rfl rfl) xt13_7 rfl rfl)
theorem xc13_0 : block (columnOK false false xv13 ws radial13) 0 1 = true := by decide +kernel
theorem xc13_1 : block (columnOK false false xv13 ws radial13) 1 1 = true := by decide +kernel
theorem xc13_2 : block (columnOK false false xv13 ws radial13) 2 1 = true := by decide +kernel
theorem xc13_3 : block (columnOK false false xv13 ws radial13) 3 1 = true := by decide +kernel
theorem xc13_4 : block (columnOK false false xv13 ws radial13) 4 1 = true := by decide +kernel
theorem xc13_5 : block (columnOK false false xv13 ws radial13) 5 1 = true := by decide +kernel
theorem xc13_6 : block (columnOK false false xv13 ws radial13) 6 1 = true := by decide +kernel
theorem xc13_7 : block (columnOK false false xv13 ws radial13) 7 1 = true := by decide +kernel
theorem xc13_8 : block (columnOK false false xv13 ws radial13) 8 1 = true := by decide +kernel
theorem xc13_9 : block (columnOK false false xv13 ws radial13) 9 1 = true := by decide +kernel
theorem xc13_10 : block (columnOK false false xv13 ws radial13) 10 1 = true := by decide +kernel
theorem xc13_11 : block (columnOK false false xv13 ws radial13) 11 1 = true := by decide +kernel
theorem xc13_12 : block (columnOK false false xv13 ws radial13) 12 1 = true := by decide +kernel
theorem xc13_13 : block (columnOK false false xv13 ws radial13) 13 1 = true := by decide +kernel
theorem xc13_14 : block (columnOK false false xv13 ws radial13) 14 1 = true := by decide +kernel
theorem xc13_15 : block (columnOK false false xv13 ws radial13) 15 1 = true := by decide +kernel
theorem xc13_16 : block (columnOK false false xv13 ws radial13) 16 1 = true := by decide +kernel
theorem xc13_17 : block (columnOK false false xv13 ws radial13) 17 1 = true := by decide +kernel
theorem xc13_18 : block (columnOK false false xv13 ws radial13) 18 1 = true := by decide +kernel
theorem xc13_19 : block (columnOK false false xv13 ws radial13) 19 1 = true := by decide +kernel
theorem xc13_20 : block (columnOK false false xv13 ws radial13) 20 1 = true := by decide +kernel
theorem xc13_21 : block (columnOK false false xv13 ws radial13) 21 1 = true := by decide +kernel
theorem xc13_22 : block (columnOK false false xv13 ws radial13) 22 1 = true := by decide +kernel
theorem xc13_23 : block (columnOK false false xv13 ws radial13) 23 1 = true := by decide +kernel
theorem xc13_24 : block (columnOK false false xv13 ws radial13) 24 1 = true := by decide +kernel
theorem xc13_25 : block (columnOK false false xv13 ws radial13) 25 1 = true := by decide +kernel
theorem xc13_26 : block (columnOK false false xv13 ws radial13) 26 1 = true := by decide +kernel
theorem xc13_27 : block (columnOK false false xv13 ws radial13) 27 1 = true := by decide +kernel
theorem xc13_28 : block (columnOK false false xv13 ws radial13) 28 1 = true := by decide +kernel
theorem xc13_29 : block (columnOK false false xv13 ws radial13) 29 1 = true := by decide +kernel
theorem xc13_30 : block (columnOK false false xv13 ws radial13) 30 1 = true := by decide +kernel
theorem xc13_31 : block (columnOK false false xv13 ws radial13) 31 1 = true := by decide +kernel
theorem xc13_32 : block (columnOK false false xv13 ws radial13) 32 1 = true := by decide +kernel
theorem xc13_33 : block (columnOK false false xv13 ws radial13) 33 1 = true := by decide +kernel
theorem xc13_34 : block (columnOK false false xv13 ws radial13) 34 1 = true := by decide +kernel
theorem xc13_35 : block (columnOK false false xv13 ws radial13) 35 1 = true := by decide +kernel
theorem xc13_36 : block (columnOK false false xv13 ws radial13) 36 1 = true := by decide +kernel
theorem xc13_37 : block (columnOK false false xv13 ws radial13) 37 1 = true := by decide +kernel
theorem xc13_38 : block (columnOK false false xv13 ws radial13) 38 1 = true := by decide +kernel
theorem xc13_39 : block (columnOK false false xv13 ws radial13) 39 1 = true := by decide +kernel
theorem xc13_40 : block (columnOK false false xv13 ws radial13) 40 1 = true := by decide +kernel
theorem xc13_41 : block (columnOK false false xv13 ws radial13) 41 1 = true := by decide +kernel
theorem xc13_42 : block (columnOK false false xv13 ws radial13) 42 1 = true := by decide +kernel
theorem xc13_43 : block (columnOK false false xv13 ws radial13) 43 1 = true := by decide +kernel
theorem xc13_44 : block (columnOK false false xv13 ws radial13) 44 1 = true := by decide +kernel
theorem xc13_45 : block (columnOK false false xv13 ws radial13) 45 1 = true := by decide +kernel
theorem xc13_46 : block (columnOK false false xv13 ws radial13) 46 1 = true := by decide +kernel
theorem xc13_47 : block (columnOK false false xv13 ws radial13) 47 1 = true := by decide +kernel
theorem xc13_48 : block (columnOK false false xv13 ws radial13) 48 1 = true := by decide +kernel
theorem xc13_49 : block (columnOK false false xv13 ws radial13) 49 1 = true := by decide +kernel
theorem xc13_50 : block (columnOK false false xv13 ws radial13) 50 1 = true := by decide +kernel
theorem xc13_51 : block (columnOK false false xv13 ws radial13) 51 1 = true := by decide +kernel
theorem xc13_52 : block (columnOK false false xv13 ws radial13) 52 1 = true := by decide +kernel
theorem xc13_53 : block (columnOK false false xv13 ws radial13) 53 1 = true := by decide +kernel
theorem xc13_54 : block (columnOK false false xv13 ws radial13) 54 1 = true := by decide +kernel
theorem xc13_55 : block (columnOK false false xv13 ws radial13) 55 1 = true := by decide +kernel
theorem xc13_56 : block (columnOK false false xv13 ws radial13) 56 1 = true := by decide +kernel
theorem xc13_57 : block (columnOK false false xv13 ws radial13) 57 1 = true := by decide +kernel
theorem xc13_58 : block (columnOK false false xv13 ws radial13) 58 1 = true := by decide +kernel
theorem xc13_59 : block (columnOK false false xv13 ws radial13) 59 1 = true := by decide +kernel
theorem xc13_60 : block (columnOK false false xv13 ws radial13) 60 1 = true := by decide +kernel
theorem xc13 : every (columnOK false false xv13 ws radial13) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc13_0 xc13_1 rfl rfl) xc13_2 rfl rfl) xc13_3 rfl rfl) xc13_4 rfl rfl) xc13_5 rfl rfl) xc13_6 rfl rfl) xc13_7 rfl rfl) xc13_8 rfl rfl) xc13_9 rfl rfl) xc13_10 rfl rfl) xc13_11 rfl rfl) xc13_12 rfl rfl) xc13_13 rfl rfl) xc13_14 rfl rfl) xc13_15 rfl rfl) xc13_16 rfl rfl) xc13_17 rfl rfl) xc13_18 rfl rfl) xc13_19 rfl rfl) xc13_20 rfl rfl) xc13_21 rfl rfl) xc13_22 rfl rfl) xc13_23 rfl rfl) xc13_24 rfl rfl) xc13_25 rfl rfl) xc13_26 rfl rfl) xc13_27 rfl rfl) xc13_28 rfl rfl) xc13_29 rfl rfl) xc13_30 rfl rfl) xc13_31 rfl rfl) xc13_32 rfl rfl) xc13_33 rfl rfl) xc13_34 rfl rfl) xc13_35 rfl rfl) xc13_36 rfl rfl) xc13_37 rfl rfl) xc13_38 rfl rfl) xc13_39 rfl rfl) xc13_40 rfl rfl) xc13_41 rfl rfl) xc13_42 rfl rfl) xc13_43 rfl rfl) xc13_44 rfl rfl) xc13_45 rfl rfl) xc13_46 rfl rfl) xc13_47 rfl rfl) xc13_48 rfl rfl) xc13_49 rfl rfl) xc13_50 rfl rfl) xc13_51 rfl rfl) xc13_52 rfl rfl) xc13_53 rfl rfl) xc13_54 rfl rfl) xc13_55 rfl rfl) xc13_56 rfl rfl) xc13_57 rfl rfl) xc13_58 rfl rfl) xc13_59 rfl rfl) xc13_60 rfl rfl)
theorem xl13 : link 514 false false (evenRows (read x13)) xv13 ws radial13 = true :=
  linkFull xt13 xc13 (by decide +kernel)
