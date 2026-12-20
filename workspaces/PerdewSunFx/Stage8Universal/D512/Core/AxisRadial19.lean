import Stage8Universal.D512.Core.AxesD512_19
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x19 : Data := xTaylor 19
theorem xr19_0 : block (radChecks 19 x19) 0 80 = true := radBlock_to_block 19 x19 0 80 (by decide +kernel)
theorem xr19_1 : block (radChecks 19 x19) 80 80 = true := radBlock_to_block 19 x19 80 80 (by decide +kernel)
theorem xr19_2 : block (radChecks 19 x19) 160 80 = true := radBlock_to_block 19 x19 160 80 (by decide +kernel)
theorem xr19_3 : block (radChecks 19 x19) 240 80 = true := radBlock_to_block 19 x19 240 80 (by decide +kernel)
theorem xr19_4 : block (radChecks 19 x19) 320 80 = true := radBlock_to_block 19 x19 320 80 (by decide +kernel)
theorem xr19_5 : block (radChecks 19 x19) 400 80 = true := radBlock_to_block 19 x19 400 80 (by decide +kernel)
theorem xr19_6 : block (radChecks 19 x19) 480 80 = true := radBlock_to_block 19 x19 480 80 (by decide +kernel)
theorem xr19_7 : block (radChecks 19 x19) 560 80 = true := radBlock_to_block 19 x19 560 80 (by decide +kernel)
theorem xr19_8 : block (radChecks 19 x19) 640 80 = true := radBlock_to_block 19 x19 640 80 (by decide +kernel)
theorem xr19_9 : block (radChecks 19 x19) 720 80 = true := radBlock_to_block 19 x19 720 80 (by decide +kernel)
theorem xr19_10 : block (radChecks 19 x19) 800 80 = true := radBlock_to_block 19 x19 800 80 (by decide +kernel)
theorem xr19_11 : block (radChecks 19 x19) 880 80 = true := radBlock_to_block 19 x19 880 80 (by decide +kernel)
theorem xr19_12 : block (radChecks 19 x19) 960 65 = true := radBlock_to_block 19 x19 960 65 (by decide +kernel)
theorem xr19 : radialOK (xcell 19) (read x19) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr19_0 xr19_1 rfl rfl) xr19_2 rfl rfl) xr19_3 rfl rfl) xr19_4 rfl rfl) xr19_5 rfl rfl) xr19_6 rfl rfl) xr19_7 rfl rfl) xr19_8 rfl rfl) xr19_9 rfl rfl) xr19_10 rfl rfl) xr19_11 rfl rfl) xr19_12 rfl rfl) (by decide +kernel)

def xv19 : PackedRows := xPacked 19
theorem xt19_0 : block (taylorOK (evenRows (read x19)) xv19) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 0 65 (by decide +kernel)
theorem xt19_1 : block (taylorOK (evenRows (read x19)) xv19) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 65 65 (by decide +kernel)
theorem xt19_2 : block (taylorOK (evenRows (read x19)) xv19) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 130 65 (by decide +kernel)
theorem xt19_3 : block (taylorOK (evenRows (read x19)) xv19) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 195 65 (by decide +kernel)
theorem xt19_4 : block (taylorOK (evenRows (read x19)) xv19) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 260 65 (by decide +kernel)
theorem xt19_5 : block (taylorOK (evenRows (read x19)) xv19) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 325 65 (by decide +kernel)
theorem xt19_6 : block (taylorOK (evenRows (read x19)) xv19) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 390 65 (by decide +kernel)
theorem xt19_7 : block (taylorOK (evenRows (read x19)) xv19) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x19 xv19 455 59 (by decide +kernel)
theorem xt19 : every (taylorOK (evenRows (read x19)) xv19) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt19_0 xt19_1 rfl rfl) xt19_2 rfl rfl) xt19_3 rfl rfl) xt19_4 rfl rfl) xt19_5 rfl rfl) xt19_6 rfl rfl) xt19_7 rfl rfl)
theorem xc19_0 : block (columnOK false false xv19 ws radial19) 0 1 = true := by decide +kernel
theorem xc19_1 : block (columnOK false false xv19 ws radial19) 1 1 = true := by decide +kernel
theorem xc19_2 : block (columnOK false false xv19 ws radial19) 2 1 = true := by decide +kernel
theorem xc19_3 : block (columnOK false false xv19 ws radial19) 3 1 = true := by decide +kernel
theorem xc19_4 : block (columnOK false false xv19 ws radial19) 4 1 = true := by decide +kernel
theorem xc19_5 : block (columnOK false false xv19 ws radial19) 5 1 = true := by decide +kernel
theorem xc19_6 : block (columnOK false false xv19 ws radial19) 6 1 = true := by decide +kernel
theorem xc19_7 : block (columnOK false false xv19 ws radial19) 7 1 = true := by decide +kernel
theorem xc19_8 : block (columnOK false false xv19 ws radial19) 8 1 = true := by decide +kernel
theorem xc19_9 : block (columnOK false false xv19 ws radial19) 9 1 = true := by decide +kernel
theorem xc19_10 : block (columnOK false false xv19 ws radial19) 10 1 = true := by decide +kernel
theorem xc19_11 : block (columnOK false false xv19 ws radial19) 11 1 = true := by decide +kernel
theorem xc19_12 : block (columnOK false false xv19 ws radial19) 12 1 = true := by decide +kernel
theorem xc19_13 : block (columnOK false false xv19 ws radial19) 13 1 = true := by decide +kernel
theorem xc19_14 : block (columnOK false false xv19 ws radial19) 14 1 = true := by decide +kernel
theorem xc19_15 : block (columnOK false false xv19 ws radial19) 15 1 = true := by decide +kernel
theorem xc19_16 : block (columnOK false false xv19 ws radial19) 16 1 = true := by decide +kernel
theorem xc19_17 : block (columnOK false false xv19 ws radial19) 17 1 = true := by decide +kernel
theorem xc19_18 : block (columnOK false false xv19 ws radial19) 18 1 = true := by decide +kernel
theorem xc19_19 : block (columnOK false false xv19 ws radial19) 19 1 = true := by decide +kernel
theorem xc19_20 : block (columnOK false false xv19 ws radial19) 20 1 = true := by decide +kernel
theorem xc19_21 : block (columnOK false false xv19 ws radial19) 21 1 = true := by decide +kernel
theorem xc19_22 : block (columnOK false false xv19 ws radial19) 22 1 = true := by decide +kernel
theorem xc19_23 : block (columnOK false false xv19 ws radial19) 23 1 = true := by decide +kernel
theorem xc19_24 : block (columnOK false false xv19 ws radial19) 24 1 = true := by decide +kernel
theorem xc19_25 : block (columnOK false false xv19 ws radial19) 25 1 = true := by decide +kernel
theorem xc19_26 : block (columnOK false false xv19 ws radial19) 26 1 = true := by decide +kernel
theorem xc19_27 : block (columnOK false false xv19 ws radial19) 27 1 = true := by decide +kernel
theorem xc19_28 : block (columnOK false false xv19 ws radial19) 28 1 = true := by decide +kernel
theorem xc19_29 : block (columnOK false false xv19 ws radial19) 29 1 = true := by decide +kernel
theorem xc19_30 : block (columnOK false false xv19 ws radial19) 30 1 = true := by decide +kernel
theorem xc19_31 : block (columnOK false false xv19 ws radial19) 31 1 = true := by decide +kernel
theorem xc19_32 : block (columnOK false false xv19 ws radial19) 32 1 = true := by decide +kernel
theorem xc19_33 : block (columnOK false false xv19 ws radial19) 33 1 = true := by decide +kernel
theorem xc19_34 : block (columnOK false false xv19 ws radial19) 34 1 = true := by decide +kernel
theorem xc19_35 : block (columnOK false false xv19 ws radial19) 35 1 = true := by decide +kernel
theorem xc19_36 : block (columnOK false false xv19 ws radial19) 36 1 = true := by decide +kernel
theorem xc19_37 : block (columnOK false false xv19 ws radial19) 37 1 = true := by decide +kernel
theorem xc19_38 : block (columnOK false false xv19 ws radial19) 38 1 = true := by decide +kernel
theorem xc19_39 : block (columnOK false false xv19 ws radial19) 39 1 = true := by decide +kernel
theorem xc19_40 : block (columnOK false false xv19 ws radial19) 40 1 = true := by decide +kernel
theorem xc19_41 : block (columnOK false false xv19 ws radial19) 41 1 = true := by decide +kernel
theorem xc19_42 : block (columnOK false false xv19 ws radial19) 42 1 = true := by decide +kernel
theorem xc19_43 : block (columnOK false false xv19 ws radial19) 43 1 = true := by decide +kernel
theorem xc19_44 : block (columnOK false false xv19 ws radial19) 44 1 = true := by decide +kernel
theorem xc19_45 : block (columnOK false false xv19 ws radial19) 45 1 = true := by decide +kernel
theorem xc19_46 : block (columnOK false false xv19 ws radial19) 46 1 = true := by decide +kernel
theorem xc19_47 : block (columnOK false false xv19 ws radial19) 47 1 = true := by decide +kernel
theorem xc19_48 : block (columnOK false false xv19 ws radial19) 48 1 = true := by decide +kernel
theorem xc19_49 : block (columnOK false false xv19 ws radial19) 49 1 = true := by decide +kernel
theorem xc19_50 : block (columnOK false false xv19 ws radial19) 50 1 = true := by decide +kernel
theorem xc19_51 : block (columnOK false false xv19 ws radial19) 51 1 = true := by decide +kernel
theorem xc19_52 : block (columnOK false false xv19 ws radial19) 52 1 = true := by decide +kernel
theorem xc19_53 : block (columnOK false false xv19 ws radial19) 53 1 = true := by decide +kernel
theorem xc19_54 : block (columnOK false false xv19 ws radial19) 54 1 = true := by decide +kernel
theorem xc19_55 : block (columnOK false false xv19 ws radial19) 55 1 = true := by decide +kernel
theorem xc19_56 : block (columnOK false false xv19 ws radial19) 56 1 = true := by decide +kernel
theorem xc19_57 : block (columnOK false false xv19 ws radial19) 57 1 = true := by decide +kernel
theorem xc19_58 : block (columnOK false false xv19 ws radial19) 58 1 = true := by decide +kernel
theorem xc19_59 : block (columnOK false false xv19 ws radial19) 59 1 = true := by decide +kernel
theorem xc19_60 : block (columnOK false false xv19 ws radial19) 60 1 = true := by decide +kernel
theorem xc19 : every (columnOK false false xv19 ws radial19) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc19_0 xc19_1 rfl rfl) xc19_2 rfl rfl) xc19_3 rfl rfl) xc19_4 rfl rfl) xc19_5 rfl rfl) xc19_6 rfl rfl) xc19_7 rfl rfl) xc19_8 rfl rfl) xc19_9 rfl rfl) xc19_10 rfl rfl) xc19_11 rfl rfl) xc19_12 rfl rfl) xc19_13 rfl rfl) xc19_14 rfl rfl) xc19_15 rfl rfl) xc19_16 rfl rfl) xc19_17 rfl rfl) xc19_18 rfl rfl) xc19_19 rfl rfl) xc19_20 rfl rfl) xc19_21 rfl rfl) xc19_22 rfl rfl) xc19_23 rfl rfl) xc19_24 rfl rfl) xc19_25 rfl rfl) xc19_26 rfl rfl) xc19_27 rfl rfl) xc19_28 rfl rfl) xc19_29 rfl rfl) xc19_30 rfl rfl) xc19_31 rfl rfl) xc19_32 rfl rfl) xc19_33 rfl rfl) xc19_34 rfl rfl) xc19_35 rfl rfl) xc19_36 rfl rfl) xc19_37 rfl rfl) xc19_38 rfl rfl) xc19_39 rfl rfl) xc19_40 rfl rfl) xc19_41 rfl rfl) xc19_42 rfl rfl) xc19_43 rfl rfl) xc19_44 rfl rfl) xc19_45 rfl rfl) xc19_46 rfl rfl) xc19_47 rfl rfl) xc19_48 rfl rfl) xc19_49 rfl rfl) xc19_50 rfl rfl) xc19_51 rfl rfl) xc19_52 rfl rfl) xc19_53 rfl rfl) xc19_54 rfl rfl) xc19_55 rfl rfl) xc19_56 rfl rfl) xc19_57 rfl rfl) xc19_58 rfl rfl) xc19_59 rfl rfl) xc19_60 rfl rfl)
theorem xl19 : link 514 false false (evenRows (read x19)) xv19 ws radial19 = true :=
  linkFull xt19 xc19 (by decide +kernel)
