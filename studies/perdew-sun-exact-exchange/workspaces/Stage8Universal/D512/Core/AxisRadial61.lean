import Stage8Universal.D512.Core.AxesD512_29
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x61 : Data := xTaylor 61
theorem xr61_0 : block (radChecks 61 x61) 0 80 = true := radBlock_to_block 61 x61 0 80 (by decide +kernel)
theorem xr61_1 : block (radChecks 61 x61) 80 80 = true := radBlock_to_block 61 x61 80 80 (by decide +kernel)
theorem xr61_2 : block (radChecks 61 x61) 160 80 = true := radBlock_to_block 61 x61 160 80 (by decide +kernel)
theorem xr61_3 : block (radChecks 61 x61) 240 80 = true := radBlock_to_block 61 x61 240 80 (by decide +kernel)
theorem xr61_4 : block (radChecks 61 x61) 320 80 = true := radBlock_to_block 61 x61 320 80 (by decide +kernel)
theorem xr61_5 : block (radChecks 61 x61) 400 80 = true := radBlock_to_block 61 x61 400 80 (by decide +kernel)
theorem xr61_6 : block (radChecks 61 x61) 480 80 = true := radBlock_to_block 61 x61 480 80 (by decide +kernel)
theorem xr61_7 : block (radChecks 61 x61) 560 80 = true := radBlock_to_block 61 x61 560 80 (by decide +kernel)
theorem xr61_8 : block (radChecks 61 x61) 640 80 = true := radBlock_to_block 61 x61 640 80 (by decide +kernel)
theorem xr61_9 : block (radChecks 61 x61) 720 80 = true := radBlock_to_block 61 x61 720 80 (by decide +kernel)
theorem xr61_10 : block (radChecks 61 x61) 800 80 = true := radBlock_to_block 61 x61 800 80 (by decide +kernel)
theorem xr61_11 : block (radChecks 61 x61) 880 80 = true := radBlock_to_block 61 x61 880 80 (by decide +kernel)
theorem xr61_12 : block (radChecks 61 x61) 960 65 = true := radBlock_to_block 61 x61 960 65 (by decide +kernel)
theorem xr61 : radialOK (xcell 61) (read x61) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr61_0 xr61_1 rfl rfl) xr61_2 rfl rfl) xr61_3 rfl rfl) xr61_4 rfl rfl) xr61_5 rfl rfl) xr61_6 rfl rfl) xr61_7 rfl rfl) xr61_8 rfl rfl) xr61_9 rfl rfl) xr61_10 rfl rfl) xr61_11 rfl rfl) xr61_12 rfl rfl) (by decide +kernel)

def xv61 : PackedRows := xPacked 61
theorem xt61_0 : block (taylorOK (evenRows (read x61)) xv61) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 0 65 (by decide +kernel)
theorem xt61_1 : block (taylorOK (evenRows (read x61)) xv61) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 65 65 (by decide +kernel)
theorem xt61_2 : block (taylorOK (evenRows (read x61)) xv61) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 130 65 (by decide +kernel)
theorem xt61_3 : block (taylorOK (evenRows (read x61)) xv61) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 195 65 (by decide +kernel)
theorem xt61_4 : block (taylorOK (evenRows (read x61)) xv61) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 260 65 (by decide +kernel)
theorem xt61_5 : block (taylorOK (evenRows (read x61)) xv61) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 325 65 (by decide +kernel)
theorem xt61_6 : block (taylorOK (evenRows (read x61)) xv61) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 390 65 (by decide +kernel)
theorem xt61_7 : block (taylorOK (evenRows (read x61)) xv61) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x61 xv61 455 59 (by decide +kernel)
theorem xt61 : every (taylorOK (evenRows (read x61)) xv61) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt61_0 xt61_1 rfl rfl) xt61_2 rfl rfl) xt61_3 rfl rfl) xt61_4 rfl rfl) xt61_5 rfl rfl) xt61_6 rfl rfl) xt61_7 rfl rfl)
theorem xc61_0 : block (columnOK false false xv61 ws radial61) 0 1 = true := by decide +kernel
theorem xc61_1 : block (columnOK false false xv61 ws radial61) 1 1 = true := by decide +kernel
theorem xc61_2 : block (columnOK false false xv61 ws radial61) 2 1 = true := by decide +kernel
theorem xc61_3 : block (columnOK false false xv61 ws radial61) 3 1 = true := by decide +kernel
theorem xc61_4 : block (columnOK false false xv61 ws radial61) 4 1 = true := by decide +kernel
theorem xc61_5 : block (columnOK false false xv61 ws radial61) 5 1 = true := by decide +kernel
theorem xc61_6 : block (columnOK false false xv61 ws radial61) 6 1 = true := by decide +kernel
theorem xc61_7 : block (columnOK false false xv61 ws radial61) 7 1 = true := by decide +kernel
theorem xc61_8 : block (columnOK false false xv61 ws radial61) 8 1 = true := by decide +kernel
theorem xc61_9 : block (columnOK false false xv61 ws radial61) 9 1 = true := by decide +kernel
theorem xc61_10 : block (columnOK false false xv61 ws radial61) 10 1 = true := by decide +kernel
theorem xc61_11 : block (columnOK false false xv61 ws radial61) 11 1 = true := by decide +kernel
theorem xc61_12 : block (columnOK false false xv61 ws radial61) 12 1 = true := by decide +kernel
theorem xc61_13 : block (columnOK false false xv61 ws radial61) 13 1 = true := by decide +kernel
theorem xc61_14 : block (columnOK false false xv61 ws radial61) 14 1 = true := by decide +kernel
theorem xc61_15 : block (columnOK false false xv61 ws radial61) 15 1 = true := by decide +kernel
theorem xc61_16 : block (columnOK false false xv61 ws radial61) 16 1 = true := by decide +kernel
theorem xc61_17 : block (columnOK false false xv61 ws radial61) 17 1 = true := by decide +kernel
theorem xc61_18 : block (columnOK false false xv61 ws radial61) 18 1 = true := by decide +kernel
theorem xc61_19 : block (columnOK false false xv61 ws radial61) 19 1 = true := by decide +kernel
theorem xc61_20 : block (columnOK false false xv61 ws radial61) 20 1 = true := by decide +kernel
theorem xc61_21 : block (columnOK false false xv61 ws radial61) 21 1 = true := by decide +kernel
theorem xc61_22 : block (columnOK false false xv61 ws radial61) 22 1 = true := by decide +kernel
theorem xc61_23 : block (columnOK false false xv61 ws radial61) 23 1 = true := by decide +kernel
theorem xc61_24 : block (columnOK false false xv61 ws radial61) 24 1 = true := by decide +kernel
theorem xc61_25 : block (columnOK false false xv61 ws radial61) 25 1 = true := by decide +kernel
theorem xc61_26 : block (columnOK false false xv61 ws radial61) 26 1 = true := by decide +kernel
theorem xc61_27 : block (columnOK false false xv61 ws radial61) 27 1 = true := by decide +kernel
theorem xc61_28 : block (columnOK false false xv61 ws radial61) 28 1 = true := by decide +kernel
theorem xc61_29 : block (columnOK false false xv61 ws radial61) 29 1 = true := by decide +kernel
theorem xc61_30 : block (columnOK false false xv61 ws radial61) 30 1 = true := by decide +kernel
theorem xc61_31 : block (columnOK false false xv61 ws radial61) 31 1 = true := by decide +kernel
theorem xc61_32 : block (columnOK false false xv61 ws radial61) 32 1 = true := by decide +kernel
theorem xc61_33 : block (columnOK false false xv61 ws radial61) 33 1 = true := by decide +kernel
theorem xc61_34 : block (columnOK false false xv61 ws radial61) 34 1 = true := by decide +kernel
theorem xc61_35 : block (columnOK false false xv61 ws radial61) 35 1 = true := by decide +kernel
theorem xc61_36 : block (columnOK false false xv61 ws radial61) 36 1 = true := by decide +kernel
theorem xc61_37 : block (columnOK false false xv61 ws radial61) 37 1 = true := by decide +kernel
theorem xc61_38 : block (columnOK false false xv61 ws radial61) 38 1 = true := by decide +kernel
theorem xc61_39 : block (columnOK false false xv61 ws radial61) 39 1 = true := by decide +kernel
theorem xc61_40 : block (columnOK false false xv61 ws radial61) 40 1 = true := by decide +kernel
theorem xc61_41 : block (columnOK false false xv61 ws radial61) 41 1 = true := by decide +kernel
theorem xc61_42 : block (columnOK false false xv61 ws radial61) 42 1 = true := by decide +kernel
theorem xc61_43 : block (columnOK false false xv61 ws radial61) 43 1 = true := by decide +kernel
theorem xc61_44 : block (columnOK false false xv61 ws radial61) 44 1 = true := by decide +kernel
theorem xc61_45 : block (columnOK false false xv61 ws radial61) 45 1 = true := by decide +kernel
theorem xc61_46 : block (columnOK false false xv61 ws radial61) 46 1 = true := by decide +kernel
theorem xc61_47 : block (columnOK false false xv61 ws radial61) 47 1 = true := by decide +kernel
theorem xc61_48 : block (columnOK false false xv61 ws radial61) 48 1 = true := by decide +kernel
theorem xc61_49 : block (columnOK false false xv61 ws radial61) 49 1 = true := by decide +kernel
theorem xc61_50 : block (columnOK false false xv61 ws radial61) 50 1 = true := by decide +kernel
theorem xc61_51 : block (columnOK false false xv61 ws radial61) 51 1 = true := by decide +kernel
theorem xc61_52 : block (columnOK false false xv61 ws radial61) 52 1 = true := by decide +kernel
theorem xc61_53 : block (columnOK false false xv61 ws radial61) 53 1 = true := by decide +kernel
theorem xc61_54 : block (columnOK false false xv61 ws radial61) 54 1 = true := by decide +kernel
theorem xc61_55 : block (columnOK false false xv61 ws radial61) 55 1 = true := by decide +kernel
theorem xc61_56 : block (columnOK false false xv61 ws radial61) 56 1 = true := by decide +kernel
theorem xc61_57 : block (columnOK false false xv61 ws radial61) 57 1 = true := by decide +kernel
theorem xc61_58 : block (columnOK false false xv61 ws radial61) 58 1 = true := by decide +kernel
theorem xc61_59 : block (columnOK false false xv61 ws radial61) 59 1 = true := by decide +kernel
theorem xc61_60 : block (columnOK false false xv61 ws radial61) 60 1 = true := by decide +kernel
theorem xc61 : every (columnOK false false xv61 ws radial61) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc61_0 xc61_1 rfl rfl) xc61_2 rfl rfl) xc61_3 rfl rfl) xc61_4 rfl rfl) xc61_5 rfl rfl) xc61_6 rfl rfl) xc61_7 rfl rfl) xc61_8 rfl rfl) xc61_9 rfl rfl) xc61_10 rfl rfl) xc61_11 rfl rfl) xc61_12 rfl rfl) xc61_13 rfl rfl) xc61_14 rfl rfl) xc61_15 rfl rfl) xc61_16 rfl rfl) xc61_17 rfl rfl) xc61_18 rfl rfl) xc61_19 rfl rfl) xc61_20 rfl rfl) xc61_21 rfl rfl) xc61_22 rfl rfl) xc61_23 rfl rfl) xc61_24 rfl rfl) xc61_25 rfl rfl) xc61_26 rfl rfl) xc61_27 rfl rfl) xc61_28 rfl rfl) xc61_29 rfl rfl) xc61_30 rfl rfl) xc61_31 rfl rfl) xc61_32 rfl rfl) xc61_33 rfl rfl) xc61_34 rfl rfl) xc61_35 rfl rfl) xc61_36 rfl rfl) xc61_37 rfl rfl) xc61_38 rfl rfl) xc61_39 rfl rfl) xc61_40 rfl rfl) xc61_41 rfl rfl) xc61_42 rfl rfl) xc61_43 rfl rfl) xc61_44 rfl rfl) xc61_45 rfl rfl) xc61_46 rfl rfl) xc61_47 rfl rfl) xc61_48 rfl rfl) xc61_49 rfl rfl) xc61_50 rfl rfl) xc61_51 rfl rfl) xc61_52 rfl rfl) xc61_53 rfl rfl) xc61_54 rfl rfl) xc61_55 rfl rfl) xc61_56 rfl rfl) xc61_57 rfl rfl) xc61_58 rfl rfl) xc61_59 rfl rfl) xc61_60 rfl rfl)
theorem xl61 : link 514 false false (evenRows (read x61)) xv61 ws radial61 = true :=
  linkFull xt61 xc61 (by decide +kernel)
