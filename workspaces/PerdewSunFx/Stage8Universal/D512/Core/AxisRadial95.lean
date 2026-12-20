import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x95 : Data := xTaylor 95
theorem xr95_0 : block (radChecks 95 x95) 0 80 = true := radBlock_to_block 95 x95 0 80 (by decide +kernel)
theorem xr95_1 : block (radChecks 95 x95) 80 80 = true := radBlock_to_block 95 x95 80 80 (by decide +kernel)
theorem xr95_2 : block (radChecks 95 x95) 160 80 = true := radBlock_to_block 95 x95 160 80 (by decide +kernel)
theorem xr95_3 : block (radChecks 95 x95) 240 80 = true := radBlock_to_block 95 x95 240 80 (by decide +kernel)
theorem xr95_4 : block (radChecks 95 x95) 320 80 = true := radBlock_to_block 95 x95 320 80 (by decide +kernel)
theorem xr95_5 : block (radChecks 95 x95) 400 80 = true := radBlock_to_block 95 x95 400 80 (by decide +kernel)
theorem xr95_6 : block (radChecks 95 x95) 480 80 = true := radBlock_to_block 95 x95 480 80 (by decide +kernel)
theorem xr95_7 : block (radChecks 95 x95) 560 80 = true := radBlock_to_block 95 x95 560 80 (by decide +kernel)
theorem xr95_8 : block (radChecks 95 x95) 640 80 = true := radBlock_to_block 95 x95 640 80 (by decide +kernel)
theorem xr95_9 : block (radChecks 95 x95) 720 80 = true := radBlock_to_block 95 x95 720 80 (by decide +kernel)
theorem xr95_10 : block (radChecks 95 x95) 800 80 = true := radBlock_to_block 95 x95 800 80 (by decide +kernel)
theorem xr95_11 : block (radChecks 95 x95) 880 80 = true := radBlock_to_block 95 x95 880 80 (by decide +kernel)
theorem xr95_12 : block (radChecks 95 x95) 960 65 = true := radBlock_to_block 95 x95 960 65 (by decide +kernel)
theorem xr95 : radialOK (xcell 95) (read x95) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr95_0 xr95_1 rfl rfl) xr95_2 rfl rfl) xr95_3 rfl rfl) xr95_4 rfl rfl) xr95_5 rfl rfl) xr95_6 rfl rfl) xr95_7 rfl rfl) xr95_8 rfl rfl) xr95_9 rfl rfl) xr95_10 rfl rfl) xr95_11 rfl rfl) xr95_12 rfl rfl) (by decide +kernel)

def xv95 : PackedRows := xPacked 95
theorem xt95_0 : block (taylorOK (evenRows (read x95)) xv95) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 0 65 (by decide +kernel)
theorem xt95_1 : block (taylorOK (evenRows (read x95)) xv95) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 65 65 (by decide +kernel)
theorem xt95_2 : block (taylorOK (evenRows (read x95)) xv95) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 130 65 (by decide +kernel)
theorem xt95_3 : block (taylorOK (evenRows (read x95)) xv95) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 195 65 (by decide +kernel)
theorem xt95_4 : block (taylorOK (evenRows (read x95)) xv95) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 260 65 (by decide +kernel)
theorem xt95_5 : block (taylorOK (evenRows (read x95)) xv95) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 325 65 (by decide +kernel)
theorem xt95_6 : block (taylorOK (evenRows (read x95)) xv95) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 390 65 (by decide +kernel)
theorem xt95_7 : block (taylorOK (evenRows (read x95)) xv95) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x95 xv95 455 59 (by decide +kernel)
theorem xt95 : every (taylorOK (evenRows (read x95)) xv95) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt95_0 xt95_1 rfl rfl) xt95_2 rfl rfl) xt95_3 rfl rfl) xt95_4 rfl rfl) xt95_5 rfl rfl) xt95_6 rfl rfl) xt95_7 rfl rfl)
theorem xc95_0 : block (columnOK false false xv95 ws radial95) 0 1 = true := by decide +kernel
theorem xc95_1 : block (columnOK false false xv95 ws radial95) 1 1 = true := by decide +kernel
theorem xc95_2 : block (columnOK false false xv95 ws radial95) 2 1 = true := by decide +kernel
theorem xc95_3 : block (columnOK false false xv95 ws radial95) 3 1 = true := by decide +kernel
theorem xc95_4 : block (columnOK false false xv95 ws radial95) 4 1 = true := by decide +kernel
theorem xc95_5 : block (columnOK false false xv95 ws radial95) 5 1 = true := by decide +kernel
theorem xc95_6 : block (columnOK false false xv95 ws radial95) 6 1 = true := by decide +kernel
theorem xc95_7 : block (columnOK false false xv95 ws radial95) 7 1 = true := by decide +kernel
theorem xc95_8 : block (columnOK false false xv95 ws radial95) 8 1 = true := by decide +kernel
theorem xc95_9 : block (columnOK false false xv95 ws radial95) 9 1 = true := by decide +kernel
theorem xc95_10 : block (columnOK false false xv95 ws radial95) 10 1 = true := by decide +kernel
theorem xc95_11 : block (columnOK false false xv95 ws radial95) 11 1 = true := by decide +kernel
theorem xc95_12 : block (columnOK false false xv95 ws radial95) 12 1 = true := by decide +kernel
theorem xc95_13 : block (columnOK false false xv95 ws radial95) 13 1 = true := by decide +kernel
theorem xc95_14 : block (columnOK false false xv95 ws radial95) 14 1 = true := by decide +kernel
theorem xc95_15 : block (columnOK false false xv95 ws radial95) 15 1 = true := by decide +kernel
theorem xc95_16 : block (columnOK false false xv95 ws radial95) 16 1 = true := by decide +kernel
theorem xc95_17 : block (columnOK false false xv95 ws radial95) 17 1 = true := by decide +kernel
theorem xc95_18 : block (columnOK false false xv95 ws radial95) 18 1 = true := by decide +kernel
theorem xc95_19 : block (columnOK false false xv95 ws radial95) 19 1 = true := by decide +kernel
theorem xc95_20 : block (columnOK false false xv95 ws radial95) 20 1 = true := by decide +kernel
theorem xc95_21 : block (columnOK false false xv95 ws radial95) 21 1 = true := by decide +kernel
theorem xc95_22 : block (columnOK false false xv95 ws radial95) 22 1 = true := by decide +kernel
theorem xc95_23 : block (columnOK false false xv95 ws radial95) 23 1 = true := by decide +kernel
theorem xc95_24 : block (columnOK false false xv95 ws radial95) 24 1 = true := by decide +kernel
theorem xc95_25 : block (columnOK false false xv95 ws radial95) 25 1 = true := by decide +kernel
theorem xc95_26 : block (columnOK false false xv95 ws radial95) 26 1 = true := by decide +kernel
theorem xc95_27 : block (columnOK false false xv95 ws radial95) 27 1 = true := by decide +kernel
theorem xc95_28 : block (columnOK false false xv95 ws radial95) 28 1 = true := by decide +kernel
theorem xc95_29 : block (columnOK false false xv95 ws radial95) 29 1 = true := by decide +kernel
theorem xc95_30 : block (columnOK false false xv95 ws radial95) 30 1 = true := by decide +kernel
theorem xc95_31 : block (columnOK false false xv95 ws radial95) 31 1 = true := by decide +kernel
theorem xc95_32 : block (columnOK false false xv95 ws radial95) 32 1 = true := by decide +kernel
theorem xc95_33 : block (columnOK false false xv95 ws radial95) 33 1 = true := by decide +kernel
theorem xc95_34 : block (columnOK false false xv95 ws radial95) 34 1 = true := by decide +kernel
theorem xc95_35 : block (columnOK false false xv95 ws radial95) 35 1 = true := by decide +kernel
theorem xc95_36 : block (columnOK false false xv95 ws radial95) 36 1 = true := by decide +kernel
theorem xc95_37 : block (columnOK false false xv95 ws radial95) 37 1 = true := by decide +kernel
theorem xc95_38 : block (columnOK false false xv95 ws radial95) 38 1 = true := by decide +kernel
theorem xc95_39 : block (columnOK false false xv95 ws radial95) 39 1 = true := by decide +kernel
theorem xc95_40 : block (columnOK false false xv95 ws radial95) 40 1 = true := by decide +kernel
theorem xc95_41 : block (columnOK false false xv95 ws radial95) 41 1 = true := by decide +kernel
theorem xc95_42 : block (columnOK false false xv95 ws radial95) 42 1 = true := by decide +kernel
theorem xc95_43 : block (columnOK false false xv95 ws radial95) 43 1 = true := by decide +kernel
theorem xc95_44 : block (columnOK false false xv95 ws radial95) 44 1 = true := by decide +kernel
theorem xc95_45 : block (columnOK false false xv95 ws radial95) 45 1 = true := by decide +kernel
theorem xc95_46 : block (columnOK false false xv95 ws radial95) 46 1 = true := by decide +kernel
theorem xc95_47 : block (columnOK false false xv95 ws radial95) 47 1 = true := by decide +kernel
theorem xc95_48 : block (columnOK false false xv95 ws radial95) 48 1 = true := by decide +kernel
theorem xc95_49 : block (columnOK false false xv95 ws radial95) 49 1 = true := by decide +kernel
theorem xc95_50 : block (columnOK false false xv95 ws radial95) 50 1 = true := by decide +kernel
theorem xc95_51 : block (columnOK false false xv95 ws radial95) 51 1 = true := by decide +kernel
theorem xc95_52 : block (columnOK false false xv95 ws radial95) 52 1 = true := by decide +kernel
theorem xc95_53 : block (columnOK false false xv95 ws radial95) 53 1 = true := by decide +kernel
theorem xc95_54 : block (columnOK false false xv95 ws radial95) 54 1 = true := by decide +kernel
theorem xc95_55 : block (columnOK false false xv95 ws radial95) 55 1 = true := by decide +kernel
theorem xc95_56 : block (columnOK false false xv95 ws radial95) 56 1 = true := by decide +kernel
theorem xc95_57 : block (columnOK false false xv95 ws radial95) 57 1 = true := by decide +kernel
theorem xc95_58 : block (columnOK false false xv95 ws radial95) 58 1 = true := by decide +kernel
theorem xc95_59 : block (columnOK false false xv95 ws radial95) 59 1 = true := by decide +kernel
theorem xc95_60 : block (columnOK false false xv95 ws radial95) 60 1 = true := by decide +kernel
theorem xc95 : every (columnOK false false xv95 ws radial95) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc95_0 xc95_1 rfl rfl) xc95_2 rfl rfl) xc95_3 rfl rfl) xc95_4 rfl rfl) xc95_5 rfl rfl) xc95_6 rfl rfl) xc95_7 rfl rfl) xc95_8 rfl rfl) xc95_9 rfl rfl) xc95_10 rfl rfl) xc95_11 rfl rfl) xc95_12 rfl rfl) xc95_13 rfl rfl) xc95_14 rfl rfl) xc95_15 rfl rfl) xc95_16 rfl rfl) xc95_17 rfl rfl) xc95_18 rfl rfl) xc95_19 rfl rfl) xc95_20 rfl rfl) xc95_21 rfl rfl) xc95_22 rfl rfl) xc95_23 rfl rfl) xc95_24 rfl rfl) xc95_25 rfl rfl) xc95_26 rfl rfl) xc95_27 rfl rfl) xc95_28 rfl rfl) xc95_29 rfl rfl) xc95_30 rfl rfl) xc95_31 rfl rfl) xc95_32 rfl rfl) xc95_33 rfl rfl) xc95_34 rfl rfl) xc95_35 rfl rfl) xc95_36 rfl rfl) xc95_37 rfl rfl) xc95_38 rfl rfl) xc95_39 rfl rfl) xc95_40 rfl rfl) xc95_41 rfl rfl) xc95_42 rfl rfl) xc95_43 rfl rfl) xc95_44 rfl rfl) xc95_45 rfl rfl) xc95_46 rfl rfl) xc95_47 rfl rfl) xc95_48 rfl rfl) xc95_49 rfl rfl) xc95_50 rfl rfl) xc95_51 rfl rfl) xc95_52 rfl rfl) xc95_53 rfl rfl) xc95_54 rfl rfl) xc95_55 rfl rfl) xc95_56 rfl rfl) xc95_57 rfl rfl) xc95_58 rfl rfl) xc95_59 rfl rfl) xc95_60 rfl rfl)
theorem xl95 : link 514 false false (evenRows (read x95)) xv95 ws radial95 = true :=
  linkFull xt95 xc95 (by decide +kernel)
