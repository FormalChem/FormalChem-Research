import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x70 : Data := xTaylor 70
theorem xr70_0 : block (radChecks 70 x70) 0 80 = true := radBlock_to_block 70 x70 0 80 (by decide +kernel)
theorem xr70_1 : block (radChecks 70 x70) 80 80 = true := radBlock_to_block 70 x70 80 80 (by decide +kernel)
theorem xr70_2 : block (radChecks 70 x70) 160 80 = true := radBlock_to_block 70 x70 160 80 (by decide +kernel)
theorem xr70_3 : block (radChecks 70 x70) 240 80 = true := radBlock_to_block 70 x70 240 80 (by decide +kernel)
theorem xr70_4 : block (radChecks 70 x70) 320 80 = true := radBlock_to_block 70 x70 320 80 (by decide +kernel)
theorem xr70_5 : block (radChecks 70 x70) 400 80 = true := radBlock_to_block 70 x70 400 80 (by decide +kernel)
theorem xr70_6 : block (radChecks 70 x70) 480 80 = true := radBlock_to_block 70 x70 480 80 (by decide +kernel)
theorem xr70_7 : block (radChecks 70 x70) 560 80 = true := radBlock_to_block 70 x70 560 80 (by decide +kernel)
theorem xr70_8 : block (radChecks 70 x70) 640 80 = true := radBlock_to_block 70 x70 640 80 (by decide +kernel)
theorem xr70_9 : block (radChecks 70 x70) 720 80 = true := radBlock_to_block 70 x70 720 80 (by decide +kernel)
theorem xr70_10 : block (radChecks 70 x70) 800 80 = true := radBlock_to_block 70 x70 800 80 (by decide +kernel)
theorem xr70_11 : block (radChecks 70 x70) 880 80 = true := radBlock_to_block 70 x70 880 80 (by decide +kernel)
theorem xr70_12 : block (radChecks 70 x70) 960 65 = true := radBlock_to_block 70 x70 960 65 (by decide +kernel)
theorem xr70 : radialOK (xcell 70) (read x70) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr70_0 xr70_1 rfl rfl) xr70_2 rfl rfl) xr70_3 rfl rfl) xr70_4 rfl rfl) xr70_5 rfl rfl) xr70_6 rfl rfl) xr70_7 rfl rfl) xr70_8 rfl rfl) xr70_9 rfl rfl) xr70_10 rfl rfl) xr70_11 rfl rfl) xr70_12 rfl rfl) (by decide +kernel)

def xv70 : PackedRows := xPacked 70
theorem xt70_0 : block (taylorOK (evenRows (read x70)) xv70) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 0 65 (by decide +kernel)
theorem xt70_1 : block (taylorOK (evenRows (read x70)) xv70) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 65 65 (by decide +kernel)
theorem xt70_2 : block (taylorOK (evenRows (read x70)) xv70) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 130 65 (by decide +kernel)
theorem xt70_3 : block (taylorOK (evenRows (read x70)) xv70) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 195 65 (by decide +kernel)
theorem xt70_4 : block (taylorOK (evenRows (read x70)) xv70) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 260 65 (by decide +kernel)
theorem xt70_5 : block (taylorOK (evenRows (read x70)) xv70) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 325 65 (by decide +kernel)
theorem xt70_6 : block (taylorOK (evenRows (read x70)) xv70) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 390 65 (by decide +kernel)
theorem xt70_7 : block (taylorOK (evenRows (read x70)) xv70) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x70 xv70 455 59 (by decide +kernel)
theorem xt70 : every (taylorOK (evenRows (read x70)) xv70) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt70_0 xt70_1 rfl rfl) xt70_2 rfl rfl) xt70_3 rfl rfl) xt70_4 rfl rfl) xt70_5 rfl rfl) xt70_6 rfl rfl) xt70_7 rfl rfl)
theorem xc70_0 : block (columnOK false false xv70 ws radial70) 0 1 = true := by decide +kernel
theorem xc70_1 : block (columnOK false false xv70 ws radial70) 1 1 = true := by decide +kernel
theorem xc70_2 : block (columnOK false false xv70 ws radial70) 2 1 = true := by decide +kernel
theorem xc70_3 : block (columnOK false false xv70 ws radial70) 3 1 = true := by decide +kernel
theorem xc70_4 : block (columnOK false false xv70 ws radial70) 4 1 = true := by decide +kernel
theorem xc70_5 : block (columnOK false false xv70 ws radial70) 5 1 = true := by decide +kernel
theorem xc70_6 : block (columnOK false false xv70 ws radial70) 6 1 = true := by decide +kernel
theorem xc70_7 : block (columnOK false false xv70 ws radial70) 7 1 = true := by decide +kernel
theorem xc70_8 : block (columnOK false false xv70 ws radial70) 8 1 = true := by decide +kernel
theorem xc70_9 : block (columnOK false false xv70 ws radial70) 9 1 = true := by decide +kernel
theorem xc70_10 : block (columnOK false false xv70 ws radial70) 10 1 = true := by decide +kernel
theorem xc70_11 : block (columnOK false false xv70 ws radial70) 11 1 = true := by decide +kernel
theorem xc70_12 : block (columnOK false false xv70 ws radial70) 12 1 = true := by decide +kernel
theorem xc70_13 : block (columnOK false false xv70 ws radial70) 13 1 = true := by decide +kernel
theorem xc70_14 : block (columnOK false false xv70 ws radial70) 14 1 = true := by decide +kernel
theorem xc70_15 : block (columnOK false false xv70 ws radial70) 15 1 = true := by decide +kernel
theorem xc70_16 : block (columnOK false false xv70 ws radial70) 16 1 = true := by decide +kernel
theorem xc70_17 : block (columnOK false false xv70 ws radial70) 17 1 = true := by decide +kernel
theorem xc70_18 : block (columnOK false false xv70 ws radial70) 18 1 = true := by decide +kernel
theorem xc70_19 : block (columnOK false false xv70 ws radial70) 19 1 = true := by decide +kernel
theorem xc70_20 : block (columnOK false false xv70 ws radial70) 20 1 = true := by decide +kernel
theorem xc70_21 : block (columnOK false false xv70 ws radial70) 21 1 = true := by decide +kernel
theorem xc70_22 : block (columnOK false false xv70 ws radial70) 22 1 = true := by decide +kernel
theorem xc70_23 : block (columnOK false false xv70 ws radial70) 23 1 = true := by decide +kernel
theorem xc70_24 : block (columnOK false false xv70 ws radial70) 24 1 = true := by decide +kernel
theorem xc70_25 : block (columnOK false false xv70 ws radial70) 25 1 = true := by decide +kernel
theorem xc70_26 : block (columnOK false false xv70 ws radial70) 26 1 = true := by decide +kernel
theorem xc70_27 : block (columnOK false false xv70 ws radial70) 27 1 = true := by decide +kernel
theorem xc70_28 : block (columnOK false false xv70 ws radial70) 28 1 = true := by decide +kernel
theorem xc70_29 : block (columnOK false false xv70 ws radial70) 29 1 = true := by decide +kernel
theorem xc70_30 : block (columnOK false false xv70 ws radial70) 30 1 = true := by decide +kernel
theorem xc70_31 : block (columnOK false false xv70 ws radial70) 31 1 = true := by decide +kernel
theorem xc70_32 : block (columnOK false false xv70 ws radial70) 32 1 = true := by decide +kernel
theorem xc70_33 : block (columnOK false false xv70 ws radial70) 33 1 = true := by decide +kernel
theorem xc70_34 : block (columnOK false false xv70 ws radial70) 34 1 = true := by decide +kernel
theorem xc70_35 : block (columnOK false false xv70 ws radial70) 35 1 = true := by decide +kernel
theorem xc70_36 : block (columnOK false false xv70 ws radial70) 36 1 = true := by decide +kernel
theorem xc70_37 : block (columnOK false false xv70 ws radial70) 37 1 = true := by decide +kernel
theorem xc70_38 : block (columnOK false false xv70 ws radial70) 38 1 = true := by decide +kernel
theorem xc70_39 : block (columnOK false false xv70 ws radial70) 39 1 = true := by decide +kernel
theorem xc70_40 : block (columnOK false false xv70 ws radial70) 40 1 = true := by decide +kernel
theorem xc70_41 : block (columnOK false false xv70 ws radial70) 41 1 = true := by decide +kernel
theorem xc70_42 : block (columnOK false false xv70 ws radial70) 42 1 = true := by decide +kernel
theorem xc70_43 : block (columnOK false false xv70 ws radial70) 43 1 = true := by decide +kernel
theorem xc70_44 : block (columnOK false false xv70 ws radial70) 44 1 = true := by decide +kernel
theorem xc70_45 : block (columnOK false false xv70 ws radial70) 45 1 = true := by decide +kernel
theorem xc70_46 : block (columnOK false false xv70 ws radial70) 46 1 = true := by decide +kernel
theorem xc70_47 : block (columnOK false false xv70 ws radial70) 47 1 = true := by decide +kernel
theorem xc70_48 : block (columnOK false false xv70 ws radial70) 48 1 = true := by decide +kernel
theorem xc70_49 : block (columnOK false false xv70 ws radial70) 49 1 = true := by decide +kernel
theorem xc70_50 : block (columnOK false false xv70 ws radial70) 50 1 = true := by decide +kernel
theorem xc70_51 : block (columnOK false false xv70 ws radial70) 51 1 = true := by decide +kernel
theorem xc70_52 : block (columnOK false false xv70 ws radial70) 52 1 = true := by decide +kernel
theorem xc70_53 : block (columnOK false false xv70 ws radial70) 53 1 = true := by decide +kernel
theorem xc70_54 : block (columnOK false false xv70 ws radial70) 54 1 = true := by decide +kernel
theorem xc70_55 : block (columnOK false false xv70 ws radial70) 55 1 = true := by decide +kernel
theorem xc70_56 : block (columnOK false false xv70 ws radial70) 56 1 = true := by decide +kernel
theorem xc70_57 : block (columnOK false false xv70 ws radial70) 57 1 = true := by decide +kernel
theorem xc70_58 : block (columnOK false false xv70 ws radial70) 58 1 = true := by decide +kernel
theorem xc70_59 : block (columnOK false false xv70 ws radial70) 59 1 = true := by decide +kernel
theorem xc70_60 : block (columnOK false false xv70 ws radial70) 60 1 = true := by decide +kernel
theorem xc70 : every (columnOK false false xv70 ws radial70) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc70_0 xc70_1 rfl rfl) xc70_2 rfl rfl) xc70_3 rfl rfl) xc70_4 rfl rfl) xc70_5 rfl rfl) xc70_6 rfl rfl) xc70_7 rfl rfl) xc70_8 rfl rfl) xc70_9 rfl rfl) xc70_10 rfl rfl) xc70_11 rfl rfl) xc70_12 rfl rfl) xc70_13 rfl rfl) xc70_14 rfl rfl) xc70_15 rfl rfl) xc70_16 rfl rfl) xc70_17 rfl rfl) xc70_18 rfl rfl) xc70_19 rfl rfl) xc70_20 rfl rfl) xc70_21 rfl rfl) xc70_22 rfl rfl) xc70_23 rfl rfl) xc70_24 rfl rfl) xc70_25 rfl rfl) xc70_26 rfl rfl) xc70_27 rfl rfl) xc70_28 rfl rfl) xc70_29 rfl rfl) xc70_30 rfl rfl) xc70_31 rfl rfl) xc70_32 rfl rfl) xc70_33 rfl rfl) xc70_34 rfl rfl) xc70_35 rfl rfl) xc70_36 rfl rfl) xc70_37 rfl rfl) xc70_38 rfl rfl) xc70_39 rfl rfl) xc70_40 rfl rfl) xc70_41 rfl rfl) xc70_42 rfl rfl) xc70_43 rfl rfl) xc70_44 rfl rfl) xc70_45 rfl rfl) xc70_46 rfl rfl) xc70_47 rfl rfl) xc70_48 rfl rfl) xc70_49 rfl rfl) xc70_50 rfl rfl) xc70_51 rfl rfl) xc70_52 rfl rfl) xc70_53 rfl rfl) xc70_54 rfl rfl) xc70_55 rfl rfl) xc70_56 rfl rfl) xc70_57 rfl rfl) xc70_58 rfl rfl) xc70_59 rfl rfl) xc70_60 rfl rfl)
theorem xl70 : link 514 false false (evenRows (read x70)) xv70 ws radial70 = true :=
  linkFull xt70 xc70 (by decide +kernel)
