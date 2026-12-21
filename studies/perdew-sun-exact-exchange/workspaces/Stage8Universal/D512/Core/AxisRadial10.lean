import Stage8Universal.D512.Core.AxesD512_10
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x10 : Data := xTaylor 10
theorem xr10_0 : block (radChecks 10 x10) 0 80 = true := radBlock_to_block 10 x10 0 80 (by decide +kernel)
theorem xr10_1 : block (radChecks 10 x10) 80 80 = true := radBlock_to_block 10 x10 80 80 (by decide +kernel)
theorem xr10_2 : block (radChecks 10 x10) 160 80 = true := radBlock_to_block 10 x10 160 80 (by decide +kernel)
theorem xr10_3 : block (radChecks 10 x10) 240 80 = true := radBlock_to_block 10 x10 240 80 (by decide +kernel)
theorem xr10_4 : block (radChecks 10 x10) 320 80 = true := radBlock_to_block 10 x10 320 80 (by decide +kernel)
theorem xr10_5 : block (radChecks 10 x10) 400 80 = true := radBlock_to_block 10 x10 400 80 (by decide +kernel)
theorem xr10_6 : block (radChecks 10 x10) 480 80 = true := radBlock_to_block 10 x10 480 80 (by decide +kernel)
theorem xr10_7 : block (radChecks 10 x10) 560 80 = true := radBlock_to_block 10 x10 560 80 (by decide +kernel)
theorem xr10_8 : block (radChecks 10 x10) 640 80 = true := radBlock_to_block 10 x10 640 80 (by decide +kernel)
theorem xr10_9 : block (radChecks 10 x10) 720 80 = true := radBlock_to_block 10 x10 720 80 (by decide +kernel)
theorem xr10_10 : block (radChecks 10 x10) 800 80 = true := radBlock_to_block 10 x10 800 80 (by decide +kernel)
theorem xr10_11 : block (radChecks 10 x10) 880 80 = true := radBlock_to_block 10 x10 880 80 (by decide +kernel)
theorem xr10_12 : block (radChecks 10 x10) 960 65 = true := radBlock_to_block 10 x10 960 65 (by decide +kernel)
theorem xr10 : radialOK (xcell 10) (read x10) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr10_0 xr10_1 rfl rfl) xr10_2 rfl rfl) xr10_3 rfl rfl) xr10_4 rfl rfl) xr10_5 rfl rfl) xr10_6 rfl rfl) xr10_7 rfl rfl) xr10_8 rfl rfl) xr10_9 rfl rfl) xr10_10 rfl rfl) xr10_11 rfl rfl) xr10_12 rfl rfl) (by decide +kernel)

def xv10 : PackedRows := xPacked 10
theorem xt10_0 : block (taylorOK (evenRows (read x10)) xv10) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 0 65 (by decide +kernel)
theorem xt10_1 : block (taylorOK (evenRows (read x10)) xv10) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 65 65 (by decide +kernel)
theorem xt10_2 : block (taylorOK (evenRows (read x10)) xv10) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 130 65 (by decide +kernel)
theorem xt10_3 : block (taylorOK (evenRows (read x10)) xv10) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 195 65 (by decide +kernel)
theorem xt10_4 : block (taylorOK (evenRows (read x10)) xv10) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 260 65 (by decide +kernel)
theorem xt10_5 : block (taylorOK (evenRows (read x10)) xv10) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 325 65 (by decide +kernel)
theorem xt10_6 : block (taylorOK (evenRows (read x10)) xv10) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 390 65 (by decide +kernel)
theorem xt10_7 : block (taylorOK (evenRows (read x10)) xv10) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x10 xv10 455 59 (by decide +kernel)
theorem xt10 : every (taylorOK (evenRows (read x10)) xv10) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt10_0 xt10_1 rfl rfl) xt10_2 rfl rfl) xt10_3 rfl rfl) xt10_4 rfl rfl) xt10_5 rfl rfl) xt10_6 rfl rfl) xt10_7 rfl rfl)
theorem xc10_0 : block (columnOK false false xv10 ws radial10) 0 1 = true := by decide +kernel
theorem xc10_1 : block (columnOK false false xv10 ws radial10) 1 1 = true := by decide +kernel
theorem xc10_2 : block (columnOK false false xv10 ws radial10) 2 1 = true := by decide +kernel
theorem xc10_3 : block (columnOK false false xv10 ws radial10) 3 1 = true := by decide +kernel
theorem xc10_4 : block (columnOK false false xv10 ws radial10) 4 1 = true := by decide +kernel
theorem xc10_5 : block (columnOK false false xv10 ws radial10) 5 1 = true := by decide +kernel
theorem xc10_6 : block (columnOK false false xv10 ws radial10) 6 1 = true := by decide +kernel
theorem xc10_7 : block (columnOK false false xv10 ws radial10) 7 1 = true := by decide +kernel
theorem xc10_8 : block (columnOK false false xv10 ws radial10) 8 1 = true := by decide +kernel
theorem xc10_9 : block (columnOK false false xv10 ws radial10) 9 1 = true := by decide +kernel
theorem xc10_10 : block (columnOK false false xv10 ws radial10) 10 1 = true := by decide +kernel
theorem xc10_11 : block (columnOK false false xv10 ws radial10) 11 1 = true := by decide +kernel
theorem xc10_12 : block (columnOK false false xv10 ws radial10) 12 1 = true := by decide +kernel
theorem xc10_13 : block (columnOK false false xv10 ws radial10) 13 1 = true := by decide +kernel
theorem xc10_14 : block (columnOK false false xv10 ws radial10) 14 1 = true := by decide +kernel
theorem xc10_15 : block (columnOK false false xv10 ws radial10) 15 1 = true := by decide +kernel
theorem xc10_16 : block (columnOK false false xv10 ws radial10) 16 1 = true := by decide +kernel
theorem xc10_17 : block (columnOK false false xv10 ws radial10) 17 1 = true := by decide +kernel
theorem xc10_18 : block (columnOK false false xv10 ws radial10) 18 1 = true := by decide +kernel
theorem xc10_19 : block (columnOK false false xv10 ws radial10) 19 1 = true := by decide +kernel
theorem xc10_20 : block (columnOK false false xv10 ws radial10) 20 1 = true := by decide +kernel
theorem xc10_21 : block (columnOK false false xv10 ws radial10) 21 1 = true := by decide +kernel
theorem xc10_22 : block (columnOK false false xv10 ws radial10) 22 1 = true := by decide +kernel
theorem xc10_23 : block (columnOK false false xv10 ws radial10) 23 1 = true := by decide +kernel
theorem xc10_24 : block (columnOK false false xv10 ws radial10) 24 1 = true := by decide +kernel
theorem xc10_25 : block (columnOK false false xv10 ws radial10) 25 1 = true := by decide +kernel
theorem xc10_26 : block (columnOK false false xv10 ws radial10) 26 1 = true := by decide +kernel
theorem xc10_27 : block (columnOK false false xv10 ws radial10) 27 1 = true := by decide +kernel
theorem xc10_28 : block (columnOK false false xv10 ws radial10) 28 1 = true := by decide +kernel
theorem xc10_29 : block (columnOK false false xv10 ws radial10) 29 1 = true := by decide +kernel
theorem xc10_30 : block (columnOK false false xv10 ws radial10) 30 1 = true := by decide +kernel
theorem xc10_31 : block (columnOK false false xv10 ws radial10) 31 1 = true := by decide +kernel
theorem xc10_32 : block (columnOK false false xv10 ws radial10) 32 1 = true := by decide +kernel
theorem xc10_33 : block (columnOK false false xv10 ws radial10) 33 1 = true := by decide +kernel
theorem xc10_34 : block (columnOK false false xv10 ws radial10) 34 1 = true := by decide +kernel
theorem xc10_35 : block (columnOK false false xv10 ws radial10) 35 1 = true := by decide +kernel
theorem xc10_36 : block (columnOK false false xv10 ws radial10) 36 1 = true := by decide +kernel
theorem xc10_37 : block (columnOK false false xv10 ws radial10) 37 1 = true := by decide +kernel
theorem xc10_38 : block (columnOK false false xv10 ws radial10) 38 1 = true := by decide +kernel
theorem xc10_39 : block (columnOK false false xv10 ws radial10) 39 1 = true := by decide +kernel
theorem xc10_40 : block (columnOK false false xv10 ws radial10) 40 1 = true := by decide +kernel
theorem xc10_41 : block (columnOK false false xv10 ws radial10) 41 1 = true := by decide +kernel
theorem xc10_42 : block (columnOK false false xv10 ws radial10) 42 1 = true := by decide +kernel
theorem xc10_43 : block (columnOK false false xv10 ws radial10) 43 1 = true := by decide +kernel
theorem xc10_44 : block (columnOK false false xv10 ws radial10) 44 1 = true := by decide +kernel
theorem xc10_45 : block (columnOK false false xv10 ws radial10) 45 1 = true := by decide +kernel
theorem xc10_46 : block (columnOK false false xv10 ws radial10) 46 1 = true := by decide +kernel
theorem xc10_47 : block (columnOK false false xv10 ws radial10) 47 1 = true := by decide +kernel
theorem xc10_48 : block (columnOK false false xv10 ws radial10) 48 1 = true := by decide +kernel
theorem xc10_49 : block (columnOK false false xv10 ws radial10) 49 1 = true := by decide +kernel
theorem xc10_50 : block (columnOK false false xv10 ws radial10) 50 1 = true := by decide +kernel
theorem xc10_51 : block (columnOK false false xv10 ws radial10) 51 1 = true := by decide +kernel
theorem xc10_52 : block (columnOK false false xv10 ws radial10) 52 1 = true := by decide +kernel
theorem xc10_53 : block (columnOK false false xv10 ws radial10) 53 1 = true := by decide +kernel
theorem xc10_54 : block (columnOK false false xv10 ws radial10) 54 1 = true := by decide +kernel
theorem xc10_55 : block (columnOK false false xv10 ws radial10) 55 1 = true := by decide +kernel
theorem xc10_56 : block (columnOK false false xv10 ws radial10) 56 1 = true := by decide +kernel
theorem xc10_57 : block (columnOK false false xv10 ws radial10) 57 1 = true := by decide +kernel
theorem xc10_58 : block (columnOK false false xv10 ws radial10) 58 1 = true := by decide +kernel
theorem xc10_59 : block (columnOK false false xv10 ws radial10) 59 1 = true := by decide +kernel
theorem xc10_60 : block (columnOK false false xv10 ws radial10) 60 1 = true := by decide +kernel
theorem xc10 : every (columnOK false false xv10 ws radial10) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc10_0 xc10_1 rfl rfl) xc10_2 rfl rfl) xc10_3 rfl rfl) xc10_4 rfl rfl) xc10_5 rfl rfl) xc10_6 rfl rfl) xc10_7 rfl rfl) xc10_8 rfl rfl) xc10_9 rfl rfl) xc10_10 rfl rfl) xc10_11 rfl rfl) xc10_12 rfl rfl) xc10_13 rfl rfl) xc10_14 rfl rfl) xc10_15 rfl rfl) xc10_16 rfl rfl) xc10_17 rfl rfl) xc10_18 rfl rfl) xc10_19 rfl rfl) xc10_20 rfl rfl) xc10_21 rfl rfl) xc10_22 rfl rfl) xc10_23 rfl rfl) xc10_24 rfl rfl) xc10_25 rfl rfl) xc10_26 rfl rfl) xc10_27 rfl rfl) xc10_28 rfl rfl) xc10_29 rfl rfl) xc10_30 rfl rfl) xc10_31 rfl rfl) xc10_32 rfl rfl) xc10_33 rfl rfl) xc10_34 rfl rfl) xc10_35 rfl rfl) xc10_36 rfl rfl) xc10_37 rfl rfl) xc10_38 rfl rfl) xc10_39 rfl rfl) xc10_40 rfl rfl) xc10_41 rfl rfl) xc10_42 rfl rfl) xc10_43 rfl rfl) xc10_44 rfl rfl) xc10_45 rfl rfl) xc10_46 rfl rfl) xc10_47 rfl rfl) xc10_48 rfl rfl) xc10_49 rfl rfl) xc10_50 rfl rfl) xc10_51 rfl rfl) xc10_52 rfl rfl) xc10_53 rfl rfl) xc10_54 rfl rfl) xc10_55 rfl rfl) xc10_56 rfl rfl) xc10_57 rfl rfl) xc10_58 rfl rfl) xc10_59 rfl rfl) xc10_60 rfl rfl)
theorem xl10 : link 514 false false (evenRows (read x10)) xv10 ws radial10 = true :=
  linkFull xt10 xc10 (by decide +kernel)
