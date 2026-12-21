import Stage8Universal.D512.Core.AxesD512_25
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x25 : Data := xTaylor 25
theorem xr25_0 : block (radChecks 25 x25) 0 80 = true := radBlock_to_block 25 x25 0 80 (by decide +kernel)
theorem xr25_1 : block (radChecks 25 x25) 80 80 = true := radBlock_to_block 25 x25 80 80 (by decide +kernel)
theorem xr25_2 : block (radChecks 25 x25) 160 80 = true := radBlock_to_block 25 x25 160 80 (by decide +kernel)
theorem xr25_3 : block (radChecks 25 x25) 240 80 = true := radBlock_to_block 25 x25 240 80 (by decide +kernel)
theorem xr25_4 : block (radChecks 25 x25) 320 80 = true := radBlock_to_block 25 x25 320 80 (by decide +kernel)
theorem xr25_5 : block (radChecks 25 x25) 400 80 = true := radBlock_to_block 25 x25 400 80 (by decide +kernel)
theorem xr25_6 : block (radChecks 25 x25) 480 80 = true := radBlock_to_block 25 x25 480 80 (by decide +kernel)
theorem xr25_7 : block (radChecks 25 x25) 560 80 = true := radBlock_to_block 25 x25 560 80 (by decide +kernel)
theorem xr25_8 : block (radChecks 25 x25) 640 80 = true := radBlock_to_block 25 x25 640 80 (by decide +kernel)
theorem xr25_9 : block (radChecks 25 x25) 720 80 = true := radBlock_to_block 25 x25 720 80 (by decide +kernel)
theorem xr25_10 : block (radChecks 25 x25) 800 80 = true := radBlock_to_block 25 x25 800 80 (by decide +kernel)
theorem xr25_11 : block (radChecks 25 x25) 880 80 = true := radBlock_to_block 25 x25 880 80 (by decide +kernel)
theorem xr25_12 : block (radChecks 25 x25) 960 65 = true := radBlock_to_block 25 x25 960 65 (by decide +kernel)
theorem xr25 : radialOK (xcell 25) (read x25) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr25_0 xr25_1 rfl rfl) xr25_2 rfl rfl) xr25_3 rfl rfl) xr25_4 rfl rfl) xr25_5 rfl rfl) xr25_6 rfl rfl) xr25_7 rfl rfl) xr25_8 rfl rfl) xr25_9 rfl rfl) xr25_10 rfl rfl) xr25_11 rfl rfl) xr25_12 rfl rfl) (by decide +kernel)

def xv25 : PackedRows := xPacked 25
theorem xt25_0 : block (taylorOK (evenRows (read x25)) xv25) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 0 65 (by decide +kernel)
theorem xt25_1 : block (taylorOK (evenRows (read x25)) xv25) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 65 65 (by decide +kernel)
theorem xt25_2 : block (taylorOK (evenRows (read x25)) xv25) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 130 65 (by decide +kernel)
theorem xt25_3 : block (taylorOK (evenRows (read x25)) xv25) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 195 65 (by decide +kernel)
theorem xt25_4 : block (taylorOK (evenRows (read x25)) xv25) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 260 65 (by decide +kernel)
theorem xt25_5 : block (taylorOK (evenRows (read x25)) xv25) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 325 65 (by decide +kernel)
theorem xt25_6 : block (taylorOK (evenRows (read x25)) xv25) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 390 65 (by decide +kernel)
theorem xt25_7 : block (taylorOK (evenRows (read x25)) xv25) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x25 xv25 455 59 (by decide +kernel)
theorem xt25 : every (taylorOK (evenRows (read x25)) xv25) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt25_0 xt25_1 rfl rfl) xt25_2 rfl rfl) xt25_3 rfl rfl) xt25_4 rfl rfl) xt25_5 rfl rfl) xt25_6 rfl rfl) xt25_7 rfl rfl)
theorem xc25_0 : block (columnOK false false xv25 ws radial25) 0 1 = true := by decide +kernel
theorem xc25_1 : block (columnOK false false xv25 ws radial25) 1 1 = true := by decide +kernel
theorem xc25_2 : block (columnOK false false xv25 ws radial25) 2 1 = true := by decide +kernel
theorem xc25_3 : block (columnOK false false xv25 ws radial25) 3 1 = true := by decide +kernel
theorem xc25_4 : block (columnOK false false xv25 ws radial25) 4 1 = true := by decide +kernel
theorem xc25_5 : block (columnOK false false xv25 ws radial25) 5 1 = true := by decide +kernel
theorem xc25_6 : block (columnOK false false xv25 ws radial25) 6 1 = true := by decide +kernel
theorem xc25_7 : block (columnOK false false xv25 ws radial25) 7 1 = true := by decide +kernel
theorem xc25_8 : block (columnOK false false xv25 ws radial25) 8 1 = true := by decide +kernel
theorem xc25_9 : block (columnOK false false xv25 ws radial25) 9 1 = true := by decide +kernel
theorem xc25_10 : block (columnOK false false xv25 ws radial25) 10 1 = true := by decide +kernel
theorem xc25_11 : block (columnOK false false xv25 ws radial25) 11 1 = true := by decide +kernel
theorem xc25_12 : block (columnOK false false xv25 ws radial25) 12 1 = true := by decide +kernel
theorem xc25_13 : block (columnOK false false xv25 ws radial25) 13 1 = true := by decide +kernel
theorem xc25_14 : block (columnOK false false xv25 ws radial25) 14 1 = true := by decide +kernel
theorem xc25_15 : block (columnOK false false xv25 ws radial25) 15 1 = true := by decide +kernel
theorem xc25_16 : block (columnOK false false xv25 ws radial25) 16 1 = true := by decide +kernel
theorem xc25_17 : block (columnOK false false xv25 ws radial25) 17 1 = true := by decide +kernel
theorem xc25_18 : block (columnOK false false xv25 ws radial25) 18 1 = true := by decide +kernel
theorem xc25_19 : block (columnOK false false xv25 ws radial25) 19 1 = true := by decide +kernel
theorem xc25_20 : block (columnOK false false xv25 ws radial25) 20 1 = true := by decide +kernel
theorem xc25_21 : block (columnOK false false xv25 ws radial25) 21 1 = true := by decide +kernel
theorem xc25_22 : block (columnOK false false xv25 ws radial25) 22 1 = true := by decide +kernel
theorem xc25_23 : block (columnOK false false xv25 ws radial25) 23 1 = true := by decide +kernel
theorem xc25_24 : block (columnOK false false xv25 ws radial25) 24 1 = true := by decide +kernel
theorem xc25_25 : block (columnOK false false xv25 ws radial25) 25 1 = true := by decide +kernel
theorem xc25_26 : block (columnOK false false xv25 ws radial25) 26 1 = true := by decide +kernel
theorem xc25_27 : block (columnOK false false xv25 ws radial25) 27 1 = true := by decide +kernel
theorem xc25_28 : block (columnOK false false xv25 ws radial25) 28 1 = true := by decide +kernel
theorem xc25_29 : block (columnOK false false xv25 ws radial25) 29 1 = true := by decide +kernel
theorem xc25_30 : block (columnOK false false xv25 ws radial25) 30 1 = true := by decide +kernel
theorem xc25_31 : block (columnOK false false xv25 ws radial25) 31 1 = true := by decide +kernel
theorem xc25_32 : block (columnOK false false xv25 ws radial25) 32 1 = true := by decide +kernel
theorem xc25_33 : block (columnOK false false xv25 ws radial25) 33 1 = true := by decide +kernel
theorem xc25_34 : block (columnOK false false xv25 ws radial25) 34 1 = true := by decide +kernel
theorem xc25_35 : block (columnOK false false xv25 ws radial25) 35 1 = true := by decide +kernel
theorem xc25_36 : block (columnOK false false xv25 ws radial25) 36 1 = true := by decide +kernel
theorem xc25_37 : block (columnOK false false xv25 ws radial25) 37 1 = true := by decide +kernel
theorem xc25_38 : block (columnOK false false xv25 ws radial25) 38 1 = true := by decide +kernel
theorem xc25_39 : block (columnOK false false xv25 ws radial25) 39 1 = true := by decide +kernel
theorem xc25_40 : block (columnOK false false xv25 ws radial25) 40 1 = true := by decide +kernel
theorem xc25_41 : block (columnOK false false xv25 ws radial25) 41 1 = true := by decide +kernel
theorem xc25_42 : block (columnOK false false xv25 ws radial25) 42 1 = true := by decide +kernel
theorem xc25_43 : block (columnOK false false xv25 ws radial25) 43 1 = true := by decide +kernel
theorem xc25_44 : block (columnOK false false xv25 ws radial25) 44 1 = true := by decide +kernel
theorem xc25_45 : block (columnOK false false xv25 ws radial25) 45 1 = true := by decide +kernel
theorem xc25_46 : block (columnOK false false xv25 ws radial25) 46 1 = true := by decide +kernel
theorem xc25_47 : block (columnOK false false xv25 ws radial25) 47 1 = true := by decide +kernel
theorem xc25_48 : block (columnOK false false xv25 ws radial25) 48 1 = true := by decide +kernel
theorem xc25_49 : block (columnOK false false xv25 ws radial25) 49 1 = true := by decide +kernel
theorem xc25_50 : block (columnOK false false xv25 ws radial25) 50 1 = true := by decide +kernel
theorem xc25_51 : block (columnOK false false xv25 ws radial25) 51 1 = true := by decide +kernel
theorem xc25_52 : block (columnOK false false xv25 ws radial25) 52 1 = true := by decide +kernel
theorem xc25_53 : block (columnOK false false xv25 ws radial25) 53 1 = true := by decide +kernel
theorem xc25_54 : block (columnOK false false xv25 ws radial25) 54 1 = true := by decide +kernel
theorem xc25_55 : block (columnOK false false xv25 ws radial25) 55 1 = true := by decide +kernel
theorem xc25_56 : block (columnOK false false xv25 ws radial25) 56 1 = true := by decide +kernel
theorem xc25_57 : block (columnOK false false xv25 ws radial25) 57 1 = true := by decide +kernel
theorem xc25_58 : block (columnOK false false xv25 ws radial25) 58 1 = true := by decide +kernel
theorem xc25_59 : block (columnOK false false xv25 ws radial25) 59 1 = true := by decide +kernel
theorem xc25_60 : block (columnOK false false xv25 ws radial25) 60 1 = true := by decide +kernel
theorem xc25 : every (columnOK false false xv25 ws radial25) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc25_0 xc25_1 rfl rfl) xc25_2 rfl rfl) xc25_3 rfl rfl) xc25_4 rfl rfl) xc25_5 rfl rfl) xc25_6 rfl rfl) xc25_7 rfl rfl) xc25_8 rfl rfl) xc25_9 rfl rfl) xc25_10 rfl rfl) xc25_11 rfl rfl) xc25_12 rfl rfl) xc25_13 rfl rfl) xc25_14 rfl rfl) xc25_15 rfl rfl) xc25_16 rfl rfl) xc25_17 rfl rfl) xc25_18 rfl rfl) xc25_19 rfl rfl) xc25_20 rfl rfl) xc25_21 rfl rfl) xc25_22 rfl rfl) xc25_23 rfl rfl) xc25_24 rfl rfl) xc25_25 rfl rfl) xc25_26 rfl rfl) xc25_27 rfl rfl) xc25_28 rfl rfl) xc25_29 rfl rfl) xc25_30 rfl rfl) xc25_31 rfl rfl) xc25_32 rfl rfl) xc25_33 rfl rfl) xc25_34 rfl rfl) xc25_35 rfl rfl) xc25_36 rfl rfl) xc25_37 rfl rfl) xc25_38 rfl rfl) xc25_39 rfl rfl) xc25_40 rfl rfl) xc25_41 rfl rfl) xc25_42 rfl rfl) xc25_43 rfl rfl) xc25_44 rfl rfl) xc25_45 rfl rfl) xc25_46 rfl rfl) xc25_47 rfl rfl) xc25_48 rfl rfl) xc25_49 rfl rfl) xc25_50 rfl rfl) xc25_51 rfl rfl) xc25_52 rfl rfl) xc25_53 rfl rfl) xc25_54 rfl rfl) xc25_55 rfl rfl) xc25_56 rfl rfl) xc25_57 rfl rfl) xc25_58 rfl rfl) xc25_59 rfl rfl) xc25_60 rfl rfl)
theorem xl25 : link 514 false false (evenRows (read x25)) xv25 ws radial25 = true :=
  linkFull xt25 xc25 (by decide +kernel)
