import Stage8Universal.D512.Core.AxesD512_27
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x91 : Data := xTaylor 91
theorem xr91_0 : block (radChecks 91 x91) 0 80 = true := radBlock_to_block 91 x91 0 80 (by decide +kernel)
theorem xr91_1 : block (radChecks 91 x91) 80 80 = true := radBlock_to_block 91 x91 80 80 (by decide +kernel)
theorem xr91_2 : block (radChecks 91 x91) 160 80 = true := radBlock_to_block 91 x91 160 80 (by decide +kernel)
theorem xr91_3 : block (radChecks 91 x91) 240 80 = true := radBlock_to_block 91 x91 240 80 (by decide +kernel)
theorem xr91_4 : block (radChecks 91 x91) 320 80 = true := radBlock_to_block 91 x91 320 80 (by decide +kernel)
theorem xr91_5 : block (radChecks 91 x91) 400 80 = true := radBlock_to_block 91 x91 400 80 (by decide +kernel)
theorem xr91_6 : block (radChecks 91 x91) 480 80 = true := radBlock_to_block 91 x91 480 80 (by decide +kernel)
theorem xr91_7 : block (radChecks 91 x91) 560 80 = true := radBlock_to_block 91 x91 560 80 (by decide +kernel)
theorem xr91_8 : block (radChecks 91 x91) 640 80 = true := radBlock_to_block 91 x91 640 80 (by decide +kernel)
theorem xr91_9 : block (radChecks 91 x91) 720 80 = true := radBlock_to_block 91 x91 720 80 (by decide +kernel)
theorem xr91_10 : block (radChecks 91 x91) 800 80 = true := radBlock_to_block 91 x91 800 80 (by decide +kernel)
theorem xr91_11 : block (radChecks 91 x91) 880 80 = true := radBlock_to_block 91 x91 880 80 (by decide +kernel)
theorem xr91_12 : block (radChecks 91 x91) 960 65 = true := radBlock_to_block 91 x91 960 65 (by decide +kernel)
theorem xr91 : radialOK (xcell 91) (read x91) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr91_0 xr91_1 rfl rfl) xr91_2 rfl rfl) xr91_3 rfl rfl) xr91_4 rfl rfl) xr91_5 rfl rfl) xr91_6 rfl rfl) xr91_7 rfl rfl) xr91_8 rfl rfl) xr91_9 rfl rfl) xr91_10 rfl rfl) xr91_11 rfl rfl) xr91_12 rfl rfl) (by decide +kernel)

def xv91 : PackedRows := xPacked 91
theorem xt91_0 : block (taylorOK (evenRows (read x91)) xv91) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 0 65 (by decide +kernel)
theorem xt91_1 : block (taylorOK (evenRows (read x91)) xv91) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 65 65 (by decide +kernel)
theorem xt91_2 : block (taylorOK (evenRows (read x91)) xv91) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 130 65 (by decide +kernel)
theorem xt91_3 : block (taylorOK (evenRows (read x91)) xv91) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 195 65 (by decide +kernel)
theorem xt91_4 : block (taylorOK (evenRows (read x91)) xv91) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 260 65 (by decide +kernel)
theorem xt91_5 : block (taylorOK (evenRows (read x91)) xv91) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 325 65 (by decide +kernel)
theorem xt91_6 : block (taylorOK (evenRows (read x91)) xv91) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 390 65 (by decide +kernel)
theorem xt91_7 : block (taylorOK (evenRows (read x91)) xv91) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x91 xv91 455 59 (by decide +kernel)
theorem xt91 : every (taylorOK (evenRows (read x91)) xv91) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt91_0 xt91_1 rfl rfl) xt91_2 rfl rfl) xt91_3 rfl rfl) xt91_4 rfl rfl) xt91_5 rfl rfl) xt91_6 rfl rfl) xt91_7 rfl rfl)
theorem xc91_0 : block (columnOK false false xv91 ws radial91) 0 1 = true := by decide +kernel
theorem xc91_1 : block (columnOK false false xv91 ws radial91) 1 1 = true := by decide +kernel
theorem xc91_2 : block (columnOK false false xv91 ws radial91) 2 1 = true := by decide +kernel
theorem xc91_3 : block (columnOK false false xv91 ws radial91) 3 1 = true := by decide +kernel
theorem xc91_4 : block (columnOK false false xv91 ws radial91) 4 1 = true := by decide +kernel
theorem xc91_5 : block (columnOK false false xv91 ws radial91) 5 1 = true := by decide +kernel
theorem xc91_6 : block (columnOK false false xv91 ws radial91) 6 1 = true := by decide +kernel
theorem xc91_7 : block (columnOK false false xv91 ws radial91) 7 1 = true := by decide +kernel
theorem xc91_8 : block (columnOK false false xv91 ws radial91) 8 1 = true := by decide +kernel
theorem xc91_9 : block (columnOK false false xv91 ws radial91) 9 1 = true := by decide +kernel
theorem xc91_10 : block (columnOK false false xv91 ws radial91) 10 1 = true := by decide +kernel
theorem xc91_11 : block (columnOK false false xv91 ws radial91) 11 1 = true := by decide +kernel
theorem xc91_12 : block (columnOK false false xv91 ws radial91) 12 1 = true := by decide +kernel
theorem xc91_13 : block (columnOK false false xv91 ws radial91) 13 1 = true := by decide +kernel
theorem xc91_14 : block (columnOK false false xv91 ws radial91) 14 1 = true := by decide +kernel
theorem xc91_15 : block (columnOK false false xv91 ws radial91) 15 1 = true := by decide +kernel
theorem xc91_16 : block (columnOK false false xv91 ws radial91) 16 1 = true := by decide +kernel
theorem xc91_17 : block (columnOK false false xv91 ws radial91) 17 1 = true := by decide +kernel
theorem xc91_18 : block (columnOK false false xv91 ws radial91) 18 1 = true := by decide +kernel
theorem xc91_19 : block (columnOK false false xv91 ws radial91) 19 1 = true := by decide +kernel
theorem xc91_20 : block (columnOK false false xv91 ws radial91) 20 1 = true := by decide +kernel
theorem xc91_21 : block (columnOK false false xv91 ws radial91) 21 1 = true := by decide +kernel
theorem xc91_22 : block (columnOK false false xv91 ws radial91) 22 1 = true := by decide +kernel
theorem xc91_23 : block (columnOK false false xv91 ws radial91) 23 1 = true := by decide +kernel
theorem xc91_24 : block (columnOK false false xv91 ws radial91) 24 1 = true := by decide +kernel
theorem xc91_25 : block (columnOK false false xv91 ws radial91) 25 1 = true := by decide +kernel
theorem xc91_26 : block (columnOK false false xv91 ws radial91) 26 1 = true := by decide +kernel
theorem xc91_27 : block (columnOK false false xv91 ws radial91) 27 1 = true := by decide +kernel
theorem xc91_28 : block (columnOK false false xv91 ws radial91) 28 1 = true := by decide +kernel
theorem xc91_29 : block (columnOK false false xv91 ws radial91) 29 1 = true := by decide +kernel
theorem xc91_30 : block (columnOK false false xv91 ws radial91) 30 1 = true := by decide +kernel
theorem xc91_31 : block (columnOK false false xv91 ws radial91) 31 1 = true := by decide +kernel
theorem xc91_32 : block (columnOK false false xv91 ws radial91) 32 1 = true := by decide +kernel
theorem xc91_33 : block (columnOK false false xv91 ws radial91) 33 1 = true := by decide +kernel
theorem xc91_34 : block (columnOK false false xv91 ws radial91) 34 1 = true := by decide +kernel
theorem xc91_35 : block (columnOK false false xv91 ws radial91) 35 1 = true := by decide +kernel
theorem xc91_36 : block (columnOK false false xv91 ws radial91) 36 1 = true := by decide +kernel
theorem xc91_37 : block (columnOK false false xv91 ws radial91) 37 1 = true := by decide +kernel
theorem xc91_38 : block (columnOK false false xv91 ws radial91) 38 1 = true := by decide +kernel
theorem xc91_39 : block (columnOK false false xv91 ws radial91) 39 1 = true := by decide +kernel
theorem xc91_40 : block (columnOK false false xv91 ws radial91) 40 1 = true := by decide +kernel
theorem xc91_41 : block (columnOK false false xv91 ws radial91) 41 1 = true := by decide +kernel
theorem xc91_42 : block (columnOK false false xv91 ws radial91) 42 1 = true := by decide +kernel
theorem xc91_43 : block (columnOK false false xv91 ws radial91) 43 1 = true := by decide +kernel
theorem xc91_44 : block (columnOK false false xv91 ws radial91) 44 1 = true := by decide +kernel
theorem xc91_45 : block (columnOK false false xv91 ws radial91) 45 1 = true := by decide +kernel
theorem xc91_46 : block (columnOK false false xv91 ws radial91) 46 1 = true := by decide +kernel
theorem xc91_47 : block (columnOK false false xv91 ws radial91) 47 1 = true := by decide +kernel
theorem xc91_48 : block (columnOK false false xv91 ws radial91) 48 1 = true := by decide +kernel
theorem xc91_49 : block (columnOK false false xv91 ws radial91) 49 1 = true := by decide +kernel
theorem xc91_50 : block (columnOK false false xv91 ws radial91) 50 1 = true := by decide +kernel
theorem xc91_51 : block (columnOK false false xv91 ws radial91) 51 1 = true := by decide +kernel
theorem xc91_52 : block (columnOK false false xv91 ws radial91) 52 1 = true := by decide +kernel
theorem xc91_53 : block (columnOK false false xv91 ws radial91) 53 1 = true := by decide +kernel
theorem xc91_54 : block (columnOK false false xv91 ws radial91) 54 1 = true := by decide +kernel
theorem xc91_55 : block (columnOK false false xv91 ws radial91) 55 1 = true := by decide +kernel
theorem xc91_56 : block (columnOK false false xv91 ws radial91) 56 1 = true := by decide +kernel
theorem xc91_57 : block (columnOK false false xv91 ws radial91) 57 1 = true := by decide +kernel
theorem xc91_58 : block (columnOK false false xv91 ws radial91) 58 1 = true := by decide +kernel
theorem xc91_59 : block (columnOK false false xv91 ws radial91) 59 1 = true := by decide +kernel
theorem xc91_60 : block (columnOK false false xv91 ws radial91) 60 1 = true := by decide +kernel
theorem xc91 : every (columnOK false false xv91 ws radial91) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc91_0 xc91_1 rfl rfl) xc91_2 rfl rfl) xc91_3 rfl rfl) xc91_4 rfl rfl) xc91_5 rfl rfl) xc91_6 rfl rfl) xc91_7 rfl rfl) xc91_8 rfl rfl) xc91_9 rfl rfl) xc91_10 rfl rfl) xc91_11 rfl rfl) xc91_12 rfl rfl) xc91_13 rfl rfl) xc91_14 rfl rfl) xc91_15 rfl rfl) xc91_16 rfl rfl) xc91_17 rfl rfl) xc91_18 rfl rfl) xc91_19 rfl rfl) xc91_20 rfl rfl) xc91_21 rfl rfl) xc91_22 rfl rfl) xc91_23 rfl rfl) xc91_24 rfl rfl) xc91_25 rfl rfl) xc91_26 rfl rfl) xc91_27 rfl rfl) xc91_28 rfl rfl) xc91_29 rfl rfl) xc91_30 rfl rfl) xc91_31 rfl rfl) xc91_32 rfl rfl) xc91_33 rfl rfl) xc91_34 rfl rfl) xc91_35 rfl rfl) xc91_36 rfl rfl) xc91_37 rfl rfl) xc91_38 rfl rfl) xc91_39 rfl rfl) xc91_40 rfl rfl) xc91_41 rfl rfl) xc91_42 rfl rfl) xc91_43 rfl rfl) xc91_44 rfl rfl) xc91_45 rfl rfl) xc91_46 rfl rfl) xc91_47 rfl rfl) xc91_48 rfl rfl) xc91_49 rfl rfl) xc91_50 rfl rfl) xc91_51 rfl rfl) xc91_52 rfl rfl) xc91_53 rfl rfl) xc91_54 rfl rfl) xc91_55 rfl rfl) xc91_56 rfl rfl) xc91_57 rfl rfl) xc91_58 rfl rfl) xc91_59 rfl rfl) xc91_60 rfl rfl)
theorem xl91 : link 514 false false (evenRows (read x91)) xv91 ws radial91 = true :=
  linkFull xt91 xc91 (by decide +kernel)
