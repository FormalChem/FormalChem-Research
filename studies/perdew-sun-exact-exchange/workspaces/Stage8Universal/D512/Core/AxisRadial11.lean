import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x11 : Data := xTaylor 11
theorem xr11_0 : block (radChecks 11 x11) 0 80 = true := radBlock_to_block 11 x11 0 80 (by decide +kernel)
theorem xr11_1 : block (radChecks 11 x11) 80 80 = true := radBlock_to_block 11 x11 80 80 (by decide +kernel)
theorem xr11_2 : block (radChecks 11 x11) 160 80 = true := radBlock_to_block 11 x11 160 80 (by decide +kernel)
theorem xr11_3 : block (radChecks 11 x11) 240 80 = true := radBlock_to_block 11 x11 240 80 (by decide +kernel)
theorem xr11_4 : block (radChecks 11 x11) 320 80 = true := radBlock_to_block 11 x11 320 80 (by decide +kernel)
theorem xr11_5 : block (radChecks 11 x11) 400 80 = true := radBlock_to_block 11 x11 400 80 (by decide +kernel)
theorem xr11_6 : block (radChecks 11 x11) 480 80 = true := radBlock_to_block 11 x11 480 80 (by decide +kernel)
theorem xr11_7 : block (radChecks 11 x11) 560 80 = true := radBlock_to_block 11 x11 560 80 (by decide +kernel)
theorem xr11_8 : block (radChecks 11 x11) 640 80 = true := radBlock_to_block 11 x11 640 80 (by decide +kernel)
theorem xr11_9 : block (radChecks 11 x11) 720 80 = true := radBlock_to_block 11 x11 720 80 (by decide +kernel)
theorem xr11_10 : block (radChecks 11 x11) 800 80 = true := radBlock_to_block 11 x11 800 80 (by decide +kernel)
theorem xr11_11 : block (radChecks 11 x11) 880 80 = true := radBlock_to_block 11 x11 880 80 (by decide +kernel)
theorem xr11_12 : block (radChecks 11 x11) 960 65 = true := radBlock_to_block 11 x11 960 65 (by decide +kernel)
theorem xr11 : radialOK (xcell 11) (read x11) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr11_0 xr11_1 rfl rfl) xr11_2 rfl rfl) xr11_3 rfl rfl) xr11_4 rfl rfl) xr11_5 rfl rfl) xr11_6 rfl rfl) xr11_7 rfl rfl) xr11_8 rfl rfl) xr11_9 rfl rfl) xr11_10 rfl rfl) xr11_11 rfl rfl) xr11_12 rfl rfl) (by decide +kernel)

def xv11 : PackedRows := xPacked 11
theorem xt11_0 : block (taylorOK (evenRows (read x11)) xv11) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 0 65 (by decide +kernel)
theorem xt11_1 : block (taylorOK (evenRows (read x11)) xv11) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 65 65 (by decide +kernel)
theorem xt11_2 : block (taylorOK (evenRows (read x11)) xv11) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 130 65 (by decide +kernel)
theorem xt11_3 : block (taylorOK (evenRows (read x11)) xv11) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 195 65 (by decide +kernel)
theorem xt11_4 : block (taylorOK (evenRows (read x11)) xv11) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 260 65 (by decide +kernel)
theorem xt11_5 : block (taylorOK (evenRows (read x11)) xv11) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 325 65 (by decide +kernel)
theorem xt11_6 : block (taylorOK (evenRows (read x11)) xv11) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 390 65 (by decide +kernel)
theorem xt11_7 : block (taylorOK (evenRows (read x11)) xv11) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x11 xv11 455 59 (by decide +kernel)
theorem xt11 : every (taylorOK (evenRows (read x11)) xv11) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt11_0 xt11_1 rfl rfl) xt11_2 rfl rfl) xt11_3 rfl rfl) xt11_4 rfl rfl) xt11_5 rfl rfl) xt11_6 rfl rfl) xt11_7 rfl rfl)
theorem xc11_0 : block (columnOK false false xv11 ws radial11) 0 1 = true := by decide +kernel
theorem xc11_1 : block (columnOK false false xv11 ws radial11) 1 1 = true := by decide +kernel
theorem xc11_2 : block (columnOK false false xv11 ws radial11) 2 1 = true := by decide +kernel
theorem xc11_3 : block (columnOK false false xv11 ws radial11) 3 1 = true := by decide +kernel
theorem xc11_4 : block (columnOK false false xv11 ws radial11) 4 1 = true := by decide +kernel
theorem xc11_5 : block (columnOK false false xv11 ws radial11) 5 1 = true := by decide +kernel
theorem xc11_6 : block (columnOK false false xv11 ws radial11) 6 1 = true := by decide +kernel
theorem xc11_7 : block (columnOK false false xv11 ws radial11) 7 1 = true := by decide +kernel
theorem xc11_8 : block (columnOK false false xv11 ws radial11) 8 1 = true := by decide +kernel
theorem xc11_9 : block (columnOK false false xv11 ws radial11) 9 1 = true := by decide +kernel
theorem xc11_10 : block (columnOK false false xv11 ws radial11) 10 1 = true := by decide +kernel
theorem xc11_11 : block (columnOK false false xv11 ws radial11) 11 1 = true := by decide +kernel
theorem xc11_12 : block (columnOK false false xv11 ws radial11) 12 1 = true := by decide +kernel
theorem xc11_13 : block (columnOK false false xv11 ws radial11) 13 1 = true := by decide +kernel
theorem xc11_14 : block (columnOK false false xv11 ws radial11) 14 1 = true := by decide +kernel
theorem xc11_15 : block (columnOK false false xv11 ws radial11) 15 1 = true := by decide +kernel
theorem xc11_16 : block (columnOK false false xv11 ws radial11) 16 1 = true := by decide +kernel
theorem xc11_17 : block (columnOK false false xv11 ws radial11) 17 1 = true := by decide +kernel
theorem xc11_18 : block (columnOK false false xv11 ws radial11) 18 1 = true := by decide +kernel
theorem xc11_19 : block (columnOK false false xv11 ws radial11) 19 1 = true := by decide +kernel
theorem xc11_20 : block (columnOK false false xv11 ws radial11) 20 1 = true := by decide +kernel
theorem xc11_21 : block (columnOK false false xv11 ws radial11) 21 1 = true := by decide +kernel
theorem xc11_22 : block (columnOK false false xv11 ws radial11) 22 1 = true := by decide +kernel
theorem xc11_23 : block (columnOK false false xv11 ws radial11) 23 1 = true := by decide +kernel
theorem xc11_24 : block (columnOK false false xv11 ws radial11) 24 1 = true := by decide +kernel
theorem xc11_25 : block (columnOK false false xv11 ws radial11) 25 1 = true := by decide +kernel
theorem xc11_26 : block (columnOK false false xv11 ws radial11) 26 1 = true := by decide +kernel
theorem xc11_27 : block (columnOK false false xv11 ws radial11) 27 1 = true := by decide +kernel
theorem xc11_28 : block (columnOK false false xv11 ws radial11) 28 1 = true := by decide +kernel
theorem xc11_29 : block (columnOK false false xv11 ws radial11) 29 1 = true := by decide +kernel
theorem xc11_30 : block (columnOK false false xv11 ws radial11) 30 1 = true := by decide +kernel
theorem xc11_31 : block (columnOK false false xv11 ws radial11) 31 1 = true := by decide +kernel
theorem xc11_32 : block (columnOK false false xv11 ws radial11) 32 1 = true := by decide +kernel
theorem xc11_33 : block (columnOK false false xv11 ws radial11) 33 1 = true := by decide +kernel
theorem xc11_34 : block (columnOK false false xv11 ws radial11) 34 1 = true := by decide +kernel
theorem xc11_35 : block (columnOK false false xv11 ws radial11) 35 1 = true := by decide +kernel
theorem xc11_36 : block (columnOK false false xv11 ws radial11) 36 1 = true := by decide +kernel
theorem xc11_37 : block (columnOK false false xv11 ws radial11) 37 1 = true := by decide +kernel
theorem xc11_38 : block (columnOK false false xv11 ws radial11) 38 1 = true := by decide +kernel
theorem xc11_39 : block (columnOK false false xv11 ws radial11) 39 1 = true := by decide +kernel
theorem xc11_40 : block (columnOK false false xv11 ws radial11) 40 1 = true := by decide +kernel
theorem xc11_41 : block (columnOK false false xv11 ws radial11) 41 1 = true := by decide +kernel
theorem xc11_42 : block (columnOK false false xv11 ws radial11) 42 1 = true := by decide +kernel
theorem xc11_43 : block (columnOK false false xv11 ws radial11) 43 1 = true := by decide +kernel
theorem xc11_44 : block (columnOK false false xv11 ws radial11) 44 1 = true := by decide +kernel
theorem xc11_45 : block (columnOK false false xv11 ws radial11) 45 1 = true := by decide +kernel
theorem xc11_46 : block (columnOK false false xv11 ws radial11) 46 1 = true := by decide +kernel
theorem xc11_47 : block (columnOK false false xv11 ws radial11) 47 1 = true := by decide +kernel
theorem xc11_48 : block (columnOK false false xv11 ws radial11) 48 1 = true := by decide +kernel
theorem xc11_49 : block (columnOK false false xv11 ws radial11) 49 1 = true := by decide +kernel
theorem xc11_50 : block (columnOK false false xv11 ws radial11) 50 1 = true := by decide +kernel
theorem xc11_51 : block (columnOK false false xv11 ws radial11) 51 1 = true := by decide +kernel
theorem xc11_52 : block (columnOK false false xv11 ws radial11) 52 1 = true := by decide +kernel
theorem xc11_53 : block (columnOK false false xv11 ws radial11) 53 1 = true := by decide +kernel
theorem xc11_54 : block (columnOK false false xv11 ws radial11) 54 1 = true := by decide +kernel
theorem xc11_55 : block (columnOK false false xv11 ws radial11) 55 1 = true := by decide +kernel
theorem xc11_56 : block (columnOK false false xv11 ws radial11) 56 1 = true := by decide +kernel
theorem xc11_57 : block (columnOK false false xv11 ws radial11) 57 1 = true := by decide +kernel
theorem xc11_58 : block (columnOK false false xv11 ws radial11) 58 1 = true := by decide +kernel
theorem xc11_59 : block (columnOK false false xv11 ws radial11) 59 1 = true := by decide +kernel
theorem xc11_60 : block (columnOK false false xv11 ws radial11) 60 1 = true := by decide +kernel
theorem xc11 : every (columnOK false false xv11 ws radial11) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc11_0 xc11_1 rfl rfl) xc11_2 rfl rfl) xc11_3 rfl rfl) xc11_4 rfl rfl) xc11_5 rfl rfl) xc11_6 rfl rfl) xc11_7 rfl rfl) xc11_8 rfl rfl) xc11_9 rfl rfl) xc11_10 rfl rfl) xc11_11 rfl rfl) xc11_12 rfl rfl) xc11_13 rfl rfl) xc11_14 rfl rfl) xc11_15 rfl rfl) xc11_16 rfl rfl) xc11_17 rfl rfl) xc11_18 rfl rfl) xc11_19 rfl rfl) xc11_20 rfl rfl) xc11_21 rfl rfl) xc11_22 rfl rfl) xc11_23 rfl rfl) xc11_24 rfl rfl) xc11_25 rfl rfl) xc11_26 rfl rfl) xc11_27 rfl rfl) xc11_28 rfl rfl) xc11_29 rfl rfl) xc11_30 rfl rfl) xc11_31 rfl rfl) xc11_32 rfl rfl) xc11_33 rfl rfl) xc11_34 rfl rfl) xc11_35 rfl rfl) xc11_36 rfl rfl) xc11_37 rfl rfl) xc11_38 rfl rfl) xc11_39 rfl rfl) xc11_40 rfl rfl) xc11_41 rfl rfl) xc11_42 rfl rfl) xc11_43 rfl rfl) xc11_44 rfl rfl) xc11_45 rfl rfl) xc11_46 rfl rfl) xc11_47 rfl rfl) xc11_48 rfl rfl) xc11_49 rfl rfl) xc11_50 rfl rfl) xc11_51 rfl rfl) xc11_52 rfl rfl) xc11_53 rfl rfl) xc11_54 rfl rfl) xc11_55 rfl rfl) xc11_56 rfl rfl) xc11_57 rfl rfl) xc11_58 rfl rfl) xc11_59 rfl rfl) xc11_60 rfl rfl)
theorem xl11 : link 514 false false (evenRows (read x11)) xv11 ws radial11 = true :=
  linkFull xt11 xc11 (by decide +kernel)
