import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x20 : Data := xTaylor 20
theorem xr20_0 : block (radChecks 20 x20) 0 80 = true := radBlock_to_block 20 x20 0 80 (by decide +kernel)
theorem xr20_1 : block (radChecks 20 x20) 80 80 = true := radBlock_to_block 20 x20 80 80 (by decide +kernel)
theorem xr20_2 : block (radChecks 20 x20) 160 80 = true := radBlock_to_block 20 x20 160 80 (by decide +kernel)
theorem xr20_3 : block (radChecks 20 x20) 240 80 = true := radBlock_to_block 20 x20 240 80 (by decide +kernel)
theorem xr20_4 : block (radChecks 20 x20) 320 80 = true := radBlock_to_block 20 x20 320 80 (by decide +kernel)
theorem xr20_5 : block (radChecks 20 x20) 400 80 = true := radBlock_to_block 20 x20 400 80 (by decide +kernel)
theorem xr20_6 : block (radChecks 20 x20) 480 80 = true := radBlock_to_block 20 x20 480 80 (by decide +kernel)
theorem xr20_7 : block (radChecks 20 x20) 560 80 = true := radBlock_to_block 20 x20 560 80 (by decide +kernel)
theorem xr20_8 : block (radChecks 20 x20) 640 80 = true := radBlock_to_block 20 x20 640 80 (by decide +kernel)
theorem xr20_9 : block (radChecks 20 x20) 720 80 = true := radBlock_to_block 20 x20 720 80 (by decide +kernel)
theorem xr20_10 : block (radChecks 20 x20) 800 80 = true := radBlock_to_block 20 x20 800 80 (by decide +kernel)
theorem xr20_11 : block (radChecks 20 x20) 880 80 = true := radBlock_to_block 20 x20 880 80 (by decide +kernel)
theorem xr20_12 : block (radChecks 20 x20) 960 65 = true := radBlock_to_block 20 x20 960 65 (by decide +kernel)
theorem xr20 : radialOK (xcell 20) (read x20) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr20_0 xr20_1 rfl rfl) xr20_2 rfl rfl) xr20_3 rfl rfl) xr20_4 rfl rfl) xr20_5 rfl rfl) xr20_6 rfl rfl) xr20_7 rfl rfl) xr20_8 rfl rfl) xr20_9 rfl rfl) xr20_10 rfl rfl) xr20_11 rfl rfl) xr20_12 rfl rfl) (by decide +kernel)

def xv20 : PackedRows := xPacked 20
theorem xt20_0 : block (taylorOK (evenRows (read x20)) xv20) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 0 65 (by decide +kernel)
theorem xt20_1 : block (taylorOK (evenRows (read x20)) xv20) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 65 65 (by decide +kernel)
theorem xt20_2 : block (taylorOK (evenRows (read x20)) xv20) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 130 65 (by decide +kernel)
theorem xt20_3 : block (taylorOK (evenRows (read x20)) xv20) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 195 65 (by decide +kernel)
theorem xt20_4 : block (taylorOK (evenRows (read x20)) xv20) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 260 65 (by decide +kernel)
theorem xt20_5 : block (taylorOK (evenRows (read x20)) xv20) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 325 65 (by decide +kernel)
theorem xt20_6 : block (taylorOK (evenRows (read x20)) xv20) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 390 65 (by decide +kernel)
theorem xt20_7 : block (taylorOK (evenRows (read x20)) xv20) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x20 xv20 455 59 (by decide +kernel)
theorem xt20 : every (taylorOK (evenRows (read x20)) xv20) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt20_0 xt20_1 rfl rfl) xt20_2 rfl rfl) xt20_3 rfl rfl) xt20_4 rfl rfl) xt20_5 rfl rfl) xt20_6 rfl rfl) xt20_7 rfl rfl)
theorem xc20_0 : block (columnOK false false xv20 ws radial20) 0 1 = true := by decide +kernel
theorem xc20_1 : block (columnOK false false xv20 ws radial20) 1 1 = true := by decide +kernel
theorem xc20_2 : block (columnOK false false xv20 ws radial20) 2 1 = true := by decide +kernel
theorem xc20_3 : block (columnOK false false xv20 ws radial20) 3 1 = true := by decide +kernel
theorem xc20_4 : block (columnOK false false xv20 ws radial20) 4 1 = true := by decide +kernel
theorem xc20_5 : block (columnOK false false xv20 ws radial20) 5 1 = true := by decide +kernel
theorem xc20_6 : block (columnOK false false xv20 ws radial20) 6 1 = true := by decide +kernel
theorem xc20_7 : block (columnOK false false xv20 ws radial20) 7 1 = true := by decide +kernel
theorem xc20_8 : block (columnOK false false xv20 ws radial20) 8 1 = true := by decide +kernel
theorem xc20_9 : block (columnOK false false xv20 ws radial20) 9 1 = true := by decide +kernel
theorem xc20_10 : block (columnOK false false xv20 ws radial20) 10 1 = true := by decide +kernel
theorem xc20_11 : block (columnOK false false xv20 ws radial20) 11 1 = true := by decide +kernel
theorem xc20_12 : block (columnOK false false xv20 ws radial20) 12 1 = true := by decide +kernel
theorem xc20_13 : block (columnOK false false xv20 ws radial20) 13 1 = true := by decide +kernel
theorem xc20_14 : block (columnOK false false xv20 ws radial20) 14 1 = true := by decide +kernel
theorem xc20_15 : block (columnOK false false xv20 ws radial20) 15 1 = true := by decide +kernel
theorem xc20_16 : block (columnOK false false xv20 ws radial20) 16 1 = true := by decide +kernel
theorem xc20_17 : block (columnOK false false xv20 ws radial20) 17 1 = true := by decide +kernel
theorem xc20_18 : block (columnOK false false xv20 ws radial20) 18 1 = true := by decide +kernel
theorem xc20_19 : block (columnOK false false xv20 ws radial20) 19 1 = true := by decide +kernel
theorem xc20_20 : block (columnOK false false xv20 ws radial20) 20 1 = true := by decide +kernel
theorem xc20_21 : block (columnOK false false xv20 ws radial20) 21 1 = true := by decide +kernel
theorem xc20_22 : block (columnOK false false xv20 ws radial20) 22 1 = true := by decide +kernel
theorem xc20_23 : block (columnOK false false xv20 ws radial20) 23 1 = true := by decide +kernel
theorem xc20_24 : block (columnOK false false xv20 ws radial20) 24 1 = true := by decide +kernel
theorem xc20_25 : block (columnOK false false xv20 ws radial20) 25 1 = true := by decide +kernel
theorem xc20_26 : block (columnOK false false xv20 ws radial20) 26 1 = true := by decide +kernel
theorem xc20_27 : block (columnOK false false xv20 ws radial20) 27 1 = true := by decide +kernel
theorem xc20_28 : block (columnOK false false xv20 ws radial20) 28 1 = true := by decide +kernel
theorem xc20_29 : block (columnOK false false xv20 ws radial20) 29 1 = true := by decide +kernel
theorem xc20_30 : block (columnOK false false xv20 ws radial20) 30 1 = true := by decide +kernel
theorem xc20_31 : block (columnOK false false xv20 ws radial20) 31 1 = true := by decide +kernel
theorem xc20_32 : block (columnOK false false xv20 ws radial20) 32 1 = true := by decide +kernel
theorem xc20_33 : block (columnOK false false xv20 ws radial20) 33 1 = true := by decide +kernel
theorem xc20_34 : block (columnOK false false xv20 ws radial20) 34 1 = true := by decide +kernel
theorem xc20_35 : block (columnOK false false xv20 ws radial20) 35 1 = true := by decide +kernel
theorem xc20_36 : block (columnOK false false xv20 ws radial20) 36 1 = true := by decide +kernel
theorem xc20_37 : block (columnOK false false xv20 ws radial20) 37 1 = true := by decide +kernel
theorem xc20_38 : block (columnOK false false xv20 ws radial20) 38 1 = true := by decide +kernel
theorem xc20_39 : block (columnOK false false xv20 ws radial20) 39 1 = true := by decide +kernel
theorem xc20_40 : block (columnOK false false xv20 ws radial20) 40 1 = true := by decide +kernel
theorem xc20_41 : block (columnOK false false xv20 ws radial20) 41 1 = true := by decide +kernel
theorem xc20_42 : block (columnOK false false xv20 ws radial20) 42 1 = true := by decide +kernel
theorem xc20_43 : block (columnOK false false xv20 ws radial20) 43 1 = true := by decide +kernel
theorem xc20_44 : block (columnOK false false xv20 ws radial20) 44 1 = true := by decide +kernel
theorem xc20_45 : block (columnOK false false xv20 ws radial20) 45 1 = true := by decide +kernel
theorem xc20_46 : block (columnOK false false xv20 ws radial20) 46 1 = true := by decide +kernel
theorem xc20_47 : block (columnOK false false xv20 ws radial20) 47 1 = true := by decide +kernel
theorem xc20_48 : block (columnOK false false xv20 ws radial20) 48 1 = true := by decide +kernel
theorem xc20_49 : block (columnOK false false xv20 ws radial20) 49 1 = true := by decide +kernel
theorem xc20_50 : block (columnOK false false xv20 ws radial20) 50 1 = true := by decide +kernel
theorem xc20_51 : block (columnOK false false xv20 ws radial20) 51 1 = true := by decide +kernel
theorem xc20_52 : block (columnOK false false xv20 ws radial20) 52 1 = true := by decide +kernel
theorem xc20_53 : block (columnOK false false xv20 ws radial20) 53 1 = true := by decide +kernel
theorem xc20_54 : block (columnOK false false xv20 ws radial20) 54 1 = true := by decide +kernel
theorem xc20_55 : block (columnOK false false xv20 ws radial20) 55 1 = true := by decide +kernel
theorem xc20_56 : block (columnOK false false xv20 ws radial20) 56 1 = true := by decide +kernel
theorem xc20_57 : block (columnOK false false xv20 ws radial20) 57 1 = true := by decide +kernel
theorem xc20_58 : block (columnOK false false xv20 ws radial20) 58 1 = true := by decide +kernel
theorem xc20_59 : block (columnOK false false xv20 ws radial20) 59 1 = true := by decide +kernel
theorem xc20_60 : block (columnOK false false xv20 ws radial20) 60 1 = true := by decide +kernel
theorem xc20 : every (columnOK false false xv20 ws radial20) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc20_0 xc20_1 rfl rfl) xc20_2 rfl rfl) xc20_3 rfl rfl) xc20_4 rfl rfl) xc20_5 rfl rfl) xc20_6 rfl rfl) xc20_7 rfl rfl) xc20_8 rfl rfl) xc20_9 rfl rfl) xc20_10 rfl rfl) xc20_11 rfl rfl) xc20_12 rfl rfl) xc20_13 rfl rfl) xc20_14 rfl rfl) xc20_15 rfl rfl) xc20_16 rfl rfl) xc20_17 rfl rfl) xc20_18 rfl rfl) xc20_19 rfl rfl) xc20_20 rfl rfl) xc20_21 rfl rfl) xc20_22 rfl rfl) xc20_23 rfl rfl) xc20_24 rfl rfl) xc20_25 rfl rfl) xc20_26 rfl rfl) xc20_27 rfl rfl) xc20_28 rfl rfl) xc20_29 rfl rfl) xc20_30 rfl rfl) xc20_31 rfl rfl) xc20_32 rfl rfl) xc20_33 rfl rfl) xc20_34 rfl rfl) xc20_35 rfl rfl) xc20_36 rfl rfl) xc20_37 rfl rfl) xc20_38 rfl rfl) xc20_39 rfl rfl) xc20_40 rfl rfl) xc20_41 rfl rfl) xc20_42 rfl rfl) xc20_43 rfl rfl) xc20_44 rfl rfl) xc20_45 rfl rfl) xc20_46 rfl rfl) xc20_47 rfl rfl) xc20_48 rfl rfl) xc20_49 rfl rfl) xc20_50 rfl rfl) xc20_51 rfl rfl) xc20_52 rfl rfl) xc20_53 rfl rfl) xc20_54 rfl rfl) xc20_55 rfl rfl) xc20_56 rfl rfl) xc20_57 rfl rfl) xc20_58 rfl rfl) xc20_59 rfl rfl) xc20_60 rfl rfl)
theorem xl20 : link 514 false false (evenRows (read x20)) xv20 ws radial20 = true :=
  linkFull xt20 xc20 (by decide +kernel)
