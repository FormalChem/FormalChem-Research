import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x41 : Data := xTaylor 41
theorem xr41_0 : block (radChecks 41 x41) 0 80 = true := radBlock_to_block 41 x41 0 80 (by decide +kernel)
theorem xr41_1 : block (radChecks 41 x41) 80 80 = true := radBlock_to_block 41 x41 80 80 (by decide +kernel)
theorem xr41_2 : block (radChecks 41 x41) 160 80 = true := radBlock_to_block 41 x41 160 80 (by decide +kernel)
theorem xr41_3 : block (radChecks 41 x41) 240 80 = true := radBlock_to_block 41 x41 240 80 (by decide +kernel)
theorem xr41_4 : block (radChecks 41 x41) 320 80 = true := radBlock_to_block 41 x41 320 80 (by decide +kernel)
theorem xr41_5 : block (radChecks 41 x41) 400 80 = true := radBlock_to_block 41 x41 400 80 (by decide +kernel)
theorem xr41_6 : block (radChecks 41 x41) 480 80 = true := radBlock_to_block 41 x41 480 80 (by decide +kernel)
theorem xr41_7 : block (radChecks 41 x41) 560 80 = true := radBlock_to_block 41 x41 560 80 (by decide +kernel)
theorem xr41_8 : block (radChecks 41 x41) 640 80 = true := radBlock_to_block 41 x41 640 80 (by decide +kernel)
theorem xr41_9 : block (radChecks 41 x41) 720 80 = true := radBlock_to_block 41 x41 720 80 (by decide +kernel)
theorem xr41_10 : block (radChecks 41 x41) 800 80 = true := radBlock_to_block 41 x41 800 80 (by decide +kernel)
theorem xr41_11 : block (radChecks 41 x41) 880 80 = true := radBlock_to_block 41 x41 880 80 (by decide +kernel)
theorem xr41_12 : block (radChecks 41 x41) 960 65 = true := radBlock_to_block 41 x41 960 65 (by decide +kernel)
theorem xr41 : radialOK (xcell 41) (read x41) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr41_0 xr41_1 rfl rfl) xr41_2 rfl rfl) xr41_3 rfl rfl) xr41_4 rfl rfl) xr41_5 rfl rfl) xr41_6 rfl rfl) xr41_7 rfl rfl) xr41_8 rfl rfl) xr41_9 rfl rfl) xr41_10 rfl rfl) xr41_11 rfl rfl) xr41_12 rfl rfl) (by decide +kernel)

def xv41 : PackedRows := xPacked 41
theorem xt41_0 : block (taylorOK (evenRows (read x41)) xv41) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 0 65 (by decide +kernel)
theorem xt41_1 : block (taylorOK (evenRows (read x41)) xv41) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 65 65 (by decide +kernel)
theorem xt41_2 : block (taylorOK (evenRows (read x41)) xv41) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 130 65 (by decide +kernel)
theorem xt41_3 : block (taylorOK (evenRows (read x41)) xv41) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 195 65 (by decide +kernel)
theorem xt41_4 : block (taylorOK (evenRows (read x41)) xv41) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 260 65 (by decide +kernel)
theorem xt41_5 : block (taylorOK (evenRows (read x41)) xv41) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 325 65 (by decide +kernel)
theorem xt41_6 : block (taylorOK (evenRows (read x41)) xv41) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 390 65 (by decide +kernel)
theorem xt41_7 : block (taylorOK (evenRows (read x41)) xv41) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x41 xv41 455 59 (by decide +kernel)
theorem xt41 : every (taylorOK (evenRows (read x41)) xv41) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt41_0 xt41_1 rfl rfl) xt41_2 rfl rfl) xt41_3 rfl rfl) xt41_4 rfl rfl) xt41_5 rfl rfl) xt41_6 rfl rfl) xt41_7 rfl rfl)
theorem xc41_0 : block (columnOK false false xv41 ws radial41) 0 1 = true := by decide +kernel
theorem xc41_1 : block (columnOK false false xv41 ws radial41) 1 1 = true := by decide +kernel
theorem xc41_2 : block (columnOK false false xv41 ws radial41) 2 1 = true := by decide +kernel
theorem xc41_3 : block (columnOK false false xv41 ws radial41) 3 1 = true := by decide +kernel
theorem xc41_4 : block (columnOK false false xv41 ws radial41) 4 1 = true := by decide +kernel
theorem xc41_5 : block (columnOK false false xv41 ws radial41) 5 1 = true := by decide +kernel
theorem xc41_6 : block (columnOK false false xv41 ws radial41) 6 1 = true := by decide +kernel
theorem xc41_7 : block (columnOK false false xv41 ws radial41) 7 1 = true := by decide +kernel
theorem xc41_8 : block (columnOK false false xv41 ws radial41) 8 1 = true := by decide +kernel
theorem xc41_9 : block (columnOK false false xv41 ws radial41) 9 1 = true := by decide +kernel
theorem xc41_10 : block (columnOK false false xv41 ws radial41) 10 1 = true := by decide +kernel
theorem xc41_11 : block (columnOK false false xv41 ws radial41) 11 1 = true := by decide +kernel
theorem xc41_12 : block (columnOK false false xv41 ws radial41) 12 1 = true := by decide +kernel
theorem xc41_13 : block (columnOK false false xv41 ws radial41) 13 1 = true := by decide +kernel
theorem xc41_14 : block (columnOK false false xv41 ws radial41) 14 1 = true := by decide +kernel
theorem xc41_15 : block (columnOK false false xv41 ws radial41) 15 1 = true := by decide +kernel
theorem xc41_16 : block (columnOK false false xv41 ws radial41) 16 1 = true := by decide +kernel
theorem xc41_17 : block (columnOK false false xv41 ws radial41) 17 1 = true := by decide +kernel
theorem xc41_18 : block (columnOK false false xv41 ws radial41) 18 1 = true := by decide +kernel
theorem xc41_19 : block (columnOK false false xv41 ws radial41) 19 1 = true := by decide +kernel
theorem xc41_20 : block (columnOK false false xv41 ws radial41) 20 1 = true := by decide +kernel
theorem xc41_21 : block (columnOK false false xv41 ws radial41) 21 1 = true := by decide +kernel
theorem xc41_22 : block (columnOK false false xv41 ws radial41) 22 1 = true := by decide +kernel
theorem xc41_23 : block (columnOK false false xv41 ws radial41) 23 1 = true := by decide +kernel
theorem xc41_24 : block (columnOK false false xv41 ws radial41) 24 1 = true := by decide +kernel
theorem xc41_25 : block (columnOK false false xv41 ws radial41) 25 1 = true := by decide +kernel
theorem xc41_26 : block (columnOK false false xv41 ws radial41) 26 1 = true := by decide +kernel
theorem xc41_27 : block (columnOK false false xv41 ws radial41) 27 1 = true := by decide +kernel
theorem xc41_28 : block (columnOK false false xv41 ws radial41) 28 1 = true := by decide +kernel
theorem xc41_29 : block (columnOK false false xv41 ws radial41) 29 1 = true := by decide +kernel
theorem xc41_30 : block (columnOK false false xv41 ws radial41) 30 1 = true := by decide +kernel
theorem xc41_31 : block (columnOK false false xv41 ws radial41) 31 1 = true := by decide +kernel
theorem xc41_32 : block (columnOK false false xv41 ws radial41) 32 1 = true := by decide +kernel
theorem xc41_33 : block (columnOK false false xv41 ws radial41) 33 1 = true := by decide +kernel
theorem xc41_34 : block (columnOK false false xv41 ws radial41) 34 1 = true := by decide +kernel
theorem xc41_35 : block (columnOK false false xv41 ws radial41) 35 1 = true := by decide +kernel
theorem xc41_36 : block (columnOK false false xv41 ws radial41) 36 1 = true := by decide +kernel
theorem xc41_37 : block (columnOK false false xv41 ws radial41) 37 1 = true := by decide +kernel
theorem xc41_38 : block (columnOK false false xv41 ws radial41) 38 1 = true := by decide +kernel
theorem xc41_39 : block (columnOK false false xv41 ws radial41) 39 1 = true := by decide +kernel
theorem xc41_40 : block (columnOK false false xv41 ws radial41) 40 1 = true := by decide +kernel
theorem xc41_41 : block (columnOK false false xv41 ws radial41) 41 1 = true := by decide +kernel
theorem xc41_42 : block (columnOK false false xv41 ws radial41) 42 1 = true := by decide +kernel
theorem xc41_43 : block (columnOK false false xv41 ws radial41) 43 1 = true := by decide +kernel
theorem xc41_44 : block (columnOK false false xv41 ws radial41) 44 1 = true := by decide +kernel
theorem xc41_45 : block (columnOK false false xv41 ws radial41) 45 1 = true := by decide +kernel
theorem xc41_46 : block (columnOK false false xv41 ws radial41) 46 1 = true := by decide +kernel
theorem xc41_47 : block (columnOK false false xv41 ws radial41) 47 1 = true := by decide +kernel
theorem xc41_48 : block (columnOK false false xv41 ws radial41) 48 1 = true := by decide +kernel
theorem xc41_49 : block (columnOK false false xv41 ws radial41) 49 1 = true := by decide +kernel
theorem xc41_50 : block (columnOK false false xv41 ws radial41) 50 1 = true := by decide +kernel
theorem xc41_51 : block (columnOK false false xv41 ws radial41) 51 1 = true := by decide +kernel
theorem xc41_52 : block (columnOK false false xv41 ws radial41) 52 1 = true := by decide +kernel
theorem xc41_53 : block (columnOK false false xv41 ws radial41) 53 1 = true := by decide +kernel
theorem xc41_54 : block (columnOK false false xv41 ws radial41) 54 1 = true := by decide +kernel
theorem xc41_55 : block (columnOK false false xv41 ws radial41) 55 1 = true := by decide +kernel
theorem xc41_56 : block (columnOK false false xv41 ws radial41) 56 1 = true := by decide +kernel
theorem xc41_57 : block (columnOK false false xv41 ws radial41) 57 1 = true := by decide +kernel
theorem xc41_58 : block (columnOK false false xv41 ws radial41) 58 1 = true := by decide +kernel
theorem xc41_59 : block (columnOK false false xv41 ws radial41) 59 1 = true := by decide +kernel
theorem xc41_60 : block (columnOK false false xv41 ws radial41) 60 1 = true := by decide +kernel
theorem xc41 : every (columnOK false false xv41 ws radial41) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc41_0 xc41_1 rfl rfl) xc41_2 rfl rfl) xc41_3 rfl rfl) xc41_4 rfl rfl) xc41_5 rfl rfl) xc41_6 rfl rfl) xc41_7 rfl rfl) xc41_8 rfl rfl) xc41_9 rfl rfl) xc41_10 rfl rfl) xc41_11 rfl rfl) xc41_12 rfl rfl) xc41_13 rfl rfl) xc41_14 rfl rfl) xc41_15 rfl rfl) xc41_16 rfl rfl) xc41_17 rfl rfl) xc41_18 rfl rfl) xc41_19 rfl rfl) xc41_20 rfl rfl) xc41_21 rfl rfl) xc41_22 rfl rfl) xc41_23 rfl rfl) xc41_24 rfl rfl) xc41_25 rfl rfl) xc41_26 rfl rfl) xc41_27 rfl rfl) xc41_28 rfl rfl) xc41_29 rfl rfl) xc41_30 rfl rfl) xc41_31 rfl rfl) xc41_32 rfl rfl) xc41_33 rfl rfl) xc41_34 rfl rfl) xc41_35 rfl rfl) xc41_36 rfl rfl) xc41_37 rfl rfl) xc41_38 rfl rfl) xc41_39 rfl rfl) xc41_40 rfl rfl) xc41_41 rfl rfl) xc41_42 rfl rfl) xc41_43 rfl rfl) xc41_44 rfl rfl) xc41_45 rfl rfl) xc41_46 rfl rfl) xc41_47 rfl rfl) xc41_48 rfl rfl) xc41_49 rfl rfl) xc41_50 rfl rfl) xc41_51 rfl rfl) xc41_52 rfl rfl) xc41_53 rfl rfl) xc41_54 rfl rfl) xc41_55 rfl rfl) xc41_56 rfl rfl) xc41_57 rfl rfl) xc41_58 rfl rfl) xc41_59 rfl rfl) xc41_60 rfl rfl)
theorem xl41 : link 514 false false (evenRows (read x41)) xv41 ws radial41 = true :=
  linkFull xt41 xc41 (by decide +kernel)
