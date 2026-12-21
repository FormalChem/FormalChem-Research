import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x68 : Data := xTaylor 68
theorem xr68_0 : block (radChecks 68 x68) 0 80 = true := radBlock_to_block 68 x68 0 80 (by decide +kernel)
theorem xr68_1 : block (radChecks 68 x68) 80 80 = true := radBlock_to_block 68 x68 80 80 (by decide +kernel)
theorem xr68_2 : block (radChecks 68 x68) 160 80 = true := radBlock_to_block 68 x68 160 80 (by decide +kernel)
theorem xr68_3 : block (radChecks 68 x68) 240 80 = true := radBlock_to_block 68 x68 240 80 (by decide +kernel)
theorem xr68_4 : block (radChecks 68 x68) 320 80 = true := radBlock_to_block 68 x68 320 80 (by decide +kernel)
theorem xr68_5 : block (radChecks 68 x68) 400 80 = true := radBlock_to_block 68 x68 400 80 (by decide +kernel)
theorem xr68_6 : block (radChecks 68 x68) 480 80 = true := radBlock_to_block 68 x68 480 80 (by decide +kernel)
theorem xr68_7 : block (radChecks 68 x68) 560 80 = true := radBlock_to_block 68 x68 560 80 (by decide +kernel)
theorem xr68_8 : block (radChecks 68 x68) 640 80 = true := radBlock_to_block 68 x68 640 80 (by decide +kernel)
theorem xr68_9 : block (radChecks 68 x68) 720 80 = true := radBlock_to_block 68 x68 720 80 (by decide +kernel)
theorem xr68_10 : block (radChecks 68 x68) 800 80 = true := radBlock_to_block 68 x68 800 80 (by decide +kernel)
theorem xr68_11 : block (radChecks 68 x68) 880 80 = true := radBlock_to_block 68 x68 880 80 (by decide +kernel)
theorem xr68_12 : block (radChecks 68 x68) 960 65 = true := radBlock_to_block 68 x68 960 65 (by decide +kernel)
theorem xr68 : radialOK (xcell 68) (read x68) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr68_0 xr68_1 rfl rfl) xr68_2 rfl rfl) xr68_3 rfl rfl) xr68_4 rfl rfl) xr68_5 rfl rfl) xr68_6 rfl rfl) xr68_7 rfl rfl) xr68_8 rfl rfl) xr68_9 rfl rfl) xr68_10 rfl rfl) xr68_11 rfl rfl) xr68_12 rfl rfl) (by decide +kernel)

def xv68 : PackedRows := xPacked 68
theorem xt68_0 : block (taylorOK (evenRows (read x68)) xv68) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 0 65 (by decide +kernel)
theorem xt68_1 : block (taylorOK (evenRows (read x68)) xv68) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 65 65 (by decide +kernel)
theorem xt68_2 : block (taylorOK (evenRows (read x68)) xv68) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 130 65 (by decide +kernel)
theorem xt68_3 : block (taylorOK (evenRows (read x68)) xv68) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 195 65 (by decide +kernel)
theorem xt68_4 : block (taylorOK (evenRows (read x68)) xv68) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 260 65 (by decide +kernel)
theorem xt68_5 : block (taylorOK (evenRows (read x68)) xv68) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 325 65 (by decide +kernel)
theorem xt68_6 : block (taylorOK (evenRows (read x68)) xv68) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 390 65 (by decide +kernel)
theorem xt68_7 : block (taylorOK (evenRows (read x68)) xv68) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x68 xv68 455 59 (by decide +kernel)
theorem xt68 : every (taylorOK (evenRows (read x68)) xv68) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt68_0 xt68_1 rfl rfl) xt68_2 rfl rfl) xt68_3 rfl rfl) xt68_4 rfl rfl) xt68_5 rfl rfl) xt68_6 rfl rfl) xt68_7 rfl rfl)
theorem xc68_0 : block (columnOK false false xv68 ws radial68) 0 1 = true := by decide +kernel
theorem xc68_1 : block (columnOK false false xv68 ws radial68) 1 1 = true := by decide +kernel
theorem xc68_2 : block (columnOK false false xv68 ws radial68) 2 1 = true := by decide +kernel
theorem xc68_3 : block (columnOK false false xv68 ws radial68) 3 1 = true := by decide +kernel
theorem xc68_4 : block (columnOK false false xv68 ws radial68) 4 1 = true := by decide +kernel
theorem xc68_5 : block (columnOK false false xv68 ws radial68) 5 1 = true := by decide +kernel
theorem xc68_6 : block (columnOK false false xv68 ws radial68) 6 1 = true := by decide +kernel
theorem xc68_7 : block (columnOK false false xv68 ws radial68) 7 1 = true := by decide +kernel
theorem xc68_8 : block (columnOK false false xv68 ws radial68) 8 1 = true := by decide +kernel
theorem xc68_9 : block (columnOK false false xv68 ws radial68) 9 1 = true := by decide +kernel
theorem xc68_10 : block (columnOK false false xv68 ws radial68) 10 1 = true := by decide +kernel
theorem xc68_11 : block (columnOK false false xv68 ws radial68) 11 1 = true := by decide +kernel
theorem xc68_12 : block (columnOK false false xv68 ws radial68) 12 1 = true := by decide +kernel
theorem xc68_13 : block (columnOK false false xv68 ws radial68) 13 1 = true := by decide +kernel
theorem xc68_14 : block (columnOK false false xv68 ws radial68) 14 1 = true := by decide +kernel
theorem xc68_15 : block (columnOK false false xv68 ws radial68) 15 1 = true := by decide +kernel
theorem xc68_16 : block (columnOK false false xv68 ws radial68) 16 1 = true := by decide +kernel
theorem xc68_17 : block (columnOK false false xv68 ws radial68) 17 1 = true := by decide +kernel
theorem xc68_18 : block (columnOK false false xv68 ws radial68) 18 1 = true := by decide +kernel
theorem xc68_19 : block (columnOK false false xv68 ws radial68) 19 1 = true := by decide +kernel
theorem xc68_20 : block (columnOK false false xv68 ws radial68) 20 1 = true := by decide +kernel
theorem xc68_21 : block (columnOK false false xv68 ws radial68) 21 1 = true := by decide +kernel
theorem xc68_22 : block (columnOK false false xv68 ws radial68) 22 1 = true := by decide +kernel
theorem xc68_23 : block (columnOK false false xv68 ws radial68) 23 1 = true := by decide +kernel
theorem xc68_24 : block (columnOK false false xv68 ws radial68) 24 1 = true := by decide +kernel
theorem xc68_25 : block (columnOK false false xv68 ws radial68) 25 1 = true := by decide +kernel
theorem xc68_26 : block (columnOK false false xv68 ws radial68) 26 1 = true := by decide +kernel
theorem xc68_27 : block (columnOK false false xv68 ws radial68) 27 1 = true := by decide +kernel
theorem xc68_28 : block (columnOK false false xv68 ws radial68) 28 1 = true := by decide +kernel
theorem xc68_29 : block (columnOK false false xv68 ws radial68) 29 1 = true := by decide +kernel
theorem xc68_30 : block (columnOK false false xv68 ws radial68) 30 1 = true := by decide +kernel
theorem xc68_31 : block (columnOK false false xv68 ws radial68) 31 1 = true := by decide +kernel
theorem xc68_32 : block (columnOK false false xv68 ws radial68) 32 1 = true := by decide +kernel
theorem xc68_33 : block (columnOK false false xv68 ws radial68) 33 1 = true := by decide +kernel
theorem xc68_34 : block (columnOK false false xv68 ws radial68) 34 1 = true := by decide +kernel
theorem xc68_35 : block (columnOK false false xv68 ws radial68) 35 1 = true := by decide +kernel
theorem xc68_36 : block (columnOK false false xv68 ws radial68) 36 1 = true := by decide +kernel
theorem xc68_37 : block (columnOK false false xv68 ws radial68) 37 1 = true := by decide +kernel
theorem xc68_38 : block (columnOK false false xv68 ws radial68) 38 1 = true := by decide +kernel
theorem xc68_39 : block (columnOK false false xv68 ws radial68) 39 1 = true := by decide +kernel
theorem xc68_40 : block (columnOK false false xv68 ws radial68) 40 1 = true := by decide +kernel
theorem xc68_41 : block (columnOK false false xv68 ws radial68) 41 1 = true := by decide +kernel
theorem xc68_42 : block (columnOK false false xv68 ws radial68) 42 1 = true := by decide +kernel
theorem xc68_43 : block (columnOK false false xv68 ws radial68) 43 1 = true := by decide +kernel
theorem xc68_44 : block (columnOK false false xv68 ws radial68) 44 1 = true := by decide +kernel
theorem xc68_45 : block (columnOK false false xv68 ws radial68) 45 1 = true := by decide +kernel
theorem xc68_46 : block (columnOK false false xv68 ws radial68) 46 1 = true := by decide +kernel
theorem xc68_47 : block (columnOK false false xv68 ws radial68) 47 1 = true := by decide +kernel
theorem xc68_48 : block (columnOK false false xv68 ws radial68) 48 1 = true := by decide +kernel
theorem xc68_49 : block (columnOK false false xv68 ws radial68) 49 1 = true := by decide +kernel
theorem xc68_50 : block (columnOK false false xv68 ws radial68) 50 1 = true := by decide +kernel
theorem xc68_51 : block (columnOK false false xv68 ws radial68) 51 1 = true := by decide +kernel
theorem xc68_52 : block (columnOK false false xv68 ws radial68) 52 1 = true := by decide +kernel
theorem xc68_53 : block (columnOK false false xv68 ws radial68) 53 1 = true := by decide +kernel
theorem xc68_54 : block (columnOK false false xv68 ws radial68) 54 1 = true := by decide +kernel
theorem xc68_55 : block (columnOK false false xv68 ws radial68) 55 1 = true := by decide +kernel
theorem xc68_56 : block (columnOK false false xv68 ws radial68) 56 1 = true := by decide +kernel
theorem xc68_57 : block (columnOK false false xv68 ws radial68) 57 1 = true := by decide +kernel
theorem xc68_58 : block (columnOK false false xv68 ws radial68) 58 1 = true := by decide +kernel
theorem xc68_59 : block (columnOK false false xv68 ws radial68) 59 1 = true := by decide +kernel
theorem xc68_60 : block (columnOK false false xv68 ws radial68) 60 1 = true := by decide +kernel
theorem xc68 : every (columnOK false false xv68 ws radial68) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc68_0 xc68_1 rfl rfl) xc68_2 rfl rfl) xc68_3 rfl rfl) xc68_4 rfl rfl) xc68_5 rfl rfl) xc68_6 rfl rfl) xc68_7 rfl rfl) xc68_8 rfl rfl) xc68_9 rfl rfl) xc68_10 rfl rfl) xc68_11 rfl rfl) xc68_12 rfl rfl) xc68_13 rfl rfl) xc68_14 rfl rfl) xc68_15 rfl rfl) xc68_16 rfl rfl) xc68_17 rfl rfl) xc68_18 rfl rfl) xc68_19 rfl rfl) xc68_20 rfl rfl) xc68_21 rfl rfl) xc68_22 rfl rfl) xc68_23 rfl rfl) xc68_24 rfl rfl) xc68_25 rfl rfl) xc68_26 rfl rfl) xc68_27 rfl rfl) xc68_28 rfl rfl) xc68_29 rfl rfl) xc68_30 rfl rfl) xc68_31 rfl rfl) xc68_32 rfl rfl) xc68_33 rfl rfl) xc68_34 rfl rfl) xc68_35 rfl rfl) xc68_36 rfl rfl) xc68_37 rfl rfl) xc68_38 rfl rfl) xc68_39 rfl rfl) xc68_40 rfl rfl) xc68_41 rfl rfl) xc68_42 rfl rfl) xc68_43 rfl rfl) xc68_44 rfl rfl) xc68_45 rfl rfl) xc68_46 rfl rfl) xc68_47 rfl rfl) xc68_48 rfl rfl) xc68_49 rfl rfl) xc68_50 rfl rfl) xc68_51 rfl rfl) xc68_52 rfl rfl) xc68_53 rfl rfl) xc68_54 rfl rfl) xc68_55 rfl rfl) xc68_56 rfl rfl) xc68_57 rfl rfl) xc68_58 rfl rfl) xc68_59 rfl rfl) xc68_60 rfl rfl)
theorem xl68 : link 514 false false (evenRows (read x68)) xv68 ws radial68 = true :=
  linkFull xt68 xc68 (by decide +kernel)
