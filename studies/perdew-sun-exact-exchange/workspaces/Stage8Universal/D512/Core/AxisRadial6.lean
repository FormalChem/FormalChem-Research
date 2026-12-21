import Stage8Universal.D512.Core.AxesD512_6
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x6 : Data := xTaylor 6
theorem xr6_0 : block (radChecks 6 x6) 0 80 = true := radBlock_to_block 6 x6 0 80 (by decide +kernel)
theorem xr6_1 : block (radChecks 6 x6) 80 80 = true := radBlock_to_block 6 x6 80 80 (by decide +kernel)
theorem xr6_2 : block (radChecks 6 x6) 160 80 = true := radBlock_to_block 6 x6 160 80 (by decide +kernel)
theorem xr6_3 : block (radChecks 6 x6) 240 80 = true := radBlock_to_block 6 x6 240 80 (by decide +kernel)
theorem xr6_4 : block (radChecks 6 x6) 320 80 = true := radBlock_to_block 6 x6 320 80 (by decide +kernel)
theorem xr6_5 : block (radChecks 6 x6) 400 80 = true := radBlock_to_block 6 x6 400 80 (by decide +kernel)
theorem xr6_6 : block (radChecks 6 x6) 480 80 = true := radBlock_to_block 6 x6 480 80 (by decide +kernel)
theorem xr6_7 : block (radChecks 6 x6) 560 80 = true := radBlock_to_block 6 x6 560 80 (by decide +kernel)
theorem xr6_8 : block (radChecks 6 x6) 640 80 = true := radBlock_to_block 6 x6 640 80 (by decide +kernel)
theorem xr6_9 : block (radChecks 6 x6) 720 80 = true := radBlock_to_block 6 x6 720 80 (by decide +kernel)
theorem xr6_10 : block (radChecks 6 x6) 800 80 = true := radBlock_to_block 6 x6 800 80 (by decide +kernel)
theorem xr6_11 : block (radChecks 6 x6) 880 80 = true := radBlock_to_block 6 x6 880 80 (by decide +kernel)
theorem xr6_12 : block (radChecks 6 x6) 960 65 = true := radBlock_to_block 6 x6 960 65 (by decide +kernel)
theorem xr6 : radialOK (xcell 6) (read x6) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr6_0 xr6_1 rfl rfl) xr6_2 rfl rfl) xr6_3 rfl rfl) xr6_4 rfl rfl) xr6_5 rfl rfl) xr6_6 rfl rfl) xr6_7 rfl rfl) xr6_8 rfl rfl) xr6_9 rfl rfl) xr6_10 rfl rfl) xr6_11 rfl rfl) xr6_12 rfl rfl) (by decide +kernel)

def xv6 : PackedRows := xPacked 6
theorem xt6_0 : block (taylorOK (evenRows (read x6)) xv6) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 0 65 (by decide +kernel)
theorem xt6_1 : block (taylorOK (evenRows (read x6)) xv6) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 65 65 (by decide +kernel)
theorem xt6_2 : block (taylorOK (evenRows (read x6)) xv6) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 130 65 (by decide +kernel)
theorem xt6_3 : block (taylorOK (evenRows (read x6)) xv6) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 195 65 (by decide +kernel)
theorem xt6_4 : block (taylorOK (evenRows (read x6)) xv6) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 260 65 (by decide +kernel)
theorem xt6_5 : block (taylorOK (evenRows (read x6)) xv6) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 325 65 (by decide +kernel)
theorem xt6_6 : block (taylorOK (evenRows (read x6)) xv6) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 390 65 (by decide +kernel)
theorem xt6_7 : block (taylorOK (evenRows (read x6)) xv6) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x6 xv6 455 59 (by decide +kernel)
theorem xt6 : every (taylorOK (evenRows (read x6)) xv6) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt6_0 xt6_1 rfl rfl) xt6_2 rfl rfl) xt6_3 rfl rfl) xt6_4 rfl rfl) xt6_5 rfl rfl) xt6_6 rfl rfl) xt6_7 rfl rfl)
theorem xc6_0 : block (columnOK false false xv6 ws radial6) 0 1 = true := by decide +kernel
theorem xc6_1 : block (columnOK false false xv6 ws radial6) 1 1 = true := by decide +kernel
theorem xc6_2 : block (columnOK false false xv6 ws radial6) 2 1 = true := by decide +kernel
theorem xc6_3 : block (columnOK false false xv6 ws radial6) 3 1 = true := by decide +kernel
theorem xc6_4 : block (columnOK false false xv6 ws radial6) 4 1 = true := by decide +kernel
theorem xc6_5 : block (columnOK false false xv6 ws radial6) 5 1 = true := by decide +kernel
theorem xc6_6 : block (columnOK false false xv6 ws radial6) 6 1 = true := by decide +kernel
theorem xc6_7 : block (columnOK false false xv6 ws radial6) 7 1 = true := by decide +kernel
theorem xc6_8 : block (columnOK false false xv6 ws radial6) 8 1 = true := by decide +kernel
theorem xc6_9 : block (columnOK false false xv6 ws radial6) 9 1 = true := by decide +kernel
theorem xc6_10 : block (columnOK false false xv6 ws radial6) 10 1 = true := by decide +kernel
theorem xc6_11 : block (columnOK false false xv6 ws radial6) 11 1 = true := by decide +kernel
theorem xc6_12 : block (columnOK false false xv6 ws radial6) 12 1 = true := by decide +kernel
theorem xc6_13 : block (columnOK false false xv6 ws radial6) 13 1 = true := by decide +kernel
theorem xc6_14 : block (columnOK false false xv6 ws radial6) 14 1 = true := by decide +kernel
theorem xc6_15 : block (columnOK false false xv6 ws radial6) 15 1 = true := by decide +kernel
theorem xc6_16 : block (columnOK false false xv6 ws radial6) 16 1 = true := by decide +kernel
theorem xc6_17 : block (columnOK false false xv6 ws radial6) 17 1 = true := by decide +kernel
theorem xc6_18 : block (columnOK false false xv6 ws radial6) 18 1 = true := by decide +kernel
theorem xc6_19 : block (columnOK false false xv6 ws radial6) 19 1 = true := by decide +kernel
theorem xc6_20 : block (columnOK false false xv6 ws radial6) 20 1 = true := by decide +kernel
theorem xc6_21 : block (columnOK false false xv6 ws radial6) 21 1 = true := by decide +kernel
theorem xc6_22 : block (columnOK false false xv6 ws radial6) 22 1 = true := by decide +kernel
theorem xc6_23 : block (columnOK false false xv6 ws radial6) 23 1 = true := by decide +kernel
theorem xc6_24 : block (columnOK false false xv6 ws radial6) 24 1 = true := by decide +kernel
theorem xc6_25 : block (columnOK false false xv6 ws radial6) 25 1 = true := by decide +kernel
theorem xc6_26 : block (columnOK false false xv6 ws radial6) 26 1 = true := by decide +kernel
theorem xc6_27 : block (columnOK false false xv6 ws radial6) 27 1 = true := by decide +kernel
theorem xc6_28 : block (columnOK false false xv6 ws radial6) 28 1 = true := by decide +kernel
theorem xc6_29 : block (columnOK false false xv6 ws radial6) 29 1 = true := by decide +kernel
theorem xc6_30 : block (columnOK false false xv6 ws radial6) 30 1 = true := by decide +kernel
theorem xc6_31 : block (columnOK false false xv6 ws radial6) 31 1 = true := by decide +kernel
theorem xc6_32 : block (columnOK false false xv6 ws radial6) 32 1 = true := by decide +kernel
theorem xc6_33 : block (columnOK false false xv6 ws radial6) 33 1 = true := by decide +kernel
theorem xc6_34 : block (columnOK false false xv6 ws radial6) 34 1 = true := by decide +kernel
theorem xc6_35 : block (columnOK false false xv6 ws radial6) 35 1 = true := by decide +kernel
theorem xc6_36 : block (columnOK false false xv6 ws radial6) 36 1 = true := by decide +kernel
theorem xc6_37 : block (columnOK false false xv6 ws radial6) 37 1 = true := by decide +kernel
theorem xc6_38 : block (columnOK false false xv6 ws radial6) 38 1 = true := by decide +kernel
theorem xc6_39 : block (columnOK false false xv6 ws radial6) 39 1 = true := by decide +kernel
theorem xc6_40 : block (columnOK false false xv6 ws radial6) 40 1 = true := by decide +kernel
theorem xc6_41 : block (columnOK false false xv6 ws radial6) 41 1 = true := by decide +kernel
theorem xc6_42 : block (columnOK false false xv6 ws radial6) 42 1 = true := by decide +kernel
theorem xc6_43 : block (columnOK false false xv6 ws radial6) 43 1 = true := by decide +kernel
theorem xc6_44 : block (columnOK false false xv6 ws radial6) 44 1 = true := by decide +kernel
theorem xc6_45 : block (columnOK false false xv6 ws radial6) 45 1 = true := by decide +kernel
theorem xc6_46 : block (columnOK false false xv6 ws radial6) 46 1 = true := by decide +kernel
theorem xc6_47 : block (columnOK false false xv6 ws radial6) 47 1 = true := by decide +kernel
theorem xc6_48 : block (columnOK false false xv6 ws radial6) 48 1 = true := by decide +kernel
theorem xc6_49 : block (columnOK false false xv6 ws radial6) 49 1 = true := by decide +kernel
theorem xc6_50 : block (columnOK false false xv6 ws radial6) 50 1 = true := by decide +kernel
theorem xc6_51 : block (columnOK false false xv6 ws radial6) 51 1 = true := by decide +kernel
theorem xc6_52 : block (columnOK false false xv6 ws radial6) 52 1 = true := by decide +kernel
theorem xc6_53 : block (columnOK false false xv6 ws radial6) 53 1 = true := by decide +kernel
theorem xc6_54 : block (columnOK false false xv6 ws radial6) 54 1 = true := by decide +kernel
theorem xc6_55 : block (columnOK false false xv6 ws radial6) 55 1 = true := by decide +kernel
theorem xc6_56 : block (columnOK false false xv6 ws radial6) 56 1 = true := by decide +kernel
theorem xc6_57 : block (columnOK false false xv6 ws radial6) 57 1 = true := by decide +kernel
theorem xc6_58 : block (columnOK false false xv6 ws radial6) 58 1 = true := by decide +kernel
theorem xc6_59 : block (columnOK false false xv6 ws radial6) 59 1 = true := by decide +kernel
theorem xc6_60 : block (columnOK false false xv6 ws radial6) 60 1 = true := by decide +kernel
theorem xc6 : every (columnOK false false xv6 ws radial6) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc6_0 xc6_1 rfl rfl) xc6_2 rfl rfl) xc6_3 rfl rfl) xc6_4 rfl rfl) xc6_5 rfl rfl) xc6_6 rfl rfl) xc6_7 rfl rfl) xc6_8 rfl rfl) xc6_9 rfl rfl) xc6_10 rfl rfl) xc6_11 rfl rfl) xc6_12 rfl rfl) xc6_13 rfl rfl) xc6_14 rfl rfl) xc6_15 rfl rfl) xc6_16 rfl rfl) xc6_17 rfl rfl) xc6_18 rfl rfl) xc6_19 rfl rfl) xc6_20 rfl rfl) xc6_21 rfl rfl) xc6_22 rfl rfl) xc6_23 rfl rfl) xc6_24 rfl rfl) xc6_25 rfl rfl) xc6_26 rfl rfl) xc6_27 rfl rfl) xc6_28 rfl rfl) xc6_29 rfl rfl) xc6_30 rfl rfl) xc6_31 rfl rfl) xc6_32 rfl rfl) xc6_33 rfl rfl) xc6_34 rfl rfl) xc6_35 rfl rfl) xc6_36 rfl rfl) xc6_37 rfl rfl) xc6_38 rfl rfl) xc6_39 rfl rfl) xc6_40 rfl rfl) xc6_41 rfl rfl) xc6_42 rfl rfl) xc6_43 rfl rfl) xc6_44 rfl rfl) xc6_45 rfl rfl) xc6_46 rfl rfl) xc6_47 rfl rfl) xc6_48 rfl rfl) xc6_49 rfl rfl) xc6_50 rfl rfl) xc6_51 rfl rfl) xc6_52 rfl rfl) xc6_53 rfl rfl) xc6_54 rfl rfl) xc6_55 rfl rfl) xc6_56 rfl rfl) xc6_57 rfl rfl) xc6_58 rfl rfl) xc6_59 rfl rfl) xc6_60 rfl rfl)
theorem xl6 : link 514 false false (evenRows (read x6)) xv6 ws radial6 = true :=
  linkFull xt6 xc6 (by decide +kernel)
