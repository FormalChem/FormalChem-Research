import Stage8Universal.D512.Core.AxesD512_8
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x72 : Data := xTaylor 72
theorem xr72_0 : block (radChecks 72 x72) 0 80 = true := radBlock_to_block 72 x72 0 80 (by decide +kernel)
theorem xr72_1 : block (radChecks 72 x72) 80 80 = true := radBlock_to_block 72 x72 80 80 (by decide +kernel)
theorem xr72_2 : block (radChecks 72 x72) 160 80 = true := radBlock_to_block 72 x72 160 80 (by decide +kernel)
theorem xr72_3 : block (radChecks 72 x72) 240 80 = true := radBlock_to_block 72 x72 240 80 (by decide +kernel)
theorem xr72_4 : block (radChecks 72 x72) 320 80 = true := radBlock_to_block 72 x72 320 80 (by decide +kernel)
theorem xr72_5 : block (radChecks 72 x72) 400 80 = true := radBlock_to_block 72 x72 400 80 (by decide +kernel)
theorem xr72_6 : block (radChecks 72 x72) 480 80 = true := radBlock_to_block 72 x72 480 80 (by decide +kernel)
theorem xr72_7 : block (radChecks 72 x72) 560 80 = true := radBlock_to_block 72 x72 560 80 (by decide +kernel)
theorem xr72_8 : block (radChecks 72 x72) 640 80 = true := radBlock_to_block 72 x72 640 80 (by decide +kernel)
theorem xr72_9 : block (radChecks 72 x72) 720 80 = true := radBlock_to_block 72 x72 720 80 (by decide +kernel)
theorem xr72_10 : block (radChecks 72 x72) 800 80 = true := radBlock_to_block 72 x72 800 80 (by decide +kernel)
theorem xr72_11 : block (radChecks 72 x72) 880 80 = true := radBlock_to_block 72 x72 880 80 (by decide +kernel)
theorem xr72_12 : block (radChecks 72 x72) 960 65 = true := radBlock_to_block 72 x72 960 65 (by decide +kernel)
theorem xr72 : radialOK (xcell 72) (read x72) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr72_0 xr72_1 rfl rfl) xr72_2 rfl rfl) xr72_3 rfl rfl) xr72_4 rfl rfl) xr72_5 rfl rfl) xr72_6 rfl rfl) xr72_7 rfl rfl) xr72_8 rfl rfl) xr72_9 rfl rfl) xr72_10 rfl rfl) xr72_11 rfl rfl) xr72_12 rfl rfl) (by decide +kernel)

def xv72 : PackedRows := xPacked 72
theorem xt72_0 : block (taylorOK (evenRows (read x72)) xv72) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 0 65 (by decide +kernel)
theorem xt72_1 : block (taylorOK (evenRows (read x72)) xv72) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 65 65 (by decide +kernel)
theorem xt72_2 : block (taylorOK (evenRows (read x72)) xv72) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 130 65 (by decide +kernel)
theorem xt72_3 : block (taylorOK (evenRows (read x72)) xv72) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 195 65 (by decide +kernel)
theorem xt72_4 : block (taylorOK (evenRows (read x72)) xv72) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 260 65 (by decide +kernel)
theorem xt72_5 : block (taylorOK (evenRows (read x72)) xv72) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 325 65 (by decide +kernel)
theorem xt72_6 : block (taylorOK (evenRows (read x72)) xv72) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 390 65 (by decide +kernel)
theorem xt72_7 : block (taylorOK (evenRows (read x72)) xv72) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x72 xv72 455 59 (by decide +kernel)
theorem xt72 : every (taylorOK (evenRows (read x72)) xv72) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt72_0 xt72_1 rfl rfl) xt72_2 rfl rfl) xt72_3 rfl rfl) xt72_4 rfl rfl) xt72_5 rfl rfl) xt72_6 rfl rfl) xt72_7 rfl rfl)
theorem xc72_0 : block (columnOK false false xv72 ws radial72) 0 1 = true := by decide +kernel
theorem xc72_1 : block (columnOK false false xv72 ws radial72) 1 1 = true := by decide +kernel
theorem xc72_2 : block (columnOK false false xv72 ws radial72) 2 1 = true := by decide +kernel
theorem xc72_3 : block (columnOK false false xv72 ws radial72) 3 1 = true := by decide +kernel
theorem xc72_4 : block (columnOK false false xv72 ws radial72) 4 1 = true := by decide +kernel
theorem xc72_5 : block (columnOK false false xv72 ws radial72) 5 1 = true := by decide +kernel
theorem xc72_6 : block (columnOK false false xv72 ws radial72) 6 1 = true := by decide +kernel
theorem xc72_7 : block (columnOK false false xv72 ws radial72) 7 1 = true := by decide +kernel
theorem xc72_8 : block (columnOK false false xv72 ws radial72) 8 1 = true := by decide +kernel
theorem xc72_9 : block (columnOK false false xv72 ws radial72) 9 1 = true := by decide +kernel
theorem xc72_10 : block (columnOK false false xv72 ws radial72) 10 1 = true := by decide +kernel
theorem xc72_11 : block (columnOK false false xv72 ws radial72) 11 1 = true := by decide +kernel
theorem xc72_12 : block (columnOK false false xv72 ws radial72) 12 1 = true := by decide +kernel
theorem xc72_13 : block (columnOK false false xv72 ws radial72) 13 1 = true := by decide +kernel
theorem xc72_14 : block (columnOK false false xv72 ws radial72) 14 1 = true := by decide +kernel
theorem xc72_15 : block (columnOK false false xv72 ws radial72) 15 1 = true := by decide +kernel
theorem xc72_16 : block (columnOK false false xv72 ws radial72) 16 1 = true := by decide +kernel
theorem xc72_17 : block (columnOK false false xv72 ws radial72) 17 1 = true := by decide +kernel
theorem xc72_18 : block (columnOK false false xv72 ws radial72) 18 1 = true := by decide +kernel
theorem xc72_19 : block (columnOK false false xv72 ws radial72) 19 1 = true := by decide +kernel
theorem xc72_20 : block (columnOK false false xv72 ws radial72) 20 1 = true := by decide +kernel
theorem xc72_21 : block (columnOK false false xv72 ws radial72) 21 1 = true := by decide +kernel
theorem xc72_22 : block (columnOK false false xv72 ws radial72) 22 1 = true := by decide +kernel
theorem xc72_23 : block (columnOK false false xv72 ws radial72) 23 1 = true := by decide +kernel
theorem xc72_24 : block (columnOK false false xv72 ws radial72) 24 1 = true := by decide +kernel
theorem xc72_25 : block (columnOK false false xv72 ws radial72) 25 1 = true := by decide +kernel
theorem xc72_26 : block (columnOK false false xv72 ws radial72) 26 1 = true := by decide +kernel
theorem xc72_27 : block (columnOK false false xv72 ws radial72) 27 1 = true := by decide +kernel
theorem xc72_28 : block (columnOK false false xv72 ws radial72) 28 1 = true := by decide +kernel
theorem xc72_29 : block (columnOK false false xv72 ws radial72) 29 1 = true := by decide +kernel
theorem xc72_30 : block (columnOK false false xv72 ws radial72) 30 1 = true := by decide +kernel
theorem xc72_31 : block (columnOK false false xv72 ws radial72) 31 1 = true := by decide +kernel
theorem xc72_32 : block (columnOK false false xv72 ws radial72) 32 1 = true := by decide +kernel
theorem xc72_33 : block (columnOK false false xv72 ws radial72) 33 1 = true := by decide +kernel
theorem xc72_34 : block (columnOK false false xv72 ws radial72) 34 1 = true := by decide +kernel
theorem xc72_35 : block (columnOK false false xv72 ws radial72) 35 1 = true := by decide +kernel
theorem xc72_36 : block (columnOK false false xv72 ws radial72) 36 1 = true := by decide +kernel
theorem xc72_37 : block (columnOK false false xv72 ws radial72) 37 1 = true := by decide +kernel
theorem xc72_38 : block (columnOK false false xv72 ws radial72) 38 1 = true := by decide +kernel
theorem xc72_39 : block (columnOK false false xv72 ws radial72) 39 1 = true := by decide +kernel
theorem xc72_40 : block (columnOK false false xv72 ws radial72) 40 1 = true := by decide +kernel
theorem xc72_41 : block (columnOK false false xv72 ws radial72) 41 1 = true := by decide +kernel
theorem xc72_42 : block (columnOK false false xv72 ws radial72) 42 1 = true := by decide +kernel
theorem xc72_43 : block (columnOK false false xv72 ws radial72) 43 1 = true := by decide +kernel
theorem xc72_44 : block (columnOK false false xv72 ws radial72) 44 1 = true := by decide +kernel
theorem xc72_45 : block (columnOK false false xv72 ws radial72) 45 1 = true := by decide +kernel
theorem xc72_46 : block (columnOK false false xv72 ws radial72) 46 1 = true := by decide +kernel
theorem xc72_47 : block (columnOK false false xv72 ws radial72) 47 1 = true := by decide +kernel
theorem xc72_48 : block (columnOK false false xv72 ws radial72) 48 1 = true := by decide +kernel
theorem xc72_49 : block (columnOK false false xv72 ws radial72) 49 1 = true := by decide +kernel
theorem xc72_50 : block (columnOK false false xv72 ws radial72) 50 1 = true := by decide +kernel
theorem xc72_51 : block (columnOK false false xv72 ws radial72) 51 1 = true := by decide +kernel
theorem xc72_52 : block (columnOK false false xv72 ws radial72) 52 1 = true := by decide +kernel
theorem xc72_53 : block (columnOK false false xv72 ws radial72) 53 1 = true := by decide +kernel
theorem xc72_54 : block (columnOK false false xv72 ws radial72) 54 1 = true := by decide +kernel
theorem xc72_55 : block (columnOK false false xv72 ws radial72) 55 1 = true := by decide +kernel
theorem xc72_56 : block (columnOK false false xv72 ws radial72) 56 1 = true := by decide +kernel
theorem xc72_57 : block (columnOK false false xv72 ws radial72) 57 1 = true := by decide +kernel
theorem xc72_58 : block (columnOK false false xv72 ws radial72) 58 1 = true := by decide +kernel
theorem xc72_59 : block (columnOK false false xv72 ws radial72) 59 1 = true := by decide +kernel
theorem xc72_60 : block (columnOK false false xv72 ws radial72) 60 1 = true := by decide +kernel
theorem xc72 : every (columnOK false false xv72 ws radial72) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc72_0 xc72_1 rfl rfl) xc72_2 rfl rfl) xc72_3 rfl rfl) xc72_4 rfl rfl) xc72_5 rfl rfl) xc72_6 rfl rfl) xc72_7 rfl rfl) xc72_8 rfl rfl) xc72_9 rfl rfl) xc72_10 rfl rfl) xc72_11 rfl rfl) xc72_12 rfl rfl) xc72_13 rfl rfl) xc72_14 rfl rfl) xc72_15 rfl rfl) xc72_16 rfl rfl) xc72_17 rfl rfl) xc72_18 rfl rfl) xc72_19 rfl rfl) xc72_20 rfl rfl) xc72_21 rfl rfl) xc72_22 rfl rfl) xc72_23 rfl rfl) xc72_24 rfl rfl) xc72_25 rfl rfl) xc72_26 rfl rfl) xc72_27 rfl rfl) xc72_28 rfl rfl) xc72_29 rfl rfl) xc72_30 rfl rfl) xc72_31 rfl rfl) xc72_32 rfl rfl) xc72_33 rfl rfl) xc72_34 rfl rfl) xc72_35 rfl rfl) xc72_36 rfl rfl) xc72_37 rfl rfl) xc72_38 rfl rfl) xc72_39 rfl rfl) xc72_40 rfl rfl) xc72_41 rfl rfl) xc72_42 rfl rfl) xc72_43 rfl rfl) xc72_44 rfl rfl) xc72_45 rfl rfl) xc72_46 rfl rfl) xc72_47 rfl rfl) xc72_48 rfl rfl) xc72_49 rfl rfl) xc72_50 rfl rfl) xc72_51 rfl rfl) xc72_52 rfl rfl) xc72_53 rfl rfl) xc72_54 rfl rfl) xc72_55 rfl rfl) xc72_56 rfl rfl) xc72_57 rfl rfl) xc72_58 rfl rfl) xc72_59 rfl rfl) xc72_60 rfl rfl)
theorem xl72 : link 514 false false (evenRows (read x72)) xv72 ws radial72 = true :=
  linkFull xt72 xc72 (by decide +kernel)
