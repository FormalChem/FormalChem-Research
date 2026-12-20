import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x69 : Data := xTaylor 69
theorem xr69_0 : block (radChecks 69 x69) 0 80 = true := radBlock_to_block 69 x69 0 80 (by decide +kernel)
theorem xr69_1 : block (radChecks 69 x69) 80 80 = true := radBlock_to_block 69 x69 80 80 (by decide +kernel)
theorem xr69_2 : block (radChecks 69 x69) 160 80 = true := radBlock_to_block 69 x69 160 80 (by decide +kernel)
theorem xr69_3 : block (radChecks 69 x69) 240 80 = true := radBlock_to_block 69 x69 240 80 (by decide +kernel)
theorem xr69_4 : block (radChecks 69 x69) 320 80 = true := radBlock_to_block 69 x69 320 80 (by decide +kernel)
theorem xr69_5 : block (radChecks 69 x69) 400 80 = true := radBlock_to_block 69 x69 400 80 (by decide +kernel)
theorem xr69_6 : block (radChecks 69 x69) 480 80 = true := radBlock_to_block 69 x69 480 80 (by decide +kernel)
theorem xr69_7 : block (radChecks 69 x69) 560 80 = true := radBlock_to_block 69 x69 560 80 (by decide +kernel)
theorem xr69_8 : block (radChecks 69 x69) 640 80 = true := radBlock_to_block 69 x69 640 80 (by decide +kernel)
theorem xr69_9 : block (radChecks 69 x69) 720 80 = true := radBlock_to_block 69 x69 720 80 (by decide +kernel)
theorem xr69_10 : block (radChecks 69 x69) 800 80 = true := radBlock_to_block 69 x69 800 80 (by decide +kernel)
theorem xr69_11 : block (radChecks 69 x69) 880 80 = true := radBlock_to_block 69 x69 880 80 (by decide +kernel)
theorem xr69_12 : block (radChecks 69 x69) 960 65 = true := radBlock_to_block 69 x69 960 65 (by decide +kernel)
theorem xr69 : radialOK (xcell 69) (read x69) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr69_0 xr69_1 rfl rfl) xr69_2 rfl rfl) xr69_3 rfl rfl) xr69_4 rfl rfl) xr69_5 rfl rfl) xr69_6 rfl rfl) xr69_7 rfl rfl) xr69_8 rfl rfl) xr69_9 rfl rfl) xr69_10 rfl rfl) xr69_11 rfl rfl) xr69_12 rfl rfl) (by decide +kernel)

def xv69 : PackedRows := xPacked 69
theorem xt69_0 : block (taylorOK (evenRows (read x69)) xv69) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 0 65 (by decide +kernel)
theorem xt69_1 : block (taylorOK (evenRows (read x69)) xv69) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 65 65 (by decide +kernel)
theorem xt69_2 : block (taylorOK (evenRows (read x69)) xv69) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 130 65 (by decide +kernel)
theorem xt69_3 : block (taylorOK (evenRows (read x69)) xv69) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 195 65 (by decide +kernel)
theorem xt69_4 : block (taylorOK (evenRows (read x69)) xv69) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 260 65 (by decide +kernel)
theorem xt69_5 : block (taylorOK (evenRows (read x69)) xv69) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 325 65 (by decide +kernel)
theorem xt69_6 : block (taylorOK (evenRows (read x69)) xv69) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 390 65 (by decide +kernel)
theorem xt69_7 : block (taylorOK (evenRows (read x69)) xv69) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x69 xv69 455 59 (by decide +kernel)
theorem xt69 : every (taylorOK (evenRows (read x69)) xv69) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt69_0 xt69_1 rfl rfl) xt69_2 rfl rfl) xt69_3 rfl rfl) xt69_4 rfl rfl) xt69_5 rfl rfl) xt69_6 rfl rfl) xt69_7 rfl rfl)
theorem xc69_0 : block (columnOK false false xv69 ws radial69) 0 1 = true := by decide +kernel
theorem xc69_1 : block (columnOK false false xv69 ws radial69) 1 1 = true := by decide +kernel
theorem xc69_2 : block (columnOK false false xv69 ws radial69) 2 1 = true := by decide +kernel
theorem xc69_3 : block (columnOK false false xv69 ws radial69) 3 1 = true := by decide +kernel
theorem xc69_4 : block (columnOK false false xv69 ws radial69) 4 1 = true := by decide +kernel
theorem xc69_5 : block (columnOK false false xv69 ws radial69) 5 1 = true := by decide +kernel
theorem xc69_6 : block (columnOK false false xv69 ws radial69) 6 1 = true := by decide +kernel
theorem xc69_7 : block (columnOK false false xv69 ws radial69) 7 1 = true := by decide +kernel
theorem xc69_8 : block (columnOK false false xv69 ws radial69) 8 1 = true := by decide +kernel
theorem xc69_9 : block (columnOK false false xv69 ws radial69) 9 1 = true := by decide +kernel
theorem xc69_10 : block (columnOK false false xv69 ws radial69) 10 1 = true := by decide +kernel
theorem xc69_11 : block (columnOK false false xv69 ws radial69) 11 1 = true := by decide +kernel
theorem xc69_12 : block (columnOK false false xv69 ws radial69) 12 1 = true := by decide +kernel
theorem xc69_13 : block (columnOK false false xv69 ws radial69) 13 1 = true := by decide +kernel
theorem xc69_14 : block (columnOK false false xv69 ws radial69) 14 1 = true := by decide +kernel
theorem xc69_15 : block (columnOK false false xv69 ws radial69) 15 1 = true := by decide +kernel
theorem xc69_16 : block (columnOK false false xv69 ws radial69) 16 1 = true := by decide +kernel
theorem xc69_17 : block (columnOK false false xv69 ws radial69) 17 1 = true := by decide +kernel
theorem xc69_18 : block (columnOK false false xv69 ws radial69) 18 1 = true := by decide +kernel
theorem xc69_19 : block (columnOK false false xv69 ws radial69) 19 1 = true := by decide +kernel
theorem xc69_20 : block (columnOK false false xv69 ws radial69) 20 1 = true := by decide +kernel
theorem xc69_21 : block (columnOK false false xv69 ws radial69) 21 1 = true := by decide +kernel
theorem xc69_22 : block (columnOK false false xv69 ws radial69) 22 1 = true := by decide +kernel
theorem xc69_23 : block (columnOK false false xv69 ws radial69) 23 1 = true := by decide +kernel
theorem xc69_24 : block (columnOK false false xv69 ws radial69) 24 1 = true := by decide +kernel
theorem xc69_25 : block (columnOK false false xv69 ws radial69) 25 1 = true := by decide +kernel
theorem xc69_26 : block (columnOK false false xv69 ws radial69) 26 1 = true := by decide +kernel
theorem xc69_27 : block (columnOK false false xv69 ws radial69) 27 1 = true := by decide +kernel
theorem xc69_28 : block (columnOK false false xv69 ws radial69) 28 1 = true := by decide +kernel
theorem xc69_29 : block (columnOK false false xv69 ws radial69) 29 1 = true := by decide +kernel
theorem xc69_30 : block (columnOK false false xv69 ws radial69) 30 1 = true := by decide +kernel
theorem xc69_31 : block (columnOK false false xv69 ws radial69) 31 1 = true := by decide +kernel
theorem xc69_32 : block (columnOK false false xv69 ws radial69) 32 1 = true := by decide +kernel
theorem xc69_33 : block (columnOK false false xv69 ws radial69) 33 1 = true := by decide +kernel
theorem xc69_34 : block (columnOK false false xv69 ws radial69) 34 1 = true := by decide +kernel
theorem xc69_35 : block (columnOK false false xv69 ws radial69) 35 1 = true := by decide +kernel
theorem xc69_36 : block (columnOK false false xv69 ws radial69) 36 1 = true := by decide +kernel
theorem xc69_37 : block (columnOK false false xv69 ws radial69) 37 1 = true := by decide +kernel
theorem xc69_38 : block (columnOK false false xv69 ws radial69) 38 1 = true := by decide +kernel
theorem xc69_39 : block (columnOK false false xv69 ws radial69) 39 1 = true := by decide +kernel
theorem xc69_40 : block (columnOK false false xv69 ws radial69) 40 1 = true := by decide +kernel
theorem xc69_41 : block (columnOK false false xv69 ws radial69) 41 1 = true := by decide +kernel
theorem xc69_42 : block (columnOK false false xv69 ws radial69) 42 1 = true := by decide +kernel
theorem xc69_43 : block (columnOK false false xv69 ws radial69) 43 1 = true := by decide +kernel
theorem xc69_44 : block (columnOK false false xv69 ws radial69) 44 1 = true := by decide +kernel
theorem xc69_45 : block (columnOK false false xv69 ws radial69) 45 1 = true := by decide +kernel
theorem xc69_46 : block (columnOK false false xv69 ws radial69) 46 1 = true := by decide +kernel
theorem xc69_47 : block (columnOK false false xv69 ws radial69) 47 1 = true := by decide +kernel
theorem xc69_48 : block (columnOK false false xv69 ws radial69) 48 1 = true := by decide +kernel
theorem xc69_49 : block (columnOK false false xv69 ws radial69) 49 1 = true := by decide +kernel
theorem xc69_50 : block (columnOK false false xv69 ws radial69) 50 1 = true := by decide +kernel
theorem xc69_51 : block (columnOK false false xv69 ws radial69) 51 1 = true := by decide +kernel
theorem xc69_52 : block (columnOK false false xv69 ws radial69) 52 1 = true := by decide +kernel
theorem xc69_53 : block (columnOK false false xv69 ws radial69) 53 1 = true := by decide +kernel
theorem xc69_54 : block (columnOK false false xv69 ws radial69) 54 1 = true := by decide +kernel
theorem xc69_55 : block (columnOK false false xv69 ws radial69) 55 1 = true := by decide +kernel
theorem xc69_56 : block (columnOK false false xv69 ws radial69) 56 1 = true := by decide +kernel
theorem xc69_57 : block (columnOK false false xv69 ws radial69) 57 1 = true := by decide +kernel
theorem xc69_58 : block (columnOK false false xv69 ws radial69) 58 1 = true := by decide +kernel
theorem xc69_59 : block (columnOK false false xv69 ws radial69) 59 1 = true := by decide +kernel
theorem xc69_60 : block (columnOK false false xv69 ws radial69) 60 1 = true := by decide +kernel
theorem xc69 : every (columnOK false false xv69 ws radial69) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc69_0 xc69_1 rfl rfl) xc69_2 rfl rfl) xc69_3 rfl rfl) xc69_4 rfl rfl) xc69_5 rfl rfl) xc69_6 rfl rfl) xc69_7 rfl rfl) xc69_8 rfl rfl) xc69_9 rfl rfl) xc69_10 rfl rfl) xc69_11 rfl rfl) xc69_12 rfl rfl) xc69_13 rfl rfl) xc69_14 rfl rfl) xc69_15 rfl rfl) xc69_16 rfl rfl) xc69_17 rfl rfl) xc69_18 rfl rfl) xc69_19 rfl rfl) xc69_20 rfl rfl) xc69_21 rfl rfl) xc69_22 rfl rfl) xc69_23 rfl rfl) xc69_24 rfl rfl) xc69_25 rfl rfl) xc69_26 rfl rfl) xc69_27 rfl rfl) xc69_28 rfl rfl) xc69_29 rfl rfl) xc69_30 rfl rfl) xc69_31 rfl rfl) xc69_32 rfl rfl) xc69_33 rfl rfl) xc69_34 rfl rfl) xc69_35 rfl rfl) xc69_36 rfl rfl) xc69_37 rfl rfl) xc69_38 rfl rfl) xc69_39 rfl rfl) xc69_40 rfl rfl) xc69_41 rfl rfl) xc69_42 rfl rfl) xc69_43 rfl rfl) xc69_44 rfl rfl) xc69_45 rfl rfl) xc69_46 rfl rfl) xc69_47 rfl rfl) xc69_48 rfl rfl) xc69_49 rfl rfl) xc69_50 rfl rfl) xc69_51 rfl rfl) xc69_52 rfl rfl) xc69_53 rfl rfl) xc69_54 rfl rfl) xc69_55 rfl rfl) xc69_56 rfl rfl) xc69_57 rfl rfl) xc69_58 rfl rfl) xc69_59 rfl rfl) xc69_60 rfl rfl)
theorem xl69 : link 514 false false (evenRows (read x69)) xv69 ws radial69 = true :=
  linkFull xt69 xc69 (by decide +kernel)
