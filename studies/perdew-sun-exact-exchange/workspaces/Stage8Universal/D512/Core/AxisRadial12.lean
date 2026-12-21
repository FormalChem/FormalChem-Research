import Stage8Universal.D512.Core.AxesD512_12
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x12 : Data := xTaylor 12
theorem xr12_0 : block (radChecks 12 x12) 0 80 = true := radBlock_to_block 12 x12 0 80 (by decide +kernel)
theorem xr12_1 : block (radChecks 12 x12) 80 80 = true := radBlock_to_block 12 x12 80 80 (by decide +kernel)
theorem xr12_2 : block (radChecks 12 x12) 160 80 = true := radBlock_to_block 12 x12 160 80 (by decide +kernel)
theorem xr12_3 : block (radChecks 12 x12) 240 80 = true := radBlock_to_block 12 x12 240 80 (by decide +kernel)
theorem xr12_4 : block (radChecks 12 x12) 320 80 = true := radBlock_to_block 12 x12 320 80 (by decide +kernel)
theorem xr12_5 : block (radChecks 12 x12) 400 80 = true := radBlock_to_block 12 x12 400 80 (by decide +kernel)
theorem xr12_6 : block (radChecks 12 x12) 480 80 = true := radBlock_to_block 12 x12 480 80 (by decide +kernel)
theorem xr12_7 : block (radChecks 12 x12) 560 80 = true := radBlock_to_block 12 x12 560 80 (by decide +kernel)
theorem xr12_8 : block (radChecks 12 x12) 640 80 = true := radBlock_to_block 12 x12 640 80 (by decide +kernel)
theorem xr12_9 : block (radChecks 12 x12) 720 80 = true := radBlock_to_block 12 x12 720 80 (by decide +kernel)
theorem xr12_10 : block (radChecks 12 x12) 800 80 = true := radBlock_to_block 12 x12 800 80 (by decide +kernel)
theorem xr12_11 : block (radChecks 12 x12) 880 80 = true := radBlock_to_block 12 x12 880 80 (by decide +kernel)
theorem xr12_12 : block (radChecks 12 x12) 960 65 = true := radBlock_to_block 12 x12 960 65 (by decide +kernel)
theorem xr12 : radialOK (xcell 12) (read x12) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr12_0 xr12_1 rfl rfl) xr12_2 rfl rfl) xr12_3 rfl rfl) xr12_4 rfl rfl) xr12_5 rfl rfl) xr12_6 rfl rfl) xr12_7 rfl rfl) xr12_8 rfl rfl) xr12_9 rfl rfl) xr12_10 rfl rfl) xr12_11 rfl rfl) xr12_12 rfl rfl) (by decide +kernel)

def xv12 : PackedRows := xPacked 12
theorem xt12_0 : block (taylorOK (evenRows (read x12)) xv12) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 0 65 (by decide +kernel)
theorem xt12_1 : block (taylorOK (evenRows (read x12)) xv12) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 65 65 (by decide +kernel)
theorem xt12_2 : block (taylorOK (evenRows (read x12)) xv12) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 130 65 (by decide +kernel)
theorem xt12_3 : block (taylorOK (evenRows (read x12)) xv12) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 195 65 (by decide +kernel)
theorem xt12_4 : block (taylorOK (evenRows (read x12)) xv12) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 260 65 (by decide +kernel)
theorem xt12_5 : block (taylorOK (evenRows (read x12)) xv12) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 325 65 (by decide +kernel)
theorem xt12_6 : block (taylorOK (evenRows (read x12)) xv12) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 390 65 (by decide +kernel)
theorem xt12_7 : block (taylorOK (evenRows (read x12)) xv12) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x12 xv12 455 59 (by decide +kernel)
theorem xt12 : every (taylorOK (evenRows (read x12)) xv12) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt12_0 xt12_1 rfl rfl) xt12_2 rfl rfl) xt12_3 rfl rfl) xt12_4 rfl rfl) xt12_5 rfl rfl) xt12_6 rfl rfl) xt12_7 rfl rfl)
theorem xc12_0 : block (columnOK false false xv12 ws radial12) 0 1 = true := by decide +kernel
theorem xc12_1 : block (columnOK false false xv12 ws radial12) 1 1 = true := by decide +kernel
theorem xc12_2 : block (columnOK false false xv12 ws radial12) 2 1 = true := by decide +kernel
theorem xc12_3 : block (columnOK false false xv12 ws radial12) 3 1 = true := by decide +kernel
theorem xc12_4 : block (columnOK false false xv12 ws radial12) 4 1 = true := by decide +kernel
theorem xc12_5 : block (columnOK false false xv12 ws radial12) 5 1 = true := by decide +kernel
theorem xc12_6 : block (columnOK false false xv12 ws radial12) 6 1 = true := by decide +kernel
theorem xc12_7 : block (columnOK false false xv12 ws radial12) 7 1 = true := by decide +kernel
theorem xc12_8 : block (columnOK false false xv12 ws radial12) 8 1 = true := by decide +kernel
theorem xc12_9 : block (columnOK false false xv12 ws radial12) 9 1 = true := by decide +kernel
theorem xc12_10 : block (columnOK false false xv12 ws radial12) 10 1 = true := by decide +kernel
theorem xc12_11 : block (columnOK false false xv12 ws radial12) 11 1 = true := by decide +kernel
theorem xc12_12 : block (columnOK false false xv12 ws radial12) 12 1 = true := by decide +kernel
theorem xc12_13 : block (columnOK false false xv12 ws radial12) 13 1 = true := by decide +kernel
theorem xc12_14 : block (columnOK false false xv12 ws radial12) 14 1 = true := by decide +kernel
theorem xc12_15 : block (columnOK false false xv12 ws radial12) 15 1 = true := by decide +kernel
theorem xc12_16 : block (columnOK false false xv12 ws radial12) 16 1 = true := by decide +kernel
theorem xc12_17 : block (columnOK false false xv12 ws radial12) 17 1 = true := by decide +kernel
theorem xc12_18 : block (columnOK false false xv12 ws radial12) 18 1 = true := by decide +kernel
theorem xc12_19 : block (columnOK false false xv12 ws radial12) 19 1 = true := by decide +kernel
theorem xc12_20 : block (columnOK false false xv12 ws radial12) 20 1 = true := by decide +kernel
theorem xc12_21 : block (columnOK false false xv12 ws radial12) 21 1 = true := by decide +kernel
theorem xc12_22 : block (columnOK false false xv12 ws radial12) 22 1 = true := by decide +kernel
theorem xc12_23 : block (columnOK false false xv12 ws radial12) 23 1 = true := by decide +kernel
theorem xc12_24 : block (columnOK false false xv12 ws radial12) 24 1 = true := by decide +kernel
theorem xc12_25 : block (columnOK false false xv12 ws radial12) 25 1 = true := by decide +kernel
theorem xc12_26 : block (columnOK false false xv12 ws radial12) 26 1 = true := by decide +kernel
theorem xc12_27 : block (columnOK false false xv12 ws radial12) 27 1 = true := by decide +kernel
theorem xc12_28 : block (columnOK false false xv12 ws radial12) 28 1 = true := by decide +kernel
theorem xc12_29 : block (columnOK false false xv12 ws radial12) 29 1 = true := by decide +kernel
theorem xc12_30 : block (columnOK false false xv12 ws radial12) 30 1 = true := by decide +kernel
theorem xc12_31 : block (columnOK false false xv12 ws radial12) 31 1 = true := by decide +kernel
theorem xc12_32 : block (columnOK false false xv12 ws radial12) 32 1 = true := by decide +kernel
theorem xc12_33 : block (columnOK false false xv12 ws radial12) 33 1 = true := by decide +kernel
theorem xc12_34 : block (columnOK false false xv12 ws radial12) 34 1 = true := by decide +kernel
theorem xc12_35 : block (columnOK false false xv12 ws radial12) 35 1 = true := by decide +kernel
theorem xc12_36 : block (columnOK false false xv12 ws radial12) 36 1 = true := by decide +kernel
theorem xc12_37 : block (columnOK false false xv12 ws radial12) 37 1 = true := by decide +kernel
theorem xc12_38 : block (columnOK false false xv12 ws radial12) 38 1 = true := by decide +kernel
theorem xc12_39 : block (columnOK false false xv12 ws radial12) 39 1 = true := by decide +kernel
theorem xc12_40 : block (columnOK false false xv12 ws radial12) 40 1 = true := by decide +kernel
theorem xc12_41 : block (columnOK false false xv12 ws radial12) 41 1 = true := by decide +kernel
theorem xc12_42 : block (columnOK false false xv12 ws radial12) 42 1 = true := by decide +kernel
theorem xc12_43 : block (columnOK false false xv12 ws radial12) 43 1 = true := by decide +kernel
theorem xc12_44 : block (columnOK false false xv12 ws radial12) 44 1 = true := by decide +kernel
theorem xc12_45 : block (columnOK false false xv12 ws radial12) 45 1 = true := by decide +kernel
theorem xc12_46 : block (columnOK false false xv12 ws radial12) 46 1 = true := by decide +kernel
theorem xc12_47 : block (columnOK false false xv12 ws radial12) 47 1 = true := by decide +kernel
theorem xc12_48 : block (columnOK false false xv12 ws radial12) 48 1 = true := by decide +kernel
theorem xc12_49 : block (columnOK false false xv12 ws radial12) 49 1 = true := by decide +kernel
theorem xc12_50 : block (columnOK false false xv12 ws radial12) 50 1 = true := by decide +kernel
theorem xc12_51 : block (columnOK false false xv12 ws radial12) 51 1 = true := by decide +kernel
theorem xc12_52 : block (columnOK false false xv12 ws radial12) 52 1 = true := by decide +kernel
theorem xc12_53 : block (columnOK false false xv12 ws radial12) 53 1 = true := by decide +kernel
theorem xc12_54 : block (columnOK false false xv12 ws radial12) 54 1 = true := by decide +kernel
theorem xc12_55 : block (columnOK false false xv12 ws radial12) 55 1 = true := by decide +kernel
theorem xc12_56 : block (columnOK false false xv12 ws radial12) 56 1 = true := by decide +kernel
theorem xc12_57 : block (columnOK false false xv12 ws radial12) 57 1 = true := by decide +kernel
theorem xc12_58 : block (columnOK false false xv12 ws radial12) 58 1 = true := by decide +kernel
theorem xc12_59 : block (columnOK false false xv12 ws radial12) 59 1 = true := by decide +kernel
theorem xc12_60 : block (columnOK false false xv12 ws radial12) 60 1 = true := by decide +kernel
theorem xc12 : every (columnOK false false xv12 ws radial12) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc12_0 xc12_1 rfl rfl) xc12_2 rfl rfl) xc12_3 rfl rfl) xc12_4 rfl rfl) xc12_5 rfl rfl) xc12_6 rfl rfl) xc12_7 rfl rfl) xc12_8 rfl rfl) xc12_9 rfl rfl) xc12_10 rfl rfl) xc12_11 rfl rfl) xc12_12 rfl rfl) xc12_13 rfl rfl) xc12_14 rfl rfl) xc12_15 rfl rfl) xc12_16 rfl rfl) xc12_17 rfl rfl) xc12_18 rfl rfl) xc12_19 rfl rfl) xc12_20 rfl rfl) xc12_21 rfl rfl) xc12_22 rfl rfl) xc12_23 rfl rfl) xc12_24 rfl rfl) xc12_25 rfl rfl) xc12_26 rfl rfl) xc12_27 rfl rfl) xc12_28 rfl rfl) xc12_29 rfl rfl) xc12_30 rfl rfl) xc12_31 rfl rfl) xc12_32 rfl rfl) xc12_33 rfl rfl) xc12_34 rfl rfl) xc12_35 rfl rfl) xc12_36 rfl rfl) xc12_37 rfl rfl) xc12_38 rfl rfl) xc12_39 rfl rfl) xc12_40 rfl rfl) xc12_41 rfl rfl) xc12_42 rfl rfl) xc12_43 rfl rfl) xc12_44 rfl rfl) xc12_45 rfl rfl) xc12_46 rfl rfl) xc12_47 rfl rfl) xc12_48 rfl rfl) xc12_49 rfl rfl) xc12_50 rfl rfl) xc12_51 rfl rfl) xc12_52 rfl rfl) xc12_53 rfl rfl) xc12_54 rfl rfl) xc12_55 rfl rfl) xc12_56 rfl rfl) xc12_57 rfl rfl) xc12_58 rfl rfl) xc12_59 rfl rfl) xc12_60 rfl rfl)
theorem xl12 : link 514 false false (evenRows (read x12)) xv12 ws radial12 = true :=
  linkFull xt12 xc12 (by decide +kernel)
