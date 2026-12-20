import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x37 : Data := xTaylor 37
theorem xr37_0 : block (radChecks 37 x37) 0 80 = true := radBlock_to_block 37 x37 0 80 (by decide +kernel)
theorem xr37_1 : block (radChecks 37 x37) 80 80 = true := radBlock_to_block 37 x37 80 80 (by decide +kernel)
theorem xr37_2 : block (radChecks 37 x37) 160 80 = true := radBlock_to_block 37 x37 160 80 (by decide +kernel)
theorem xr37_3 : block (radChecks 37 x37) 240 80 = true := radBlock_to_block 37 x37 240 80 (by decide +kernel)
theorem xr37_4 : block (radChecks 37 x37) 320 80 = true := radBlock_to_block 37 x37 320 80 (by decide +kernel)
theorem xr37_5 : block (radChecks 37 x37) 400 80 = true := radBlock_to_block 37 x37 400 80 (by decide +kernel)
theorem xr37_6 : block (radChecks 37 x37) 480 80 = true := radBlock_to_block 37 x37 480 80 (by decide +kernel)
theorem xr37_7 : block (radChecks 37 x37) 560 80 = true := radBlock_to_block 37 x37 560 80 (by decide +kernel)
theorem xr37_8 : block (radChecks 37 x37) 640 80 = true := radBlock_to_block 37 x37 640 80 (by decide +kernel)
theorem xr37_9 : block (radChecks 37 x37) 720 80 = true := radBlock_to_block 37 x37 720 80 (by decide +kernel)
theorem xr37_10 : block (radChecks 37 x37) 800 80 = true := radBlock_to_block 37 x37 800 80 (by decide +kernel)
theorem xr37_11 : block (radChecks 37 x37) 880 80 = true := radBlock_to_block 37 x37 880 80 (by decide +kernel)
theorem xr37_12 : block (radChecks 37 x37) 960 65 = true := radBlock_to_block 37 x37 960 65 (by decide +kernel)
theorem xr37 : radialOK (xcell 37) (read x37) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr37_0 xr37_1 rfl rfl) xr37_2 rfl rfl) xr37_3 rfl rfl) xr37_4 rfl rfl) xr37_5 rfl rfl) xr37_6 rfl rfl) xr37_7 rfl rfl) xr37_8 rfl rfl) xr37_9 rfl rfl) xr37_10 rfl rfl) xr37_11 rfl rfl) xr37_12 rfl rfl) (by decide +kernel)

def xv37 : PackedRows := xPacked 37
theorem xt37_0 : block (taylorOK (evenRows (read x37)) xv37) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 0 65 (by decide +kernel)
theorem xt37_1 : block (taylorOK (evenRows (read x37)) xv37) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 65 65 (by decide +kernel)
theorem xt37_2 : block (taylorOK (evenRows (read x37)) xv37) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 130 65 (by decide +kernel)
theorem xt37_3 : block (taylorOK (evenRows (read x37)) xv37) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 195 65 (by decide +kernel)
theorem xt37_4 : block (taylorOK (evenRows (read x37)) xv37) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 260 65 (by decide +kernel)
theorem xt37_5 : block (taylorOK (evenRows (read x37)) xv37) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 325 65 (by decide +kernel)
theorem xt37_6 : block (taylorOK (evenRows (read x37)) xv37) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 390 65 (by decide +kernel)
theorem xt37_7 : block (taylorOK (evenRows (read x37)) xv37) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x37 xv37 455 59 (by decide +kernel)
theorem xt37 : every (taylorOK (evenRows (read x37)) xv37) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt37_0 xt37_1 rfl rfl) xt37_2 rfl rfl) xt37_3 rfl rfl) xt37_4 rfl rfl) xt37_5 rfl rfl) xt37_6 rfl rfl) xt37_7 rfl rfl)
theorem xc37_0 : block (columnOK false false xv37 ws radial37) 0 1 = true := by decide +kernel
theorem xc37_1 : block (columnOK false false xv37 ws radial37) 1 1 = true := by decide +kernel
theorem xc37_2 : block (columnOK false false xv37 ws radial37) 2 1 = true := by decide +kernel
theorem xc37_3 : block (columnOK false false xv37 ws radial37) 3 1 = true := by decide +kernel
theorem xc37_4 : block (columnOK false false xv37 ws radial37) 4 1 = true := by decide +kernel
theorem xc37_5 : block (columnOK false false xv37 ws radial37) 5 1 = true := by decide +kernel
theorem xc37_6 : block (columnOK false false xv37 ws radial37) 6 1 = true := by decide +kernel
theorem xc37_7 : block (columnOK false false xv37 ws radial37) 7 1 = true := by decide +kernel
theorem xc37_8 : block (columnOK false false xv37 ws radial37) 8 1 = true := by decide +kernel
theorem xc37_9 : block (columnOK false false xv37 ws radial37) 9 1 = true := by decide +kernel
theorem xc37_10 : block (columnOK false false xv37 ws radial37) 10 1 = true := by decide +kernel
theorem xc37_11 : block (columnOK false false xv37 ws radial37) 11 1 = true := by decide +kernel
theorem xc37_12 : block (columnOK false false xv37 ws radial37) 12 1 = true := by decide +kernel
theorem xc37_13 : block (columnOK false false xv37 ws radial37) 13 1 = true := by decide +kernel
theorem xc37_14 : block (columnOK false false xv37 ws radial37) 14 1 = true := by decide +kernel
theorem xc37_15 : block (columnOK false false xv37 ws radial37) 15 1 = true := by decide +kernel
theorem xc37_16 : block (columnOK false false xv37 ws radial37) 16 1 = true := by decide +kernel
theorem xc37_17 : block (columnOK false false xv37 ws radial37) 17 1 = true := by decide +kernel
theorem xc37_18 : block (columnOK false false xv37 ws radial37) 18 1 = true := by decide +kernel
theorem xc37_19 : block (columnOK false false xv37 ws radial37) 19 1 = true := by decide +kernel
theorem xc37_20 : block (columnOK false false xv37 ws radial37) 20 1 = true := by decide +kernel
theorem xc37_21 : block (columnOK false false xv37 ws radial37) 21 1 = true := by decide +kernel
theorem xc37_22 : block (columnOK false false xv37 ws radial37) 22 1 = true := by decide +kernel
theorem xc37_23 : block (columnOK false false xv37 ws radial37) 23 1 = true := by decide +kernel
theorem xc37_24 : block (columnOK false false xv37 ws radial37) 24 1 = true := by decide +kernel
theorem xc37_25 : block (columnOK false false xv37 ws radial37) 25 1 = true := by decide +kernel
theorem xc37_26 : block (columnOK false false xv37 ws radial37) 26 1 = true := by decide +kernel
theorem xc37_27 : block (columnOK false false xv37 ws radial37) 27 1 = true := by decide +kernel
theorem xc37_28 : block (columnOK false false xv37 ws radial37) 28 1 = true := by decide +kernel
theorem xc37_29 : block (columnOK false false xv37 ws radial37) 29 1 = true := by decide +kernel
theorem xc37_30 : block (columnOK false false xv37 ws radial37) 30 1 = true := by decide +kernel
theorem xc37_31 : block (columnOK false false xv37 ws radial37) 31 1 = true := by decide +kernel
theorem xc37_32 : block (columnOK false false xv37 ws radial37) 32 1 = true := by decide +kernel
theorem xc37_33 : block (columnOK false false xv37 ws radial37) 33 1 = true := by decide +kernel
theorem xc37_34 : block (columnOK false false xv37 ws radial37) 34 1 = true := by decide +kernel
theorem xc37_35 : block (columnOK false false xv37 ws radial37) 35 1 = true := by decide +kernel
theorem xc37_36 : block (columnOK false false xv37 ws radial37) 36 1 = true := by decide +kernel
theorem xc37_37 : block (columnOK false false xv37 ws radial37) 37 1 = true := by decide +kernel
theorem xc37_38 : block (columnOK false false xv37 ws radial37) 38 1 = true := by decide +kernel
theorem xc37_39 : block (columnOK false false xv37 ws radial37) 39 1 = true := by decide +kernel
theorem xc37_40 : block (columnOK false false xv37 ws radial37) 40 1 = true := by decide +kernel
theorem xc37_41 : block (columnOK false false xv37 ws radial37) 41 1 = true := by decide +kernel
theorem xc37_42 : block (columnOK false false xv37 ws radial37) 42 1 = true := by decide +kernel
theorem xc37_43 : block (columnOK false false xv37 ws radial37) 43 1 = true := by decide +kernel
theorem xc37_44 : block (columnOK false false xv37 ws radial37) 44 1 = true := by decide +kernel
theorem xc37_45 : block (columnOK false false xv37 ws radial37) 45 1 = true := by decide +kernel
theorem xc37_46 : block (columnOK false false xv37 ws radial37) 46 1 = true := by decide +kernel
theorem xc37_47 : block (columnOK false false xv37 ws radial37) 47 1 = true := by decide +kernel
theorem xc37_48 : block (columnOK false false xv37 ws radial37) 48 1 = true := by decide +kernel
theorem xc37_49 : block (columnOK false false xv37 ws radial37) 49 1 = true := by decide +kernel
theorem xc37_50 : block (columnOK false false xv37 ws radial37) 50 1 = true := by decide +kernel
theorem xc37_51 : block (columnOK false false xv37 ws radial37) 51 1 = true := by decide +kernel
theorem xc37_52 : block (columnOK false false xv37 ws radial37) 52 1 = true := by decide +kernel
theorem xc37_53 : block (columnOK false false xv37 ws radial37) 53 1 = true := by decide +kernel
theorem xc37_54 : block (columnOK false false xv37 ws radial37) 54 1 = true := by decide +kernel
theorem xc37_55 : block (columnOK false false xv37 ws radial37) 55 1 = true := by decide +kernel
theorem xc37_56 : block (columnOK false false xv37 ws radial37) 56 1 = true := by decide +kernel
theorem xc37_57 : block (columnOK false false xv37 ws radial37) 57 1 = true := by decide +kernel
theorem xc37_58 : block (columnOK false false xv37 ws radial37) 58 1 = true := by decide +kernel
theorem xc37_59 : block (columnOK false false xv37 ws radial37) 59 1 = true := by decide +kernel
theorem xc37_60 : block (columnOK false false xv37 ws radial37) 60 1 = true := by decide +kernel
theorem xc37 : every (columnOK false false xv37 ws radial37) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc37_0 xc37_1 rfl rfl) xc37_2 rfl rfl) xc37_3 rfl rfl) xc37_4 rfl rfl) xc37_5 rfl rfl) xc37_6 rfl rfl) xc37_7 rfl rfl) xc37_8 rfl rfl) xc37_9 rfl rfl) xc37_10 rfl rfl) xc37_11 rfl rfl) xc37_12 rfl rfl) xc37_13 rfl rfl) xc37_14 rfl rfl) xc37_15 rfl rfl) xc37_16 rfl rfl) xc37_17 rfl rfl) xc37_18 rfl rfl) xc37_19 rfl rfl) xc37_20 rfl rfl) xc37_21 rfl rfl) xc37_22 rfl rfl) xc37_23 rfl rfl) xc37_24 rfl rfl) xc37_25 rfl rfl) xc37_26 rfl rfl) xc37_27 rfl rfl) xc37_28 rfl rfl) xc37_29 rfl rfl) xc37_30 rfl rfl) xc37_31 rfl rfl) xc37_32 rfl rfl) xc37_33 rfl rfl) xc37_34 rfl rfl) xc37_35 rfl rfl) xc37_36 rfl rfl) xc37_37 rfl rfl) xc37_38 rfl rfl) xc37_39 rfl rfl) xc37_40 rfl rfl) xc37_41 rfl rfl) xc37_42 rfl rfl) xc37_43 rfl rfl) xc37_44 rfl rfl) xc37_45 rfl rfl) xc37_46 rfl rfl) xc37_47 rfl rfl) xc37_48 rfl rfl) xc37_49 rfl rfl) xc37_50 rfl rfl) xc37_51 rfl rfl) xc37_52 rfl rfl) xc37_53 rfl rfl) xc37_54 rfl rfl) xc37_55 rfl rfl) xc37_56 rfl rfl) xc37_57 rfl rfl) xc37_58 rfl rfl) xc37_59 rfl rfl) xc37_60 rfl rfl)
theorem xl37 : link 514 false false (evenRows (read x37)) xv37 ws radial37 = true :=
  linkFull xt37 xc37 (by decide +kernel)
