import Stage8Universal.D512.Core.AxesD512_24
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x24 : Data := xTaylor 24
theorem xr24_0 : block (radChecks 24 x24) 0 80 = true := radBlock_to_block 24 x24 0 80 (by decide +kernel)
theorem xr24_1 : block (radChecks 24 x24) 80 80 = true := radBlock_to_block 24 x24 80 80 (by decide +kernel)
theorem xr24_2 : block (radChecks 24 x24) 160 80 = true := radBlock_to_block 24 x24 160 80 (by decide +kernel)
theorem xr24_3 : block (radChecks 24 x24) 240 80 = true := radBlock_to_block 24 x24 240 80 (by decide +kernel)
theorem xr24_4 : block (radChecks 24 x24) 320 80 = true := radBlock_to_block 24 x24 320 80 (by decide +kernel)
theorem xr24_5 : block (radChecks 24 x24) 400 80 = true := radBlock_to_block 24 x24 400 80 (by decide +kernel)
theorem xr24_6 : block (radChecks 24 x24) 480 80 = true := radBlock_to_block 24 x24 480 80 (by decide +kernel)
theorem xr24_7 : block (radChecks 24 x24) 560 80 = true := radBlock_to_block 24 x24 560 80 (by decide +kernel)
theorem xr24_8 : block (radChecks 24 x24) 640 80 = true := radBlock_to_block 24 x24 640 80 (by decide +kernel)
theorem xr24_9 : block (radChecks 24 x24) 720 80 = true := radBlock_to_block 24 x24 720 80 (by decide +kernel)
theorem xr24_10 : block (radChecks 24 x24) 800 80 = true := radBlock_to_block 24 x24 800 80 (by decide +kernel)
theorem xr24_11 : block (radChecks 24 x24) 880 80 = true := radBlock_to_block 24 x24 880 80 (by decide +kernel)
theorem xr24_12 : block (radChecks 24 x24) 960 65 = true := radBlock_to_block 24 x24 960 65 (by decide +kernel)
theorem xr24 : radialOK (xcell 24) (read x24) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr24_0 xr24_1 rfl rfl) xr24_2 rfl rfl) xr24_3 rfl rfl) xr24_4 rfl rfl) xr24_5 rfl rfl) xr24_6 rfl rfl) xr24_7 rfl rfl) xr24_8 rfl rfl) xr24_9 rfl rfl) xr24_10 rfl rfl) xr24_11 rfl rfl) xr24_12 rfl rfl) (by decide +kernel)

def xv24 : PackedRows := xPacked 24
theorem xt24_0 : block (taylorOK (evenRows (read x24)) xv24) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 0 65 (by decide +kernel)
theorem xt24_1 : block (taylorOK (evenRows (read x24)) xv24) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 65 65 (by decide +kernel)
theorem xt24_2 : block (taylorOK (evenRows (read x24)) xv24) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 130 65 (by decide +kernel)
theorem xt24_3 : block (taylorOK (evenRows (read x24)) xv24) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 195 65 (by decide +kernel)
theorem xt24_4 : block (taylorOK (evenRows (read x24)) xv24) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 260 65 (by decide +kernel)
theorem xt24_5 : block (taylorOK (evenRows (read x24)) xv24) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 325 65 (by decide +kernel)
theorem xt24_6 : block (taylorOK (evenRows (read x24)) xv24) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 390 65 (by decide +kernel)
theorem xt24_7 : block (taylorOK (evenRows (read x24)) xv24) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x24 xv24 455 59 (by decide +kernel)
theorem xt24 : every (taylorOK (evenRows (read x24)) xv24) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt24_0 xt24_1 rfl rfl) xt24_2 rfl rfl) xt24_3 rfl rfl) xt24_4 rfl rfl) xt24_5 rfl rfl) xt24_6 rfl rfl) xt24_7 rfl rfl)
theorem xc24_0 : block (columnOK false false xv24 ws radial24) 0 1 = true := by decide +kernel
theorem xc24_1 : block (columnOK false false xv24 ws radial24) 1 1 = true := by decide +kernel
theorem xc24_2 : block (columnOK false false xv24 ws radial24) 2 1 = true := by decide +kernel
theorem xc24_3 : block (columnOK false false xv24 ws radial24) 3 1 = true := by decide +kernel
theorem xc24_4 : block (columnOK false false xv24 ws radial24) 4 1 = true := by decide +kernel
theorem xc24_5 : block (columnOK false false xv24 ws radial24) 5 1 = true := by decide +kernel
theorem xc24_6 : block (columnOK false false xv24 ws radial24) 6 1 = true := by decide +kernel
theorem xc24_7 : block (columnOK false false xv24 ws radial24) 7 1 = true := by decide +kernel
theorem xc24_8 : block (columnOK false false xv24 ws radial24) 8 1 = true := by decide +kernel
theorem xc24_9 : block (columnOK false false xv24 ws radial24) 9 1 = true := by decide +kernel
theorem xc24_10 : block (columnOK false false xv24 ws radial24) 10 1 = true := by decide +kernel
theorem xc24_11 : block (columnOK false false xv24 ws radial24) 11 1 = true := by decide +kernel
theorem xc24_12 : block (columnOK false false xv24 ws radial24) 12 1 = true := by decide +kernel
theorem xc24_13 : block (columnOK false false xv24 ws radial24) 13 1 = true := by decide +kernel
theorem xc24_14 : block (columnOK false false xv24 ws radial24) 14 1 = true := by decide +kernel
theorem xc24_15 : block (columnOK false false xv24 ws radial24) 15 1 = true := by decide +kernel
theorem xc24_16 : block (columnOK false false xv24 ws radial24) 16 1 = true := by decide +kernel
theorem xc24_17 : block (columnOK false false xv24 ws radial24) 17 1 = true := by decide +kernel
theorem xc24_18 : block (columnOK false false xv24 ws radial24) 18 1 = true := by decide +kernel
theorem xc24_19 : block (columnOK false false xv24 ws radial24) 19 1 = true := by decide +kernel
theorem xc24_20 : block (columnOK false false xv24 ws radial24) 20 1 = true := by decide +kernel
theorem xc24_21 : block (columnOK false false xv24 ws radial24) 21 1 = true := by decide +kernel
theorem xc24_22 : block (columnOK false false xv24 ws radial24) 22 1 = true := by decide +kernel
theorem xc24_23 : block (columnOK false false xv24 ws radial24) 23 1 = true := by decide +kernel
theorem xc24_24 : block (columnOK false false xv24 ws radial24) 24 1 = true := by decide +kernel
theorem xc24_25 : block (columnOK false false xv24 ws radial24) 25 1 = true := by decide +kernel
theorem xc24_26 : block (columnOK false false xv24 ws radial24) 26 1 = true := by decide +kernel
theorem xc24_27 : block (columnOK false false xv24 ws radial24) 27 1 = true := by decide +kernel
theorem xc24_28 : block (columnOK false false xv24 ws radial24) 28 1 = true := by decide +kernel
theorem xc24_29 : block (columnOK false false xv24 ws radial24) 29 1 = true := by decide +kernel
theorem xc24_30 : block (columnOK false false xv24 ws radial24) 30 1 = true := by decide +kernel
theorem xc24_31 : block (columnOK false false xv24 ws radial24) 31 1 = true := by decide +kernel
theorem xc24_32 : block (columnOK false false xv24 ws radial24) 32 1 = true := by decide +kernel
theorem xc24_33 : block (columnOK false false xv24 ws radial24) 33 1 = true := by decide +kernel
theorem xc24_34 : block (columnOK false false xv24 ws radial24) 34 1 = true := by decide +kernel
theorem xc24_35 : block (columnOK false false xv24 ws radial24) 35 1 = true := by decide +kernel
theorem xc24_36 : block (columnOK false false xv24 ws radial24) 36 1 = true := by decide +kernel
theorem xc24_37 : block (columnOK false false xv24 ws radial24) 37 1 = true := by decide +kernel
theorem xc24_38 : block (columnOK false false xv24 ws radial24) 38 1 = true := by decide +kernel
theorem xc24_39 : block (columnOK false false xv24 ws radial24) 39 1 = true := by decide +kernel
theorem xc24_40 : block (columnOK false false xv24 ws radial24) 40 1 = true := by decide +kernel
theorem xc24_41 : block (columnOK false false xv24 ws radial24) 41 1 = true := by decide +kernel
theorem xc24_42 : block (columnOK false false xv24 ws radial24) 42 1 = true := by decide +kernel
theorem xc24_43 : block (columnOK false false xv24 ws radial24) 43 1 = true := by decide +kernel
theorem xc24_44 : block (columnOK false false xv24 ws radial24) 44 1 = true := by decide +kernel
theorem xc24_45 : block (columnOK false false xv24 ws radial24) 45 1 = true := by decide +kernel
theorem xc24_46 : block (columnOK false false xv24 ws radial24) 46 1 = true := by decide +kernel
theorem xc24_47 : block (columnOK false false xv24 ws radial24) 47 1 = true := by decide +kernel
theorem xc24_48 : block (columnOK false false xv24 ws radial24) 48 1 = true := by decide +kernel
theorem xc24_49 : block (columnOK false false xv24 ws radial24) 49 1 = true := by decide +kernel
theorem xc24_50 : block (columnOK false false xv24 ws radial24) 50 1 = true := by decide +kernel
theorem xc24_51 : block (columnOK false false xv24 ws radial24) 51 1 = true := by decide +kernel
theorem xc24_52 : block (columnOK false false xv24 ws radial24) 52 1 = true := by decide +kernel
theorem xc24_53 : block (columnOK false false xv24 ws radial24) 53 1 = true := by decide +kernel
theorem xc24_54 : block (columnOK false false xv24 ws radial24) 54 1 = true := by decide +kernel
theorem xc24_55 : block (columnOK false false xv24 ws radial24) 55 1 = true := by decide +kernel
theorem xc24_56 : block (columnOK false false xv24 ws radial24) 56 1 = true := by decide +kernel
theorem xc24_57 : block (columnOK false false xv24 ws radial24) 57 1 = true := by decide +kernel
theorem xc24_58 : block (columnOK false false xv24 ws radial24) 58 1 = true := by decide +kernel
theorem xc24_59 : block (columnOK false false xv24 ws radial24) 59 1 = true := by decide +kernel
theorem xc24_60 : block (columnOK false false xv24 ws radial24) 60 1 = true := by decide +kernel
theorem xc24 : every (columnOK false false xv24 ws radial24) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc24_0 xc24_1 rfl rfl) xc24_2 rfl rfl) xc24_3 rfl rfl) xc24_4 rfl rfl) xc24_5 rfl rfl) xc24_6 rfl rfl) xc24_7 rfl rfl) xc24_8 rfl rfl) xc24_9 rfl rfl) xc24_10 rfl rfl) xc24_11 rfl rfl) xc24_12 rfl rfl) xc24_13 rfl rfl) xc24_14 rfl rfl) xc24_15 rfl rfl) xc24_16 rfl rfl) xc24_17 rfl rfl) xc24_18 rfl rfl) xc24_19 rfl rfl) xc24_20 rfl rfl) xc24_21 rfl rfl) xc24_22 rfl rfl) xc24_23 rfl rfl) xc24_24 rfl rfl) xc24_25 rfl rfl) xc24_26 rfl rfl) xc24_27 rfl rfl) xc24_28 rfl rfl) xc24_29 rfl rfl) xc24_30 rfl rfl) xc24_31 rfl rfl) xc24_32 rfl rfl) xc24_33 rfl rfl) xc24_34 rfl rfl) xc24_35 rfl rfl) xc24_36 rfl rfl) xc24_37 rfl rfl) xc24_38 rfl rfl) xc24_39 rfl rfl) xc24_40 rfl rfl) xc24_41 rfl rfl) xc24_42 rfl rfl) xc24_43 rfl rfl) xc24_44 rfl rfl) xc24_45 rfl rfl) xc24_46 rfl rfl) xc24_47 rfl rfl) xc24_48 rfl rfl) xc24_49 rfl rfl) xc24_50 rfl rfl) xc24_51 rfl rfl) xc24_52 rfl rfl) xc24_53 rfl rfl) xc24_54 rfl rfl) xc24_55 rfl rfl) xc24_56 rfl rfl) xc24_57 rfl rfl) xc24_58 rfl rfl) xc24_59 rfl rfl) xc24_60 rfl rfl)
theorem xl24 : link 514 false false (evenRows (read x24)) xv24 ws radial24 = true :=
  linkFull xt24 xc24 (by decide +kernel)
