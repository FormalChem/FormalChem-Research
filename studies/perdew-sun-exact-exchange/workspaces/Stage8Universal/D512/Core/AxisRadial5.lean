import Stage8Universal.D512.Core.AxesD512_5
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x5 : Data := xTaylor 5
theorem xr5_0 : block (radChecks 5 x5) 0 80 = true := radBlock_to_block 5 x5 0 80 (by decide +kernel)
theorem xr5_1 : block (radChecks 5 x5) 80 80 = true := radBlock_to_block 5 x5 80 80 (by decide +kernel)
theorem xr5_2 : block (radChecks 5 x5) 160 80 = true := radBlock_to_block 5 x5 160 80 (by decide +kernel)
theorem xr5_3 : block (radChecks 5 x5) 240 80 = true := radBlock_to_block 5 x5 240 80 (by decide +kernel)
theorem xr5_4 : block (radChecks 5 x5) 320 80 = true := radBlock_to_block 5 x5 320 80 (by decide +kernel)
theorem xr5_5 : block (radChecks 5 x5) 400 80 = true := radBlock_to_block 5 x5 400 80 (by decide +kernel)
theorem xr5_6 : block (radChecks 5 x5) 480 80 = true := radBlock_to_block 5 x5 480 80 (by decide +kernel)
theorem xr5_7 : block (radChecks 5 x5) 560 80 = true := radBlock_to_block 5 x5 560 80 (by decide +kernel)
theorem xr5_8 : block (radChecks 5 x5) 640 80 = true := radBlock_to_block 5 x5 640 80 (by decide +kernel)
theorem xr5_9 : block (radChecks 5 x5) 720 80 = true := radBlock_to_block 5 x5 720 80 (by decide +kernel)
theorem xr5_10 : block (radChecks 5 x5) 800 80 = true := radBlock_to_block 5 x5 800 80 (by decide +kernel)
theorem xr5_11 : block (radChecks 5 x5) 880 80 = true := radBlock_to_block 5 x5 880 80 (by decide +kernel)
theorem xr5_12 : block (radChecks 5 x5) 960 65 = true := radBlock_to_block 5 x5 960 65 (by decide +kernel)
theorem xr5 : radialOK (xcell 5) (read x5) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr5_0 xr5_1 rfl rfl) xr5_2 rfl rfl) xr5_3 rfl rfl) xr5_4 rfl rfl) xr5_5 rfl rfl) xr5_6 rfl rfl) xr5_7 rfl rfl) xr5_8 rfl rfl) xr5_9 rfl rfl) xr5_10 rfl rfl) xr5_11 rfl rfl) xr5_12 rfl rfl) (by decide +kernel)

def xv5 : PackedRows := xPacked 5
theorem xt5_0 : block (taylorOK (evenRows (read x5)) xv5) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 0 65 (by decide +kernel)
theorem xt5_1 : block (taylorOK (evenRows (read x5)) xv5) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 65 65 (by decide +kernel)
theorem xt5_2 : block (taylorOK (evenRows (read x5)) xv5) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 130 65 (by decide +kernel)
theorem xt5_3 : block (taylorOK (evenRows (read x5)) xv5) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 195 65 (by decide +kernel)
theorem xt5_4 : block (taylorOK (evenRows (read x5)) xv5) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 260 65 (by decide +kernel)
theorem xt5_5 : block (taylorOK (evenRows (read x5)) xv5) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 325 65 (by decide +kernel)
theorem xt5_6 : block (taylorOK (evenRows (read x5)) xv5) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 390 65 (by decide +kernel)
theorem xt5_7 : block (taylorOK (evenRows (read x5)) xv5) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x5 xv5 455 59 (by decide +kernel)
theorem xt5 : every (taylorOK (evenRows (read x5)) xv5) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt5_0 xt5_1 rfl rfl) xt5_2 rfl rfl) xt5_3 rfl rfl) xt5_4 rfl rfl) xt5_5 rfl rfl) xt5_6 rfl rfl) xt5_7 rfl rfl)
theorem xc5_0 : block (columnOK false false xv5 ws radial5) 0 1 = true := by decide +kernel
theorem xc5_1 : block (columnOK false false xv5 ws radial5) 1 1 = true := by decide +kernel
theorem xc5_2 : block (columnOK false false xv5 ws radial5) 2 1 = true := by decide +kernel
theorem xc5_3 : block (columnOK false false xv5 ws radial5) 3 1 = true := by decide +kernel
theorem xc5_4 : block (columnOK false false xv5 ws radial5) 4 1 = true := by decide +kernel
theorem xc5_5 : block (columnOK false false xv5 ws radial5) 5 1 = true := by decide +kernel
theorem xc5_6 : block (columnOK false false xv5 ws radial5) 6 1 = true := by decide +kernel
theorem xc5_7 : block (columnOK false false xv5 ws radial5) 7 1 = true := by decide +kernel
theorem xc5_8 : block (columnOK false false xv5 ws radial5) 8 1 = true := by decide +kernel
theorem xc5_9 : block (columnOK false false xv5 ws radial5) 9 1 = true := by decide +kernel
theorem xc5_10 : block (columnOK false false xv5 ws radial5) 10 1 = true := by decide +kernel
theorem xc5_11 : block (columnOK false false xv5 ws radial5) 11 1 = true := by decide +kernel
theorem xc5_12 : block (columnOK false false xv5 ws radial5) 12 1 = true := by decide +kernel
theorem xc5_13 : block (columnOK false false xv5 ws radial5) 13 1 = true := by decide +kernel
theorem xc5_14 : block (columnOK false false xv5 ws radial5) 14 1 = true := by decide +kernel
theorem xc5_15 : block (columnOK false false xv5 ws radial5) 15 1 = true := by decide +kernel
theorem xc5_16 : block (columnOK false false xv5 ws radial5) 16 1 = true := by decide +kernel
theorem xc5_17 : block (columnOK false false xv5 ws radial5) 17 1 = true := by decide +kernel
theorem xc5_18 : block (columnOK false false xv5 ws radial5) 18 1 = true := by decide +kernel
theorem xc5_19 : block (columnOK false false xv5 ws radial5) 19 1 = true := by decide +kernel
theorem xc5_20 : block (columnOK false false xv5 ws radial5) 20 1 = true := by decide +kernel
theorem xc5_21 : block (columnOK false false xv5 ws radial5) 21 1 = true := by decide +kernel
theorem xc5_22 : block (columnOK false false xv5 ws radial5) 22 1 = true := by decide +kernel
theorem xc5_23 : block (columnOK false false xv5 ws radial5) 23 1 = true := by decide +kernel
theorem xc5_24 : block (columnOK false false xv5 ws radial5) 24 1 = true := by decide +kernel
theorem xc5_25 : block (columnOK false false xv5 ws radial5) 25 1 = true := by decide +kernel
theorem xc5_26 : block (columnOK false false xv5 ws radial5) 26 1 = true := by decide +kernel
theorem xc5_27 : block (columnOK false false xv5 ws radial5) 27 1 = true := by decide +kernel
theorem xc5_28 : block (columnOK false false xv5 ws radial5) 28 1 = true := by decide +kernel
theorem xc5_29 : block (columnOK false false xv5 ws radial5) 29 1 = true := by decide +kernel
theorem xc5_30 : block (columnOK false false xv5 ws radial5) 30 1 = true := by decide +kernel
theorem xc5_31 : block (columnOK false false xv5 ws radial5) 31 1 = true := by decide +kernel
theorem xc5_32 : block (columnOK false false xv5 ws radial5) 32 1 = true := by decide +kernel
theorem xc5_33 : block (columnOK false false xv5 ws radial5) 33 1 = true := by decide +kernel
theorem xc5_34 : block (columnOK false false xv5 ws radial5) 34 1 = true := by decide +kernel
theorem xc5_35 : block (columnOK false false xv5 ws radial5) 35 1 = true := by decide +kernel
theorem xc5_36 : block (columnOK false false xv5 ws radial5) 36 1 = true := by decide +kernel
theorem xc5_37 : block (columnOK false false xv5 ws radial5) 37 1 = true := by decide +kernel
theorem xc5_38 : block (columnOK false false xv5 ws radial5) 38 1 = true := by decide +kernel
theorem xc5_39 : block (columnOK false false xv5 ws radial5) 39 1 = true := by decide +kernel
theorem xc5_40 : block (columnOK false false xv5 ws radial5) 40 1 = true := by decide +kernel
theorem xc5_41 : block (columnOK false false xv5 ws radial5) 41 1 = true := by decide +kernel
theorem xc5_42 : block (columnOK false false xv5 ws radial5) 42 1 = true := by decide +kernel
theorem xc5_43 : block (columnOK false false xv5 ws radial5) 43 1 = true := by decide +kernel
theorem xc5_44 : block (columnOK false false xv5 ws radial5) 44 1 = true := by decide +kernel
theorem xc5_45 : block (columnOK false false xv5 ws radial5) 45 1 = true := by decide +kernel
theorem xc5_46 : block (columnOK false false xv5 ws radial5) 46 1 = true := by decide +kernel
theorem xc5_47 : block (columnOK false false xv5 ws radial5) 47 1 = true := by decide +kernel
theorem xc5_48 : block (columnOK false false xv5 ws radial5) 48 1 = true := by decide +kernel
theorem xc5_49 : block (columnOK false false xv5 ws radial5) 49 1 = true := by decide +kernel
theorem xc5_50 : block (columnOK false false xv5 ws radial5) 50 1 = true := by decide +kernel
theorem xc5_51 : block (columnOK false false xv5 ws radial5) 51 1 = true := by decide +kernel
theorem xc5_52 : block (columnOK false false xv5 ws radial5) 52 1 = true := by decide +kernel
theorem xc5_53 : block (columnOK false false xv5 ws radial5) 53 1 = true := by decide +kernel
theorem xc5_54 : block (columnOK false false xv5 ws radial5) 54 1 = true := by decide +kernel
theorem xc5_55 : block (columnOK false false xv5 ws radial5) 55 1 = true := by decide +kernel
theorem xc5_56 : block (columnOK false false xv5 ws radial5) 56 1 = true := by decide +kernel
theorem xc5_57 : block (columnOK false false xv5 ws radial5) 57 1 = true := by decide +kernel
theorem xc5_58 : block (columnOK false false xv5 ws radial5) 58 1 = true := by decide +kernel
theorem xc5_59 : block (columnOK false false xv5 ws radial5) 59 1 = true := by decide +kernel
theorem xc5_60 : block (columnOK false false xv5 ws radial5) 60 1 = true := by decide +kernel
theorem xc5 : every (columnOK false false xv5 ws radial5) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc5_0 xc5_1 rfl rfl) xc5_2 rfl rfl) xc5_3 rfl rfl) xc5_4 rfl rfl) xc5_5 rfl rfl) xc5_6 rfl rfl) xc5_7 rfl rfl) xc5_8 rfl rfl) xc5_9 rfl rfl) xc5_10 rfl rfl) xc5_11 rfl rfl) xc5_12 rfl rfl) xc5_13 rfl rfl) xc5_14 rfl rfl) xc5_15 rfl rfl) xc5_16 rfl rfl) xc5_17 rfl rfl) xc5_18 rfl rfl) xc5_19 rfl rfl) xc5_20 rfl rfl) xc5_21 rfl rfl) xc5_22 rfl rfl) xc5_23 rfl rfl) xc5_24 rfl rfl) xc5_25 rfl rfl) xc5_26 rfl rfl) xc5_27 rfl rfl) xc5_28 rfl rfl) xc5_29 rfl rfl) xc5_30 rfl rfl) xc5_31 rfl rfl) xc5_32 rfl rfl) xc5_33 rfl rfl) xc5_34 rfl rfl) xc5_35 rfl rfl) xc5_36 rfl rfl) xc5_37 rfl rfl) xc5_38 rfl rfl) xc5_39 rfl rfl) xc5_40 rfl rfl) xc5_41 rfl rfl) xc5_42 rfl rfl) xc5_43 rfl rfl) xc5_44 rfl rfl) xc5_45 rfl rfl) xc5_46 rfl rfl) xc5_47 rfl rfl) xc5_48 rfl rfl) xc5_49 rfl rfl) xc5_50 rfl rfl) xc5_51 rfl rfl) xc5_52 rfl rfl) xc5_53 rfl rfl) xc5_54 rfl rfl) xc5_55 rfl rfl) xc5_56 rfl rfl) xc5_57 rfl rfl) xc5_58 rfl rfl) xc5_59 rfl rfl) xc5_60 rfl rfl)
theorem xl5 : link 514 false false (evenRows (read x5)) xv5 ws radial5 = true :=
  linkFull xt5 xc5 (by decide +kernel)
