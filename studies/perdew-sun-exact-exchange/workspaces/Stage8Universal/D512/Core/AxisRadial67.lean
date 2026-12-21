import Stage8Universal.D512.Core.AxesD512_3
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x67 : Data := xTaylor 67
theorem xr67_0 : block (radChecks 67 x67) 0 80 = true := radBlock_to_block 67 x67 0 80 (by decide +kernel)
theorem xr67_1 : block (radChecks 67 x67) 80 80 = true := radBlock_to_block 67 x67 80 80 (by decide +kernel)
theorem xr67_2 : block (radChecks 67 x67) 160 80 = true := radBlock_to_block 67 x67 160 80 (by decide +kernel)
theorem xr67_3 : block (radChecks 67 x67) 240 80 = true := radBlock_to_block 67 x67 240 80 (by decide +kernel)
theorem xr67_4 : block (radChecks 67 x67) 320 80 = true := radBlock_to_block 67 x67 320 80 (by decide +kernel)
theorem xr67_5 : block (radChecks 67 x67) 400 80 = true := radBlock_to_block 67 x67 400 80 (by decide +kernel)
theorem xr67_6 : block (radChecks 67 x67) 480 80 = true := radBlock_to_block 67 x67 480 80 (by decide +kernel)
theorem xr67_7 : block (radChecks 67 x67) 560 80 = true := radBlock_to_block 67 x67 560 80 (by decide +kernel)
theorem xr67_8 : block (radChecks 67 x67) 640 80 = true := radBlock_to_block 67 x67 640 80 (by decide +kernel)
theorem xr67_9 : block (radChecks 67 x67) 720 80 = true := radBlock_to_block 67 x67 720 80 (by decide +kernel)
theorem xr67_10 : block (radChecks 67 x67) 800 80 = true := radBlock_to_block 67 x67 800 80 (by decide +kernel)
theorem xr67_11 : block (radChecks 67 x67) 880 80 = true := radBlock_to_block 67 x67 880 80 (by decide +kernel)
theorem xr67_12 : block (radChecks 67 x67) 960 65 = true := radBlock_to_block 67 x67 960 65 (by decide +kernel)
theorem xr67 : radialOK (xcell 67) (read x67) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr67_0 xr67_1 rfl rfl) xr67_2 rfl rfl) xr67_3 rfl rfl) xr67_4 rfl rfl) xr67_5 rfl rfl) xr67_6 rfl rfl) xr67_7 rfl rfl) xr67_8 rfl rfl) xr67_9 rfl rfl) xr67_10 rfl rfl) xr67_11 rfl rfl) xr67_12 rfl rfl) (by decide +kernel)

def xv67 : PackedRows := xPacked 67
theorem xt67_0 : block (taylorOK (evenRows (read x67)) xv67) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 0 65 (by decide +kernel)
theorem xt67_1 : block (taylorOK (evenRows (read x67)) xv67) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 65 65 (by decide +kernel)
theorem xt67_2 : block (taylorOK (evenRows (read x67)) xv67) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 130 65 (by decide +kernel)
theorem xt67_3 : block (taylorOK (evenRows (read x67)) xv67) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 195 65 (by decide +kernel)
theorem xt67_4 : block (taylorOK (evenRows (read x67)) xv67) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 260 65 (by decide +kernel)
theorem xt67_5 : block (taylorOK (evenRows (read x67)) xv67) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 325 65 (by decide +kernel)
theorem xt67_6 : block (taylorOK (evenRows (read x67)) xv67) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 390 65 (by decide +kernel)
theorem xt67_7 : block (taylorOK (evenRows (read x67)) xv67) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x67 xv67 455 59 (by decide +kernel)
theorem xt67 : every (taylorOK (evenRows (read x67)) xv67) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt67_0 xt67_1 rfl rfl) xt67_2 rfl rfl) xt67_3 rfl rfl) xt67_4 rfl rfl) xt67_5 rfl rfl) xt67_6 rfl rfl) xt67_7 rfl rfl)
theorem xc67_0 : block (columnOK false false xv67 ws radial67) 0 1 = true := by decide +kernel
theorem xc67_1 : block (columnOK false false xv67 ws radial67) 1 1 = true := by decide +kernel
theorem xc67_2 : block (columnOK false false xv67 ws radial67) 2 1 = true := by decide +kernel
theorem xc67_3 : block (columnOK false false xv67 ws radial67) 3 1 = true := by decide +kernel
theorem xc67_4 : block (columnOK false false xv67 ws radial67) 4 1 = true := by decide +kernel
theorem xc67_5 : block (columnOK false false xv67 ws radial67) 5 1 = true := by decide +kernel
theorem xc67_6 : block (columnOK false false xv67 ws radial67) 6 1 = true := by decide +kernel
theorem xc67_7 : block (columnOK false false xv67 ws radial67) 7 1 = true := by decide +kernel
theorem xc67_8 : block (columnOK false false xv67 ws radial67) 8 1 = true := by decide +kernel
theorem xc67_9 : block (columnOK false false xv67 ws radial67) 9 1 = true := by decide +kernel
theorem xc67_10 : block (columnOK false false xv67 ws radial67) 10 1 = true := by decide +kernel
theorem xc67_11 : block (columnOK false false xv67 ws radial67) 11 1 = true := by decide +kernel
theorem xc67_12 : block (columnOK false false xv67 ws radial67) 12 1 = true := by decide +kernel
theorem xc67_13 : block (columnOK false false xv67 ws radial67) 13 1 = true := by decide +kernel
theorem xc67_14 : block (columnOK false false xv67 ws radial67) 14 1 = true := by decide +kernel
theorem xc67_15 : block (columnOK false false xv67 ws radial67) 15 1 = true := by decide +kernel
theorem xc67_16 : block (columnOK false false xv67 ws radial67) 16 1 = true := by decide +kernel
theorem xc67_17 : block (columnOK false false xv67 ws radial67) 17 1 = true := by decide +kernel
theorem xc67_18 : block (columnOK false false xv67 ws radial67) 18 1 = true := by decide +kernel
theorem xc67_19 : block (columnOK false false xv67 ws radial67) 19 1 = true := by decide +kernel
theorem xc67_20 : block (columnOK false false xv67 ws radial67) 20 1 = true := by decide +kernel
theorem xc67_21 : block (columnOK false false xv67 ws radial67) 21 1 = true := by decide +kernel
theorem xc67_22 : block (columnOK false false xv67 ws radial67) 22 1 = true := by decide +kernel
theorem xc67_23 : block (columnOK false false xv67 ws radial67) 23 1 = true := by decide +kernel
theorem xc67_24 : block (columnOK false false xv67 ws radial67) 24 1 = true := by decide +kernel
theorem xc67_25 : block (columnOK false false xv67 ws radial67) 25 1 = true := by decide +kernel
theorem xc67_26 : block (columnOK false false xv67 ws radial67) 26 1 = true := by decide +kernel
theorem xc67_27 : block (columnOK false false xv67 ws radial67) 27 1 = true := by decide +kernel
theorem xc67_28 : block (columnOK false false xv67 ws radial67) 28 1 = true := by decide +kernel
theorem xc67_29 : block (columnOK false false xv67 ws radial67) 29 1 = true := by decide +kernel
theorem xc67_30 : block (columnOK false false xv67 ws radial67) 30 1 = true := by decide +kernel
theorem xc67_31 : block (columnOK false false xv67 ws radial67) 31 1 = true := by decide +kernel
theorem xc67_32 : block (columnOK false false xv67 ws radial67) 32 1 = true := by decide +kernel
theorem xc67_33 : block (columnOK false false xv67 ws radial67) 33 1 = true := by decide +kernel
theorem xc67_34 : block (columnOK false false xv67 ws radial67) 34 1 = true := by decide +kernel
theorem xc67_35 : block (columnOK false false xv67 ws radial67) 35 1 = true := by decide +kernel
theorem xc67_36 : block (columnOK false false xv67 ws radial67) 36 1 = true := by decide +kernel
theorem xc67_37 : block (columnOK false false xv67 ws radial67) 37 1 = true := by decide +kernel
theorem xc67_38 : block (columnOK false false xv67 ws radial67) 38 1 = true := by decide +kernel
theorem xc67_39 : block (columnOK false false xv67 ws radial67) 39 1 = true := by decide +kernel
theorem xc67_40 : block (columnOK false false xv67 ws radial67) 40 1 = true := by decide +kernel
theorem xc67_41 : block (columnOK false false xv67 ws radial67) 41 1 = true := by decide +kernel
theorem xc67_42 : block (columnOK false false xv67 ws radial67) 42 1 = true := by decide +kernel
theorem xc67_43 : block (columnOK false false xv67 ws radial67) 43 1 = true := by decide +kernel
theorem xc67_44 : block (columnOK false false xv67 ws radial67) 44 1 = true := by decide +kernel
theorem xc67_45 : block (columnOK false false xv67 ws radial67) 45 1 = true := by decide +kernel
theorem xc67_46 : block (columnOK false false xv67 ws radial67) 46 1 = true := by decide +kernel
theorem xc67_47 : block (columnOK false false xv67 ws radial67) 47 1 = true := by decide +kernel
theorem xc67_48 : block (columnOK false false xv67 ws radial67) 48 1 = true := by decide +kernel
theorem xc67_49 : block (columnOK false false xv67 ws radial67) 49 1 = true := by decide +kernel
theorem xc67_50 : block (columnOK false false xv67 ws radial67) 50 1 = true := by decide +kernel
theorem xc67_51 : block (columnOK false false xv67 ws radial67) 51 1 = true := by decide +kernel
theorem xc67_52 : block (columnOK false false xv67 ws radial67) 52 1 = true := by decide +kernel
theorem xc67_53 : block (columnOK false false xv67 ws radial67) 53 1 = true := by decide +kernel
theorem xc67_54 : block (columnOK false false xv67 ws radial67) 54 1 = true := by decide +kernel
theorem xc67_55 : block (columnOK false false xv67 ws radial67) 55 1 = true := by decide +kernel
theorem xc67_56 : block (columnOK false false xv67 ws radial67) 56 1 = true := by decide +kernel
theorem xc67_57 : block (columnOK false false xv67 ws radial67) 57 1 = true := by decide +kernel
theorem xc67_58 : block (columnOK false false xv67 ws radial67) 58 1 = true := by decide +kernel
theorem xc67_59 : block (columnOK false false xv67 ws radial67) 59 1 = true := by decide +kernel
theorem xc67_60 : block (columnOK false false xv67 ws radial67) 60 1 = true := by decide +kernel
theorem xc67 : every (columnOK false false xv67 ws radial67) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc67_0 xc67_1 rfl rfl) xc67_2 rfl rfl) xc67_3 rfl rfl) xc67_4 rfl rfl) xc67_5 rfl rfl) xc67_6 rfl rfl) xc67_7 rfl rfl) xc67_8 rfl rfl) xc67_9 rfl rfl) xc67_10 rfl rfl) xc67_11 rfl rfl) xc67_12 rfl rfl) xc67_13 rfl rfl) xc67_14 rfl rfl) xc67_15 rfl rfl) xc67_16 rfl rfl) xc67_17 rfl rfl) xc67_18 rfl rfl) xc67_19 rfl rfl) xc67_20 rfl rfl) xc67_21 rfl rfl) xc67_22 rfl rfl) xc67_23 rfl rfl) xc67_24 rfl rfl) xc67_25 rfl rfl) xc67_26 rfl rfl) xc67_27 rfl rfl) xc67_28 rfl rfl) xc67_29 rfl rfl) xc67_30 rfl rfl) xc67_31 rfl rfl) xc67_32 rfl rfl) xc67_33 rfl rfl) xc67_34 rfl rfl) xc67_35 rfl rfl) xc67_36 rfl rfl) xc67_37 rfl rfl) xc67_38 rfl rfl) xc67_39 rfl rfl) xc67_40 rfl rfl) xc67_41 rfl rfl) xc67_42 rfl rfl) xc67_43 rfl rfl) xc67_44 rfl rfl) xc67_45 rfl rfl) xc67_46 rfl rfl) xc67_47 rfl rfl) xc67_48 rfl rfl) xc67_49 rfl rfl) xc67_50 rfl rfl) xc67_51 rfl rfl) xc67_52 rfl rfl) xc67_53 rfl rfl) xc67_54 rfl rfl) xc67_55 rfl rfl) xc67_56 rfl rfl) xc67_57 rfl rfl) xc67_58 rfl rfl) xc67_59 rfl rfl) xc67_60 rfl rfl)
theorem xl67 : link 514 false false (evenRows (read x67)) xv67 ws radial67 = true :=
  linkFull xt67 xc67 (by decide +kernel)
