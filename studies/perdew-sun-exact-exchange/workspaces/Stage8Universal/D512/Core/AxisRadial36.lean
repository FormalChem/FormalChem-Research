import Stage8Universal.D512.Core.AxesD512_4
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x36 : Data := xTaylor 36
theorem xr36_0 : block (radChecks 36 x36) 0 80 = true := radBlock_to_block 36 x36 0 80 (by decide +kernel)
theorem xr36_1 : block (radChecks 36 x36) 80 80 = true := radBlock_to_block 36 x36 80 80 (by decide +kernel)
theorem xr36_2 : block (radChecks 36 x36) 160 80 = true := radBlock_to_block 36 x36 160 80 (by decide +kernel)
theorem xr36_3 : block (radChecks 36 x36) 240 80 = true := radBlock_to_block 36 x36 240 80 (by decide +kernel)
theorem xr36_4 : block (radChecks 36 x36) 320 80 = true := radBlock_to_block 36 x36 320 80 (by decide +kernel)
theorem xr36_5 : block (radChecks 36 x36) 400 80 = true := radBlock_to_block 36 x36 400 80 (by decide +kernel)
theorem xr36_6 : block (radChecks 36 x36) 480 80 = true := radBlock_to_block 36 x36 480 80 (by decide +kernel)
theorem xr36_7 : block (radChecks 36 x36) 560 80 = true := radBlock_to_block 36 x36 560 80 (by decide +kernel)
theorem xr36_8 : block (radChecks 36 x36) 640 80 = true := radBlock_to_block 36 x36 640 80 (by decide +kernel)
theorem xr36_9 : block (radChecks 36 x36) 720 80 = true := radBlock_to_block 36 x36 720 80 (by decide +kernel)
theorem xr36_10 : block (radChecks 36 x36) 800 80 = true := radBlock_to_block 36 x36 800 80 (by decide +kernel)
theorem xr36_11 : block (radChecks 36 x36) 880 80 = true := radBlock_to_block 36 x36 880 80 (by decide +kernel)
theorem xr36_12 : block (radChecks 36 x36) 960 65 = true := radBlock_to_block 36 x36 960 65 (by decide +kernel)
theorem xr36 : radialOK (xcell 36) (read x36) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr36_0 xr36_1 rfl rfl) xr36_2 rfl rfl) xr36_3 rfl rfl) xr36_4 rfl rfl) xr36_5 rfl rfl) xr36_6 rfl rfl) xr36_7 rfl rfl) xr36_8 rfl rfl) xr36_9 rfl rfl) xr36_10 rfl rfl) xr36_11 rfl rfl) xr36_12 rfl rfl) (by decide +kernel)

def xv36 : PackedRows := xPacked 36
theorem xt36_0 : block (taylorOK (evenRows (read x36)) xv36) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 0 65 (by decide +kernel)
theorem xt36_1 : block (taylorOK (evenRows (read x36)) xv36) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 65 65 (by decide +kernel)
theorem xt36_2 : block (taylorOK (evenRows (read x36)) xv36) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 130 65 (by decide +kernel)
theorem xt36_3 : block (taylorOK (evenRows (read x36)) xv36) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 195 65 (by decide +kernel)
theorem xt36_4 : block (taylorOK (evenRows (read x36)) xv36) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 260 65 (by decide +kernel)
theorem xt36_5 : block (taylorOK (evenRows (read x36)) xv36) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 325 65 (by decide +kernel)
theorem xt36_6 : block (taylorOK (evenRows (read x36)) xv36) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 390 65 (by decide +kernel)
theorem xt36_7 : block (taylorOK (evenRows (read x36)) xv36) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x36 xv36 455 59 (by decide +kernel)
theorem xt36 : every (taylorOK (evenRows (read x36)) xv36) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt36_0 xt36_1 rfl rfl) xt36_2 rfl rfl) xt36_3 rfl rfl) xt36_4 rfl rfl) xt36_5 rfl rfl) xt36_6 rfl rfl) xt36_7 rfl rfl)
theorem xc36_0 : block (columnOK false false xv36 ws radial36) 0 1 = true := by decide +kernel
theorem xc36_1 : block (columnOK false false xv36 ws radial36) 1 1 = true := by decide +kernel
theorem xc36_2 : block (columnOK false false xv36 ws radial36) 2 1 = true := by decide +kernel
theorem xc36_3 : block (columnOK false false xv36 ws radial36) 3 1 = true := by decide +kernel
theorem xc36_4 : block (columnOK false false xv36 ws radial36) 4 1 = true := by decide +kernel
theorem xc36_5 : block (columnOK false false xv36 ws radial36) 5 1 = true := by decide +kernel
theorem xc36_6 : block (columnOK false false xv36 ws radial36) 6 1 = true := by decide +kernel
theorem xc36_7 : block (columnOK false false xv36 ws radial36) 7 1 = true := by decide +kernel
theorem xc36_8 : block (columnOK false false xv36 ws radial36) 8 1 = true := by decide +kernel
theorem xc36_9 : block (columnOK false false xv36 ws radial36) 9 1 = true := by decide +kernel
theorem xc36_10 : block (columnOK false false xv36 ws radial36) 10 1 = true := by decide +kernel
theorem xc36_11 : block (columnOK false false xv36 ws radial36) 11 1 = true := by decide +kernel
theorem xc36_12 : block (columnOK false false xv36 ws radial36) 12 1 = true := by decide +kernel
theorem xc36_13 : block (columnOK false false xv36 ws radial36) 13 1 = true := by decide +kernel
theorem xc36_14 : block (columnOK false false xv36 ws radial36) 14 1 = true := by decide +kernel
theorem xc36_15 : block (columnOK false false xv36 ws radial36) 15 1 = true := by decide +kernel
theorem xc36_16 : block (columnOK false false xv36 ws radial36) 16 1 = true := by decide +kernel
theorem xc36_17 : block (columnOK false false xv36 ws radial36) 17 1 = true := by decide +kernel
theorem xc36_18 : block (columnOK false false xv36 ws radial36) 18 1 = true := by decide +kernel
theorem xc36_19 : block (columnOK false false xv36 ws radial36) 19 1 = true := by decide +kernel
theorem xc36_20 : block (columnOK false false xv36 ws radial36) 20 1 = true := by decide +kernel
theorem xc36_21 : block (columnOK false false xv36 ws radial36) 21 1 = true := by decide +kernel
theorem xc36_22 : block (columnOK false false xv36 ws radial36) 22 1 = true := by decide +kernel
theorem xc36_23 : block (columnOK false false xv36 ws radial36) 23 1 = true := by decide +kernel
theorem xc36_24 : block (columnOK false false xv36 ws radial36) 24 1 = true := by decide +kernel
theorem xc36_25 : block (columnOK false false xv36 ws radial36) 25 1 = true := by decide +kernel
theorem xc36_26 : block (columnOK false false xv36 ws radial36) 26 1 = true := by decide +kernel
theorem xc36_27 : block (columnOK false false xv36 ws radial36) 27 1 = true := by decide +kernel
theorem xc36_28 : block (columnOK false false xv36 ws radial36) 28 1 = true := by decide +kernel
theorem xc36_29 : block (columnOK false false xv36 ws radial36) 29 1 = true := by decide +kernel
theorem xc36_30 : block (columnOK false false xv36 ws radial36) 30 1 = true := by decide +kernel
theorem xc36_31 : block (columnOK false false xv36 ws radial36) 31 1 = true := by decide +kernel
theorem xc36_32 : block (columnOK false false xv36 ws radial36) 32 1 = true := by decide +kernel
theorem xc36_33 : block (columnOK false false xv36 ws radial36) 33 1 = true := by decide +kernel
theorem xc36_34 : block (columnOK false false xv36 ws radial36) 34 1 = true := by decide +kernel
theorem xc36_35 : block (columnOK false false xv36 ws radial36) 35 1 = true := by decide +kernel
theorem xc36_36 : block (columnOK false false xv36 ws radial36) 36 1 = true := by decide +kernel
theorem xc36_37 : block (columnOK false false xv36 ws radial36) 37 1 = true := by decide +kernel
theorem xc36_38 : block (columnOK false false xv36 ws radial36) 38 1 = true := by decide +kernel
theorem xc36_39 : block (columnOK false false xv36 ws radial36) 39 1 = true := by decide +kernel
theorem xc36_40 : block (columnOK false false xv36 ws radial36) 40 1 = true := by decide +kernel
theorem xc36_41 : block (columnOK false false xv36 ws radial36) 41 1 = true := by decide +kernel
theorem xc36_42 : block (columnOK false false xv36 ws radial36) 42 1 = true := by decide +kernel
theorem xc36_43 : block (columnOK false false xv36 ws radial36) 43 1 = true := by decide +kernel
theorem xc36_44 : block (columnOK false false xv36 ws radial36) 44 1 = true := by decide +kernel
theorem xc36_45 : block (columnOK false false xv36 ws radial36) 45 1 = true := by decide +kernel
theorem xc36_46 : block (columnOK false false xv36 ws radial36) 46 1 = true := by decide +kernel
theorem xc36_47 : block (columnOK false false xv36 ws radial36) 47 1 = true := by decide +kernel
theorem xc36_48 : block (columnOK false false xv36 ws radial36) 48 1 = true := by decide +kernel
theorem xc36_49 : block (columnOK false false xv36 ws radial36) 49 1 = true := by decide +kernel
theorem xc36_50 : block (columnOK false false xv36 ws radial36) 50 1 = true := by decide +kernel
theorem xc36_51 : block (columnOK false false xv36 ws radial36) 51 1 = true := by decide +kernel
theorem xc36_52 : block (columnOK false false xv36 ws radial36) 52 1 = true := by decide +kernel
theorem xc36_53 : block (columnOK false false xv36 ws radial36) 53 1 = true := by decide +kernel
theorem xc36_54 : block (columnOK false false xv36 ws radial36) 54 1 = true := by decide +kernel
theorem xc36_55 : block (columnOK false false xv36 ws radial36) 55 1 = true := by decide +kernel
theorem xc36_56 : block (columnOK false false xv36 ws radial36) 56 1 = true := by decide +kernel
theorem xc36_57 : block (columnOK false false xv36 ws radial36) 57 1 = true := by decide +kernel
theorem xc36_58 : block (columnOK false false xv36 ws radial36) 58 1 = true := by decide +kernel
theorem xc36_59 : block (columnOK false false xv36 ws radial36) 59 1 = true := by decide +kernel
theorem xc36_60 : block (columnOK false false xv36 ws radial36) 60 1 = true := by decide +kernel
theorem xc36 : every (columnOK false false xv36 ws radial36) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc36_0 xc36_1 rfl rfl) xc36_2 rfl rfl) xc36_3 rfl rfl) xc36_4 rfl rfl) xc36_5 rfl rfl) xc36_6 rfl rfl) xc36_7 rfl rfl) xc36_8 rfl rfl) xc36_9 rfl rfl) xc36_10 rfl rfl) xc36_11 rfl rfl) xc36_12 rfl rfl) xc36_13 rfl rfl) xc36_14 rfl rfl) xc36_15 rfl rfl) xc36_16 rfl rfl) xc36_17 rfl rfl) xc36_18 rfl rfl) xc36_19 rfl rfl) xc36_20 rfl rfl) xc36_21 rfl rfl) xc36_22 rfl rfl) xc36_23 rfl rfl) xc36_24 rfl rfl) xc36_25 rfl rfl) xc36_26 rfl rfl) xc36_27 rfl rfl) xc36_28 rfl rfl) xc36_29 rfl rfl) xc36_30 rfl rfl) xc36_31 rfl rfl) xc36_32 rfl rfl) xc36_33 rfl rfl) xc36_34 rfl rfl) xc36_35 rfl rfl) xc36_36 rfl rfl) xc36_37 rfl rfl) xc36_38 rfl rfl) xc36_39 rfl rfl) xc36_40 rfl rfl) xc36_41 rfl rfl) xc36_42 rfl rfl) xc36_43 rfl rfl) xc36_44 rfl rfl) xc36_45 rfl rfl) xc36_46 rfl rfl) xc36_47 rfl rfl) xc36_48 rfl rfl) xc36_49 rfl rfl) xc36_50 rfl rfl) xc36_51 rfl rfl) xc36_52 rfl rfl) xc36_53 rfl rfl) xc36_54 rfl rfl) xc36_55 rfl rfl) xc36_56 rfl rfl) xc36_57 rfl rfl) xc36_58 rfl rfl) xc36_59 rfl rfl) xc36_60 rfl rfl)
theorem xl36 : link 514 false false (evenRows (read x36)) xv36 ws radial36 = true :=
  linkFull xt36 xc36 (by decide +kernel)
