import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x62 : Data := xTaylor 62
theorem xr62_0 : block (radChecks 62 x62) 0 80 = true := radBlock_to_block 62 x62 0 80 (by decide +kernel)
theorem xr62_1 : block (radChecks 62 x62) 80 80 = true := radBlock_to_block 62 x62 80 80 (by decide +kernel)
theorem xr62_2 : block (radChecks 62 x62) 160 80 = true := radBlock_to_block 62 x62 160 80 (by decide +kernel)
theorem xr62_3 : block (radChecks 62 x62) 240 80 = true := radBlock_to_block 62 x62 240 80 (by decide +kernel)
theorem xr62_4 : block (radChecks 62 x62) 320 80 = true := radBlock_to_block 62 x62 320 80 (by decide +kernel)
theorem xr62_5 : block (radChecks 62 x62) 400 80 = true := radBlock_to_block 62 x62 400 80 (by decide +kernel)
theorem xr62_6 : block (radChecks 62 x62) 480 80 = true := radBlock_to_block 62 x62 480 80 (by decide +kernel)
theorem xr62_7 : block (radChecks 62 x62) 560 80 = true := radBlock_to_block 62 x62 560 80 (by decide +kernel)
theorem xr62_8 : block (radChecks 62 x62) 640 80 = true := radBlock_to_block 62 x62 640 80 (by decide +kernel)
theorem xr62_9 : block (radChecks 62 x62) 720 80 = true := radBlock_to_block 62 x62 720 80 (by decide +kernel)
theorem xr62_10 : block (radChecks 62 x62) 800 80 = true := radBlock_to_block 62 x62 800 80 (by decide +kernel)
theorem xr62_11 : block (radChecks 62 x62) 880 80 = true := radBlock_to_block 62 x62 880 80 (by decide +kernel)
theorem xr62_12 : block (radChecks 62 x62) 960 65 = true := radBlock_to_block 62 x62 960 65 (by decide +kernel)
theorem xr62 : radialOK (xcell 62) (read x62) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr62_0 xr62_1 rfl rfl) xr62_2 rfl rfl) xr62_3 rfl rfl) xr62_4 rfl rfl) xr62_5 rfl rfl) xr62_6 rfl rfl) xr62_7 rfl rfl) xr62_8 rfl rfl) xr62_9 rfl rfl) xr62_10 rfl rfl) xr62_11 rfl rfl) xr62_12 rfl rfl) (by decide +kernel)

def xv62 : PackedRows := xPacked 62
theorem xt62_0 : block (taylorOK (evenRows (read x62)) xv62) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 0 65 (by decide +kernel)
theorem xt62_1 : block (taylorOK (evenRows (read x62)) xv62) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 65 65 (by decide +kernel)
theorem xt62_2 : block (taylorOK (evenRows (read x62)) xv62) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 130 65 (by decide +kernel)
theorem xt62_3 : block (taylorOK (evenRows (read x62)) xv62) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 195 65 (by decide +kernel)
theorem xt62_4 : block (taylorOK (evenRows (read x62)) xv62) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 260 65 (by decide +kernel)
theorem xt62_5 : block (taylorOK (evenRows (read x62)) xv62) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 325 65 (by decide +kernel)
theorem xt62_6 : block (taylorOK (evenRows (read x62)) xv62) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 390 65 (by decide +kernel)
theorem xt62_7 : block (taylorOK (evenRows (read x62)) xv62) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x62 xv62 455 59 (by decide +kernel)
theorem xt62 : every (taylorOK (evenRows (read x62)) xv62) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt62_0 xt62_1 rfl rfl) xt62_2 rfl rfl) xt62_3 rfl rfl) xt62_4 rfl rfl) xt62_5 rfl rfl) xt62_6 rfl rfl) xt62_7 rfl rfl)
theorem xc62_0 : block (columnOK false false xv62 ws radial62) 0 1 = true := by decide +kernel
theorem xc62_1 : block (columnOK false false xv62 ws radial62) 1 1 = true := by decide +kernel
theorem xc62_2 : block (columnOK false false xv62 ws radial62) 2 1 = true := by decide +kernel
theorem xc62_3 : block (columnOK false false xv62 ws radial62) 3 1 = true := by decide +kernel
theorem xc62_4 : block (columnOK false false xv62 ws radial62) 4 1 = true := by decide +kernel
theorem xc62_5 : block (columnOK false false xv62 ws radial62) 5 1 = true := by decide +kernel
theorem xc62_6 : block (columnOK false false xv62 ws radial62) 6 1 = true := by decide +kernel
theorem xc62_7 : block (columnOK false false xv62 ws radial62) 7 1 = true := by decide +kernel
theorem xc62_8 : block (columnOK false false xv62 ws radial62) 8 1 = true := by decide +kernel
theorem xc62_9 : block (columnOK false false xv62 ws radial62) 9 1 = true := by decide +kernel
theorem xc62_10 : block (columnOK false false xv62 ws radial62) 10 1 = true := by decide +kernel
theorem xc62_11 : block (columnOK false false xv62 ws radial62) 11 1 = true := by decide +kernel
theorem xc62_12 : block (columnOK false false xv62 ws radial62) 12 1 = true := by decide +kernel
theorem xc62_13 : block (columnOK false false xv62 ws radial62) 13 1 = true := by decide +kernel
theorem xc62_14 : block (columnOK false false xv62 ws radial62) 14 1 = true := by decide +kernel
theorem xc62_15 : block (columnOK false false xv62 ws radial62) 15 1 = true := by decide +kernel
theorem xc62_16 : block (columnOK false false xv62 ws radial62) 16 1 = true := by decide +kernel
theorem xc62_17 : block (columnOK false false xv62 ws radial62) 17 1 = true := by decide +kernel
theorem xc62_18 : block (columnOK false false xv62 ws radial62) 18 1 = true := by decide +kernel
theorem xc62_19 : block (columnOK false false xv62 ws radial62) 19 1 = true := by decide +kernel
theorem xc62_20 : block (columnOK false false xv62 ws radial62) 20 1 = true := by decide +kernel
theorem xc62_21 : block (columnOK false false xv62 ws radial62) 21 1 = true := by decide +kernel
theorem xc62_22 : block (columnOK false false xv62 ws radial62) 22 1 = true := by decide +kernel
theorem xc62_23 : block (columnOK false false xv62 ws radial62) 23 1 = true := by decide +kernel
theorem xc62_24 : block (columnOK false false xv62 ws radial62) 24 1 = true := by decide +kernel
theorem xc62_25 : block (columnOK false false xv62 ws radial62) 25 1 = true := by decide +kernel
theorem xc62_26 : block (columnOK false false xv62 ws radial62) 26 1 = true := by decide +kernel
theorem xc62_27 : block (columnOK false false xv62 ws radial62) 27 1 = true := by decide +kernel
theorem xc62_28 : block (columnOK false false xv62 ws radial62) 28 1 = true := by decide +kernel
theorem xc62_29 : block (columnOK false false xv62 ws radial62) 29 1 = true := by decide +kernel
theorem xc62_30 : block (columnOK false false xv62 ws radial62) 30 1 = true := by decide +kernel
theorem xc62_31 : block (columnOK false false xv62 ws radial62) 31 1 = true := by decide +kernel
theorem xc62_32 : block (columnOK false false xv62 ws radial62) 32 1 = true := by decide +kernel
theorem xc62_33 : block (columnOK false false xv62 ws radial62) 33 1 = true := by decide +kernel
theorem xc62_34 : block (columnOK false false xv62 ws radial62) 34 1 = true := by decide +kernel
theorem xc62_35 : block (columnOK false false xv62 ws radial62) 35 1 = true := by decide +kernel
theorem xc62_36 : block (columnOK false false xv62 ws radial62) 36 1 = true := by decide +kernel
theorem xc62_37 : block (columnOK false false xv62 ws radial62) 37 1 = true := by decide +kernel
theorem xc62_38 : block (columnOK false false xv62 ws radial62) 38 1 = true := by decide +kernel
theorem xc62_39 : block (columnOK false false xv62 ws radial62) 39 1 = true := by decide +kernel
theorem xc62_40 : block (columnOK false false xv62 ws radial62) 40 1 = true := by decide +kernel
theorem xc62_41 : block (columnOK false false xv62 ws radial62) 41 1 = true := by decide +kernel
theorem xc62_42 : block (columnOK false false xv62 ws radial62) 42 1 = true := by decide +kernel
theorem xc62_43 : block (columnOK false false xv62 ws radial62) 43 1 = true := by decide +kernel
theorem xc62_44 : block (columnOK false false xv62 ws radial62) 44 1 = true := by decide +kernel
theorem xc62_45 : block (columnOK false false xv62 ws radial62) 45 1 = true := by decide +kernel
theorem xc62_46 : block (columnOK false false xv62 ws radial62) 46 1 = true := by decide +kernel
theorem xc62_47 : block (columnOK false false xv62 ws radial62) 47 1 = true := by decide +kernel
theorem xc62_48 : block (columnOK false false xv62 ws radial62) 48 1 = true := by decide +kernel
theorem xc62_49 : block (columnOK false false xv62 ws radial62) 49 1 = true := by decide +kernel
theorem xc62_50 : block (columnOK false false xv62 ws radial62) 50 1 = true := by decide +kernel
theorem xc62_51 : block (columnOK false false xv62 ws radial62) 51 1 = true := by decide +kernel
theorem xc62_52 : block (columnOK false false xv62 ws radial62) 52 1 = true := by decide +kernel
theorem xc62_53 : block (columnOK false false xv62 ws radial62) 53 1 = true := by decide +kernel
theorem xc62_54 : block (columnOK false false xv62 ws radial62) 54 1 = true := by decide +kernel
theorem xc62_55 : block (columnOK false false xv62 ws radial62) 55 1 = true := by decide +kernel
theorem xc62_56 : block (columnOK false false xv62 ws radial62) 56 1 = true := by decide +kernel
theorem xc62_57 : block (columnOK false false xv62 ws radial62) 57 1 = true := by decide +kernel
theorem xc62_58 : block (columnOK false false xv62 ws radial62) 58 1 = true := by decide +kernel
theorem xc62_59 : block (columnOK false false xv62 ws radial62) 59 1 = true := by decide +kernel
theorem xc62_60 : block (columnOK false false xv62 ws radial62) 60 1 = true := by decide +kernel
theorem xc62 : every (columnOK false false xv62 ws radial62) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc62_0 xc62_1 rfl rfl) xc62_2 rfl rfl) xc62_3 rfl rfl) xc62_4 rfl rfl) xc62_5 rfl rfl) xc62_6 rfl rfl) xc62_7 rfl rfl) xc62_8 rfl rfl) xc62_9 rfl rfl) xc62_10 rfl rfl) xc62_11 rfl rfl) xc62_12 rfl rfl) xc62_13 rfl rfl) xc62_14 rfl rfl) xc62_15 rfl rfl) xc62_16 rfl rfl) xc62_17 rfl rfl) xc62_18 rfl rfl) xc62_19 rfl rfl) xc62_20 rfl rfl) xc62_21 rfl rfl) xc62_22 rfl rfl) xc62_23 rfl rfl) xc62_24 rfl rfl) xc62_25 rfl rfl) xc62_26 rfl rfl) xc62_27 rfl rfl) xc62_28 rfl rfl) xc62_29 rfl rfl) xc62_30 rfl rfl) xc62_31 rfl rfl) xc62_32 rfl rfl) xc62_33 rfl rfl) xc62_34 rfl rfl) xc62_35 rfl rfl) xc62_36 rfl rfl) xc62_37 rfl rfl) xc62_38 rfl rfl) xc62_39 rfl rfl) xc62_40 rfl rfl) xc62_41 rfl rfl) xc62_42 rfl rfl) xc62_43 rfl rfl) xc62_44 rfl rfl) xc62_45 rfl rfl) xc62_46 rfl rfl) xc62_47 rfl rfl) xc62_48 rfl rfl) xc62_49 rfl rfl) xc62_50 rfl rfl) xc62_51 rfl rfl) xc62_52 rfl rfl) xc62_53 rfl rfl) xc62_54 rfl rfl) xc62_55 rfl rfl) xc62_56 rfl rfl) xc62_57 rfl rfl) xc62_58 rfl rfl) xc62_59 rfl rfl) xc62_60 rfl rfl)
theorem xl62 : link 514 false false (evenRows (read x62)) xv62 ws radial62 = true :=
  linkFull xt62 xc62 (by decide +kernel)
