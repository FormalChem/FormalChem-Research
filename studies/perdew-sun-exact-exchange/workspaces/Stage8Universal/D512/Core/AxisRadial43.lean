import Stage8Universal.D512.Core.AxesD512_11
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x43 : Data := xTaylor 43
theorem xr43_0 : block (radChecks 43 x43) 0 80 = true := radBlock_to_block 43 x43 0 80 (by decide +kernel)
theorem xr43_1 : block (radChecks 43 x43) 80 80 = true := radBlock_to_block 43 x43 80 80 (by decide +kernel)
theorem xr43_2 : block (radChecks 43 x43) 160 80 = true := radBlock_to_block 43 x43 160 80 (by decide +kernel)
theorem xr43_3 : block (radChecks 43 x43) 240 80 = true := radBlock_to_block 43 x43 240 80 (by decide +kernel)
theorem xr43_4 : block (radChecks 43 x43) 320 80 = true := radBlock_to_block 43 x43 320 80 (by decide +kernel)
theorem xr43_5 : block (radChecks 43 x43) 400 80 = true := radBlock_to_block 43 x43 400 80 (by decide +kernel)
theorem xr43_6 : block (radChecks 43 x43) 480 80 = true := radBlock_to_block 43 x43 480 80 (by decide +kernel)
theorem xr43_7 : block (radChecks 43 x43) 560 80 = true := radBlock_to_block 43 x43 560 80 (by decide +kernel)
theorem xr43_8 : block (radChecks 43 x43) 640 80 = true := radBlock_to_block 43 x43 640 80 (by decide +kernel)
theorem xr43_9 : block (radChecks 43 x43) 720 80 = true := radBlock_to_block 43 x43 720 80 (by decide +kernel)
theorem xr43_10 : block (radChecks 43 x43) 800 80 = true := radBlock_to_block 43 x43 800 80 (by decide +kernel)
theorem xr43_11 : block (radChecks 43 x43) 880 80 = true := radBlock_to_block 43 x43 880 80 (by decide +kernel)
theorem xr43_12 : block (radChecks 43 x43) 960 65 = true := radBlock_to_block 43 x43 960 65 (by decide +kernel)
theorem xr43 : radialOK (xcell 43) (read x43) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr43_0 xr43_1 rfl rfl) xr43_2 rfl rfl) xr43_3 rfl rfl) xr43_4 rfl rfl) xr43_5 rfl rfl) xr43_6 rfl rfl) xr43_7 rfl rfl) xr43_8 rfl rfl) xr43_9 rfl rfl) xr43_10 rfl rfl) xr43_11 rfl rfl) xr43_12 rfl rfl) (by decide +kernel)

def xv43 : PackedRows := xPacked 43
theorem xt43_0 : block (taylorOK (evenRows (read x43)) xv43) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 0 65 (by decide +kernel)
theorem xt43_1 : block (taylorOK (evenRows (read x43)) xv43) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 65 65 (by decide +kernel)
theorem xt43_2 : block (taylorOK (evenRows (read x43)) xv43) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 130 65 (by decide +kernel)
theorem xt43_3 : block (taylorOK (evenRows (read x43)) xv43) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 195 65 (by decide +kernel)
theorem xt43_4 : block (taylorOK (evenRows (read x43)) xv43) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 260 65 (by decide +kernel)
theorem xt43_5 : block (taylorOK (evenRows (read x43)) xv43) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 325 65 (by decide +kernel)
theorem xt43_6 : block (taylorOK (evenRows (read x43)) xv43) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 390 65 (by decide +kernel)
theorem xt43_7 : block (taylorOK (evenRows (read x43)) xv43) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x43 xv43 455 59 (by decide +kernel)
theorem xt43 : every (taylorOK (evenRows (read x43)) xv43) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt43_0 xt43_1 rfl rfl) xt43_2 rfl rfl) xt43_3 rfl rfl) xt43_4 rfl rfl) xt43_5 rfl rfl) xt43_6 rfl rfl) xt43_7 rfl rfl)
theorem xc43_0 : block (columnOK false false xv43 ws radial43) 0 1 = true := by decide +kernel
theorem xc43_1 : block (columnOK false false xv43 ws radial43) 1 1 = true := by decide +kernel
theorem xc43_2 : block (columnOK false false xv43 ws radial43) 2 1 = true := by decide +kernel
theorem xc43_3 : block (columnOK false false xv43 ws radial43) 3 1 = true := by decide +kernel
theorem xc43_4 : block (columnOK false false xv43 ws radial43) 4 1 = true := by decide +kernel
theorem xc43_5 : block (columnOK false false xv43 ws radial43) 5 1 = true := by decide +kernel
theorem xc43_6 : block (columnOK false false xv43 ws radial43) 6 1 = true := by decide +kernel
theorem xc43_7 : block (columnOK false false xv43 ws radial43) 7 1 = true := by decide +kernel
theorem xc43_8 : block (columnOK false false xv43 ws radial43) 8 1 = true := by decide +kernel
theorem xc43_9 : block (columnOK false false xv43 ws radial43) 9 1 = true := by decide +kernel
theorem xc43_10 : block (columnOK false false xv43 ws radial43) 10 1 = true := by decide +kernel
theorem xc43_11 : block (columnOK false false xv43 ws radial43) 11 1 = true := by decide +kernel
theorem xc43_12 : block (columnOK false false xv43 ws radial43) 12 1 = true := by decide +kernel
theorem xc43_13 : block (columnOK false false xv43 ws radial43) 13 1 = true := by decide +kernel
theorem xc43_14 : block (columnOK false false xv43 ws radial43) 14 1 = true := by decide +kernel
theorem xc43_15 : block (columnOK false false xv43 ws radial43) 15 1 = true := by decide +kernel
theorem xc43_16 : block (columnOK false false xv43 ws radial43) 16 1 = true := by decide +kernel
theorem xc43_17 : block (columnOK false false xv43 ws radial43) 17 1 = true := by decide +kernel
theorem xc43_18 : block (columnOK false false xv43 ws radial43) 18 1 = true := by decide +kernel
theorem xc43_19 : block (columnOK false false xv43 ws radial43) 19 1 = true := by decide +kernel
theorem xc43_20 : block (columnOK false false xv43 ws radial43) 20 1 = true := by decide +kernel
theorem xc43_21 : block (columnOK false false xv43 ws radial43) 21 1 = true := by decide +kernel
theorem xc43_22 : block (columnOK false false xv43 ws radial43) 22 1 = true := by decide +kernel
theorem xc43_23 : block (columnOK false false xv43 ws radial43) 23 1 = true := by decide +kernel
theorem xc43_24 : block (columnOK false false xv43 ws radial43) 24 1 = true := by decide +kernel
theorem xc43_25 : block (columnOK false false xv43 ws radial43) 25 1 = true := by decide +kernel
theorem xc43_26 : block (columnOK false false xv43 ws radial43) 26 1 = true := by decide +kernel
theorem xc43_27 : block (columnOK false false xv43 ws radial43) 27 1 = true := by decide +kernel
theorem xc43_28 : block (columnOK false false xv43 ws radial43) 28 1 = true := by decide +kernel
theorem xc43_29 : block (columnOK false false xv43 ws radial43) 29 1 = true := by decide +kernel
theorem xc43_30 : block (columnOK false false xv43 ws radial43) 30 1 = true := by decide +kernel
theorem xc43_31 : block (columnOK false false xv43 ws radial43) 31 1 = true := by decide +kernel
theorem xc43_32 : block (columnOK false false xv43 ws radial43) 32 1 = true := by decide +kernel
theorem xc43_33 : block (columnOK false false xv43 ws radial43) 33 1 = true := by decide +kernel
theorem xc43_34 : block (columnOK false false xv43 ws radial43) 34 1 = true := by decide +kernel
theorem xc43_35 : block (columnOK false false xv43 ws radial43) 35 1 = true := by decide +kernel
theorem xc43_36 : block (columnOK false false xv43 ws radial43) 36 1 = true := by decide +kernel
theorem xc43_37 : block (columnOK false false xv43 ws radial43) 37 1 = true := by decide +kernel
theorem xc43_38 : block (columnOK false false xv43 ws radial43) 38 1 = true := by decide +kernel
theorem xc43_39 : block (columnOK false false xv43 ws radial43) 39 1 = true := by decide +kernel
theorem xc43_40 : block (columnOK false false xv43 ws radial43) 40 1 = true := by decide +kernel
theorem xc43_41 : block (columnOK false false xv43 ws radial43) 41 1 = true := by decide +kernel
theorem xc43_42 : block (columnOK false false xv43 ws radial43) 42 1 = true := by decide +kernel
theorem xc43_43 : block (columnOK false false xv43 ws radial43) 43 1 = true := by decide +kernel
theorem xc43_44 : block (columnOK false false xv43 ws radial43) 44 1 = true := by decide +kernel
theorem xc43_45 : block (columnOK false false xv43 ws radial43) 45 1 = true := by decide +kernel
theorem xc43_46 : block (columnOK false false xv43 ws radial43) 46 1 = true := by decide +kernel
theorem xc43_47 : block (columnOK false false xv43 ws radial43) 47 1 = true := by decide +kernel
theorem xc43_48 : block (columnOK false false xv43 ws radial43) 48 1 = true := by decide +kernel
theorem xc43_49 : block (columnOK false false xv43 ws radial43) 49 1 = true := by decide +kernel
theorem xc43_50 : block (columnOK false false xv43 ws radial43) 50 1 = true := by decide +kernel
theorem xc43_51 : block (columnOK false false xv43 ws radial43) 51 1 = true := by decide +kernel
theorem xc43_52 : block (columnOK false false xv43 ws radial43) 52 1 = true := by decide +kernel
theorem xc43_53 : block (columnOK false false xv43 ws radial43) 53 1 = true := by decide +kernel
theorem xc43_54 : block (columnOK false false xv43 ws radial43) 54 1 = true := by decide +kernel
theorem xc43_55 : block (columnOK false false xv43 ws radial43) 55 1 = true := by decide +kernel
theorem xc43_56 : block (columnOK false false xv43 ws radial43) 56 1 = true := by decide +kernel
theorem xc43_57 : block (columnOK false false xv43 ws radial43) 57 1 = true := by decide +kernel
theorem xc43_58 : block (columnOK false false xv43 ws radial43) 58 1 = true := by decide +kernel
theorem xc43_59 : block (columnOK false false xv43 ws radial43) 59 1 = true := by decide +kernel
theorem xc43_60 : block (columnOK false false xv43 ws radial43) 60 1 = true := by decide +kernel
theorem xc43 : every (columnOK false false xv43 ws radial43) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc43_0 xc43_1 rfl rfl) xc43_2 rfl rfl) xc43_3 rfl rfl) xc43_4 rfl rfl) xc43_5 rfl rfl) xc43_6 rfl rfl) xc43_7 rfl rfl) xc43_8 rfl rfl) xc43_9 rfl rfl) xc43_10 rfl rfl) xc43_11 rfl rfl) xc43_12 rfl rfl) xc43_13 rfl rfl) xc43_14 rfl rfl) xc43_15 rfl rfl) xc43_16 rfl rfl) xc43_17 rfl rfl) xc43_18 rfl rfl) xc43_19 rfl rfl) xc43_20 rfl rfl) xc43_21 rfl rfl) xc43_22 rfl rfl) xc43_23 rfl rfl) xc43_24 rfl rfl) xc43_25 rfl rfl) xc43_26 rfl rfl) xc43_27 rfl rfl) xc43_28 rfl rfl) xc43_29 rfl rfl) xc43_30 rfl rfl) xc43_31 rfl rfl) xc43_32 rfl rfl) xc43_33 rfl rfl) xc43_34 rfl rfl) xc43_35 rfl rfl) xc43_36 rfl rfl) xc43_37 rfl rfl) xc43_38 rfl rfl) xc43_39 rfl rfl) xc43_40 rfl rfl) xc43_41 rfl rfl) xc43_42 rfl rfl) xc43_43 rfl rfl) xc43_44 rfl rfl) xc43_45 rfl rfl) xc43_46 rfl rfl) xc43_47 rfl rfl) xc43_48 rfl rfl) xc43_49 rfl rfl) xc43_50 rfl rfl) xc43_51 rfl rfl) xc43_52 rfl rfl) xc43_53 rfl rfl) xc43_54 rfl rfl) xc43_55 rfl rfl) xc43_56 rfl rfl) xc43_57 rfl rfl) xc43_58 rfl rfl) xc43_59 rfl rfl) xc43_60 rfl rfl)
theorem xl43 : link 514 false false (evenRows (read x43)) xv43 ws radial43 = true :=
  linkFull xt43 xc43 (by decide +kernel)
