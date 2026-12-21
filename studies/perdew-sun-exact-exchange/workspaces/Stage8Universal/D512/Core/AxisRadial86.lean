import Stage8Universal.D512.Core.AxesD512_22
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x86 : Data := xTaylor 86
theorem xr86_0 : block (radChecks 86 x86) 0 80 = true := radBlock_to_block 86 x86 0 80 (by decide +kernel)
theorem xr86_1 : block (radChecks 86 x86) 80 80 = true := radBlock_to_block 86 x86 80 80 (by decide +kernel)
theorem xr86_2 : block (radChecks 86 x86) 160 80 = true := radBlock_to_block 86 x86 160 80 (by decide +kernel)
theorem xr86_3 : block (radChecks 86 x86) 240 80 = true := radBlock_to_block 86 x86 240 80 (by decide +kernel)
theorem xr86_4 : block (radChecks 86 x86) 320 80 = true := radBlock_to_block 86 x86 320 80 (by decide +kernel)
theorem xr86_5 : block (radChecks 86 x86) 400 80 = true := radBlock_to_block 86 x86 400 80 (by decide +kernel)
theorem xr86_6 : block (radChecks 86 x86) 480 80 = true := radBlock_to_block 86 x86 480 80 (by decide +kernel)
theorem xr86_7 : block (radChecks 86 x86) 560 80 = true := radBlock_to_block 86 x86 560 80 (by decide +kernel)
theorem xr86_8 : block (radChecks 86 x86) 640 80 = true := radBlock_to_block 86 x86 640 80 (by decide +kernel)
theorem xr86_9 : block (radChecks 86 x86) 720 80 = true := radBlock_to_block 86 x86 720 80 (by decide +kernel)
theorem xr86_10 : block (radChecks 86 x86) 800 80 = true := radBlock_to_block 86 x86 800 80 (by decide +kernel)
theorem xr86_11 : block (radChecks 86 x86) 880 80 = true := radBlock_to_block 86 x86 880 80 (by decide +kernel)
theorem xr86_12 : block (radChecks 86 x86) 960 65 = true := radBlock_to_block 86 x86 960 65 (by decide +kernel)
theorem xr86 : radialOK (xcell 86) (read x86) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr86_0 xr86_1 rfl rfl) xr86_2 rfl rfl) xr86_3 rfl rfl) xr86_4 rfl rfl) xr86_5 rfl rfl) xr86_6 rfl rfl) xr86_7 rfl rfl) xr86_8 rfl rfl) xr86_9 rfl rfl) xr86_10 rfl rfl) xr86_11 rfl rfl) xr86_12 rfl rfl) (by decide +kernel)

def xv86 : PackedRows := xPacked 86
theorem xt86_0 : block (taylorOK (evenRows (read x86)) xv86) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 0 65 (by decide +kernel)
theorem xt86_1 : block (taylorOK (evenRows (read x86)) xv86) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 65 65 (by decide +kernel)
theorem xt86_2 : block (taylorOK (evenRows (read x86)) xv86) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 130 65 (by decide +kernel)
theorem xt86_3 : block (taylorOK (evenRows (read x86)) xv86) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 195 65 (by decide +kernel)
theorem xt86_4 : block (taylorOK (evenRows (read x86)) xv86) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 260 65 (by decide +kernel)
theorem xt86_5 : block (taylorOK (evenRows (read x86)) xv86) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 325 65 (by decide +kernel)
theorem xt86_6 : block (taylorOK (evenRows (read x86)) xv86) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 390 65 (by decide +kernel)
theorem xt86_7 : block (taylorOK (evenRows (read x86)) xv86) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x86 xv86 455 59 (by decide +kernel)
theorem xt86 : every (taylorOK (evenRows (read x86)) xv86) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt86_0 xt86_1 rfl rfl) xt86_2 rfl rfl) xt86_3 rfl rfl) xt86_4 rfl rfl) xt86_5 rfl rfl) xt86_6 rfl rfl) xt86_7 rfl rfl)
theorem xc86_0 : block (columnOK false false xv86 ws radial86) 0 1 = true := by decide +kernel
theorem xc86_1 : block (columnOK false false xv86 ws radial86) 1 1 = true := by decide +kernel
theorem xc86_2 : block (columnOK false false xv86 ws radial86) 2 1 = true := by decide +kernel
theorem xc86_3 : block (columnOK false false xv86 ws radial86) 3 1 = true := by decide +kernel
theorem xc86_4 : block (columnOK false false xv86 ws radial86) 4 1 = true := by decide +kernel
theorem xc86_5 : block (columnOK false false xv86 ws radial86) 5 1 = true := by decide +kernel
theorem xc86_6 : block (columnOK false false xv86 ws radial86) 6 1 = true := by decide +kernel
theorem xc86_7 : block (columnOK false false xv86 ws radial86) 7 1 = true := by decide +kernel
theorem xc86_8 : block (columnOK false false xv86 ws radial86) 8 1 = true := by decide +kernel
theorem xc86_9 : block (columnOK false false xv86 ws radial86) 9 1 = true := by decide +kernel
theorem xc86_10 : block (columnOK false false xv86 ws radial86) 10 1 = true := by decide +kernel
theorem xc86_11 : block (columnOK false false xv86 ws radial86) 11 1 = true := by decide +kernel
theorem xc86_12 : block (columnOK false false xv86 ws radial86) 12 1 = true := by decide +kernel
theorem xc86_13 : block (columnOK false false xv86 ws radial86) 13 1 = true := by decide +kernel
theorem xc86_14 : block (columnOK false false xv86 ws radial86) 14 1 = true := by decide +kernel
theorem xc86_15 : block (columnOK false false xv86 ws radial86) 15 1 = true := by decide +kernel
theorem xc86_16 : block (columnOK false false xv86 ws radial86) 16 1 = true := by decide +kernel
theorem xc86_17 : block (columnOK false false xv86 ws radial86) 17 1 = true := by decide +kernel
theorem xc86_18 : block (columnOK false false xv86 ws radial86) 18 1 = true := by decide +kernel
theorem xc86_19 : block (columnOK false false xv86 ws radial86) 19 1 = true := by decide +kernel
theorem xc86_20 : block (columnOK false false xv86 ws radial86) 20 1 = true := by decide +kernel
theorem xc86_21 : block (columnOK false false xv86 ws radial86) 21 1 = true := by decide +kernel
theorem xc86_22 : block (columnOK false false xv86 ws radial86) 22 1 = true := by decide +kernel
theorem xc86_23 : block (columnOK false false xv86 ws radial86) 23 1 = true := by decide +kernel
theorem xc86_24 : block (columnOK false false xv86 ws radial86) 24 1 = true := by decide +kernel
theorem xc86_25 : block (columnOK false false xv86 ws radial86) 25 1 = true := by decide +kernel
theorem xc86_26 : block (columnOK false false xv86 ws radial86) 26 1 = true := by decide +kernel
theorem xc86_27 : block (columnOK false false xv86 ws radial86) 27 1 = true := by decide +kernel
theorem xc86_28 : block (columnOK false false xv86 ws radial86) 28 1 = true := by decide +kernel
theorem xc86_29 : block (columnOK false false xv86 ws radial86) 29 1 = true := by decide +kernel
theorem xc86_30 : block (columnOK false false xv86 ws radial86) 30 1 = true := by decide +kernel
theorem xc86_31 : block (columnOK false false xv86 ws radial86) 31 1 = true := by decide +kernel
theorem xc86_32 : block (columnOK false false xv86 ws radial86) 32 1 = true := by decide +kernel
theorem xc86_33 : block (columnOK false false xv86 ws radial86) 33 1 = true := by decide +kernel
theorem xc86_34 : block (columnOK false false xv86 ws radial86) 34 1 = true := by decide +kernel
theorem xc86_35 : block (columnOK false false xv86 ws radial86) 35 1 = true := by decide +kernel
theorem xc86_36 : block (columnOK false false xv86 ws radial86) 36 1 = true := by decide +kernel
theorem xc86_37 : block (columnOK false false xv86 ws radial86) 37 1 = true := by decide +kernel
theorem xc86_38 : block (columnOK false false xv86 ws radial86) 38 1 = true := by decide +kernel
theorem xc86_39 : block (columnOK false false xv86 ws radial86) 39 1 = true := by decide +kernel
theorem xc86_40 : block (columnOK false false xv86 ws radial86) 40 1 = true := by decide +kernel
theorem xc86_41 : block (columnOK false false xv86 ws radial86) 41 1 = true := by decide +kernel
theorem xc86_42 : block (columnOK false false xv86 ws radial86) 42 1 = true := by decide +kernel
theorem xc86_43 : block (columnOK false false xv86 ws radial86) 43 1 = true := by decide +kernel
theorem xc86_44 : block (columnOK false false xv86 ws radial86) 44 1 = true := by decide +kernel
theorem xc86_45 : block (columnOK false false xv86 ws radial86) 45 1 = true := by decide +kernel
theorem xc86_46 : block (columnOK false false xv86 ws radial86) 46 1 = true := by decide +kernel
theorem xc86_47 : block (columnOK false false xv86 ws radial86) 47 1 = true := by decide +kernel
theorem xc86_48 : block (columnOK false false xv86 ws radial86) 48 1 = true := by decide +kernel
theorem xc86_49 : block (columnOK false false xv86 ws radial86) 49 1 = true := by decide +kernel
theorem xc86_50 : block (columnOK false false xv86 ws radial86) 50 1 = true := by decide +kernel
theorem xc86_51 : block (columnOK false false xv86 ws radial86) 51 1 = true := by decide +kernel
theorem xc86_52 : block (columnOK false false xv86 ws radial86) 52 1 = true := by decide +kernel
theorem xc86_53 : block (columnOK false false xv86 ws radial86) 53 1 = true := by decide +kernel
theorem xc86_54 : block (columnOK false false xv86 ws radial86) 54 1 = true := by decide +kernel
theorem xc86_55 : block (columnOK false false xv86 ws radial86) 55 1 = true := by decide +kernel
theorem xc86_56 : block (columnOK false false xv86 ws radial86) 56 1 = true := by decide +kernel
theorem xc86_57 : block (columnOK false false xv86 ws radial86) 57 1 = true := by decide +kernel
theorem xc86_58 : block (columnOK false false xv86 ws radial86) 58 1 = true := by decide +kernel
theorem xc86_59 : block (columnOK false false xv86 ws radial86) 59 1 = true := by decide +kernel
theorem xc86_60 : block (columnOK false false xv86 ws radial86) 60 1 = true := by decide +kernel
theorem xc86 : every (columnOK false false xv86 ws radial86) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc86_0 xc86_1 rfl rfl) xc86_2 rfl rfl) xc86_3 rfl rfl) xc86_4 rfl rfl) xc86_5 rfl rfl) xc86_6 rfl rfl) xc86_7 rfl rfl) xc86_8 rfl rfl) xc86_9 rfl rfl) xc86_10 rfl rfl) xc86_11 rfl rfl) xc86_12 rfl rfl) xc86_13 rfl rfl) xc86_14 rfl rfl) xc86_15 rfl rfl) xc86_16 rfl rfl) xc86_17 rfl rfl) xc86_18 rfl rfl) xc86_19 rfl rfl) xc86_20 rfl rfl) xc86_21 rfl rfl) xc86_22 rfl rfl) xc86_23 rfl rfl) xc86_24 rfl rfl) xc86_25 rfl rfl) xc86_26 rfl rfl) xc86_27 rfl rfl) xc86_28 rfl rfl) xc86_29 rfl rfl) xc86_30 rfl rfl) xc86_31 rfl rfl) xc86_32 rfl rfl) xc86_33 rfl rfl) xc86_34 rfl rfl) xc86_35 rfl rfl) xc86_36 rfl rfl) xc86_37 rfl rfl) xc86_38 rfl rfl) xc86_39 rfl rfl) xc86_40 rfl rfl) xc86_41 rfl rfl) xc86_42 rfl rfl) xc86_43 rfl rfl) xc86_44 rfl rfl) xc86_45 rfl rfl) xc86_46 rfl rfl) xc86_47 rfl rfl) xc86_48 rfl rfl) xc86_49 rfl rfl) xc86_50 rfl rfl) xc86_51 rfl rfl) xc86_52 rfl rfl) xc86_53 rfl rfl) xc86_54 rfl rfl) xc86_55 rfl rfl) xc86_56 rfl rfl) xc86_57 rfl rfl) xc86_58 rfl rfl) xc86_59 rfl rfl) xc86_60 rfl rfl)
theorem xl86 : link 514 false false (evenRows (read x86)) xv86 ws radial86 = true :=
  linkFull xt86 xc86 (by decide +kernel)
