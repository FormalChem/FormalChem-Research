import Stage8Universal.D512.Core.AxesD512_20
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x84 : Data := xTaylor 84
theorem xr84_0 : block (radChecks 84 x84) 0 80 = true := radBlock_to_block 84 x84 0 80 (by decide +kernel)
theorem xr84_1 : block (radChecks 84 x84) 80 80 = true := radBlock_to_block 84 x84 80 80 (by decide +kernel)
theorem xr84_2 : block (radChecks 84 x84) 160 80 = true := radBlock_to_block 84 x84 160 80 (by decide +kernel)
theorem xr84_3 : block (radChecks 84 x84) 240 80 = true := radBlock_to_block 84 x84 240 80 (by decide +kernel)
theorem xr84_4 : block (radChecks 84 x84) 320 80 = true := radBlock_to_block 84 x84 320 80 (by decide +kernel)
theorem xr84_5 : block (radChecks 84 x84) 400 80 = true := radBlock_to_block 84 x84 400 80 (by decide +kernel)
theorem xr84_6 : block (radChecks 84 x84) 480 80 = true := radBlock_to_block 84 x84 480 80 (by decide +kernel)
theorem xr84_7 : block (radChecks 84 x84) 560 80 = true := radBlock_to_block 84 x84 560 80 (by decide +kernel)
theorem xr84_8 : block (radChecks 84 x84) 640 80 = true := radBlock_to_block 84 x84 640 80 (by decide +kernel)
theorem xr84_9 : block (radChecks 84 x84) 720 80 = true := radBlock_to_block 84 x84 720 80 (by decide +kernel)
theorem xr84_10 : block (radChecks 84 x84) 800 80 = true := radBlock_to_block 84 x84 800 80 (by decide +kernel)
theorem xr84_11 : block (radChecks 84 x84) 880 80 = true := radBlock_to_block 84 x84 880 80 (by decide +kernel)
theorem xr84_12 : block (radChecks 84 x84) 960 65 = true := radBlock_to_block 84 x84 960 65 (by decide +kernel)
theorem xr84 : radialOK (xcell 84) (read x84) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr84_0 xr84_1 rfl rfl) xr84_2 rfl rfl) xr84_3 rfl rfl) xr84_4 rfl rfl) xr84_5 rfl rfl) xr84_6 rfl rfl) xr84_7 rfl rfl) xr84_8 rfl rfl) xr84_9 rfl rfl) xr84_10 rfl rfl) xr84_11 rfl rfl) xr84_12 rfl rfl) (by decide +kernel)

def xv84 : PackedRows := xPacked 84
theorem xt84_0 : block (taylorOK (evenRows (read x84)) xv84) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 0 65 (by decide +kernel)
theorem xt84_1 : block (taylorOK (evenRows (read x84)) xv84) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 65 65 (by decide +kernel)
theorem xt84_2 : block (taylorOK (evenRows (read x84)) xv84) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 130 65 (by decide +kernel)
theorem xt84_3 : block (taylorOK (evenRows (read x84)) xv84) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 195 65 (by decide +kernel)
theorem xt84_4 : block (taylorOK (evenRows (read x84)) xv84) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 260 65 (by decide +kernel)
theorem xt84_5 : block (taylorOK (evenRows (read x84)) xv84) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 325 65 (by decide +kernel)
theorem xt84_6 : block (taylorOK (evenRows (read x84)) xv84) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 390 65 (by decide +kernel)
theorem xt84_7 : block (taylorOK (evenRows (read x84)) xv84) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x84 xv84 455 59 (by decide +kernel)
theorem xt84 : every (taylorOK (evenRows (read x84)) xv84) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt84_0 xt84_1 rfl rfl) xt84_2 rfl rfl) xt84_3 rfl rfl) xt84_4 rfl rfl) xt84_5 rfl rfl) xt84_6 rfl rfl) xt84_7 rfl rfl)
theorem xc84_0 : block (columnOK false false xv84 ws radial84) 0 1 = true := by decide +kernel
theorem xc84_1 : block (columnOK false false xv84 ws radial84) 1 1 = true := by decide +kernel
theorem xc84_2 : block (columnOK false false xv84 ws radial84) 2 1 = true := by decide +kernel
theorem xc84_3 : block (columnOK false false xv84 ws radial84) 3 1 = true := by decide +kernel
theorem xc84_4 : block (columnOK false false xv84 ws radial84) 4 1 = true := by decide +kernel
theorem xc84_5 : block (columnOK false false xv84 ws radial84) 5 1 = true := by decide +kernel
theorem xc84_6 : block (columnOK false false xv84 ws radial84) 6 1 = true := by decide +kernel
theorem xc84_7 : block (columnOK false false xv84 ws radial84) 7 1 = true := by decide +kernel
theorem xc84_8 : block (columnOK false false xv84 ws radial84) 8 1 = true := by decide +kernel
theorem xc84_9 : block (columnOK false false xv84 ws radial84) 9 1 = true := by decide +kernel
theorem xc84_10 : block (columnOK false false xv84 ws radial84) 10 1 = true := by decide +kernel
theorem xc84_11 : block (columnOK false false xv84 ws radial84) 11 1 = true := by decide +kernel
theorem xc84_12 : block (columnOK false false xv84 ws radial84) 12 1 = true := by decide +kernel
theorem xc84_13 : block (columnOK false false xv84 ws radial84) 13 1 = true := by decide +kernel
theorem xc84_14 : block (columnOK false false xv84 ws radial84) 14 1 = true := by decide +kernel
theorem xc84_15 : block (columnOK false false xv84 ws radial84) 15 1 = true := by decide +kernel
theorem xc84_16 : block (columnOK false false xv84 ws radial84) 16 1 = true := by decide +kernel
theorem xc84_17 : block (columnOK false false xv84 ws radial84) 17 1 = true := by decide +kernel
theorem xc84_18 : block (columnOK false false xv84 ws radial84) 18 1 = true := by decide +kernel
theorem xc84_19 : block (columnOK false false xv84 ws radial84) 19 1 = true := by decide +kernel
theorem xc84_20 : block (columnOK false false xv84 ws radial84) 20 1 = true := by decide +kernel
theorem xc84_21 : block (columnOK false false xv84 ws radial84) 21 1 = true := by decide +kernel
theorem xc84_22 : block (columnOK false false xv84 ws radial84) 22 1 = true := by decide +kernel
theorem xc84_23 : block (columnOK false false xv84 ws radial84) 23 1 = true := by decide +kernel
theorem xc84_24 : block (columnOK false false xv84 ws radial84) 24 1 = true := by decide +kernel
theorem xc84_25 : block (columnOK false false xv84 ws radial84) 25 1 = true := by decide +kernel
theorem xc84_26 : block (columnOK false false xv84 ws radial84) 26 1 = true := by decide +kernel
theorem xc84_27 : block (columnOK false false xv84 ws radial84) 27 1 = true := by decide +kernel
theorem xc84_28 : block (columnOK false false xv84 ws radial84) 28 1 = true := by decide +kernel
theorem xc84_29 : block (columnOK false false xv84 ws radial84) 29 1 = true := by decide +kernel
theorem xc84_30 : block (columnOK false false xv84 ws radial84) 30 1 = true := by decide +kernel
theorem xc84_31 : block (columnOK false false xv84 ws radial84) 31 1 = true := by decide +kernel
theorem xc84_32 : block (columnOK false false xv84 ws radial84) 32 1 = true := by decide +kernel
theorem xc84_33 : block (columnOK false false xv84 ws radial84) 33 1 = true := by decide +kernel
theorem xc84_34 : block (columnOK false false xv84 ws radial84) 34 1 = true := by decide +kernel
theorem xc84_35 : block (columnOK false false xv84 ws radial84) 35 1 = true := by decide +kernel
theorem xc84_36 : block (columnOK false false xv84 ws radial84) 36 1 = true := by decide +kernel
theorem xc84_37 : block (columnOK false false xv84 ws radial84) 37 1 = true := by decide +kernel
theorem xc84_38 : block (columnOK false false xv84 ws radial84) 38 1 = true := by decide +kernel
theorem xc84_39 : block (columnOK false false xv84 ws radial84) 39 1 = true := by decide +kernel
theorem xc84_40 : block (columnOK false false xv84 ws radial84) 40 1 = true := by decide +kernel
theorem xc84_41 : block (columnOK false false xv84 ws radial84) 41 1 = true := by decide +kernel
theorem xc84_42 : block (columnOK false false xv84 ws radial84) 42 1 = true := by decide +kernel
theorem xc84_43 : block (columnOK false false xv84 ws radial84) 43 1 = true := by decide +kernel
theorem xc84_44 : block (columnOK false false xv84 ws radial84) 44 1 = true := by decide +kernel
theorem xc84_45 : block (columnOK false false xv84 ws radial84) 45 1 = true := by decide +kernel
theorem xc84_46 : block (columnOK false false xv84 ws radial84) 46 1 = true := by decide +kernel
theorem xc84_47 : block (columnOK false false xv84 ws radial84) 47 1 = true := by decide +kernel
theorem xc84_48 : block (columnOK false false xv84 ws radial84) 48 1 = true := by decide +kernel
theorem xc84_49 : block (columnOK false false xv84 ws radial84) 49 1 = true := by decide +kernel
theorem xc84_50 : block (columnOK false false xv84 ws radial84) 50 1 = true := by decide +kernel
theorem xc84_51 : block (columnOK false false xv84 ws radial84) 51 1 = true := by decide +kernel
theorem xc84_52 : block (columnOK false false xv84 ws radial84) 52 1 = true := by decide +kernel
theorem xc84_53 : block (columnOK false false xv84 ws radial84) 53 1 = true := by decide +kernel
theorem xc84_54 : block (columnOK false false xv84 ws radial84) 54 1 = true := by decide +kernel
theorem xc84_55 : block (columnOK false false xv84 ws radial84) 55 1 = true := by decide +kernel
theorem xc84_56 : block (columnOK false false xv84 ws radial84) 56 1 = true := by decide +kernel
theorem xc84_57 : block (columnOK false false xv84 ws radial84) 57 1 = true := by decide +kernel
theorem xc84_58 : block (columnOK false false xv84 ws radial84) 58 1 = true := by decide +kernel
theorem xc84_59 : block (columnOK false false xv84 ws radial84) 59 1 = true := by decide +kernel
theorem xc84_60 : block (columnOK false false xv84 ws radial84) 60 1 = true := by decide +kernel
theorem xc84 : every (columnOK false false xv84 ws radial84) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc84_0 xc84_1 rfl rfl) xc84_2 rfl rfl) xc84_3 rfl rfl) xc84_4 rfl rfl) xc84_5 rfl rfl) xc84_6 rfl rfl) xc84_7 rfl rfl) xc84_8 rfl rfl) xc84_9 rfl rfl) xc84_10 rfl rfl) xc84_11 rfl rfl) xc84_12 rfl rfl) xc84_13 rfl rfl) xc84_14 rfl rfl) xc84_15 rfl rfl) xc84_16 rfl rfl) xc84_17 rfl rfl) xc84_18 rfl rfl) xc84_19 rfl rfl) xc84_20 rfl rfl) xc84_21 rfl rfl) xc84_22 rfl rfl) xc84_23 rfl rfl) xc84_24 rfl rfl) xc84_25 rfl rfl) xc84_26 rfl rfl) xc84_27 rfl rfl) xc84_28 rfl rfl) xc84_29 rfl rfl) xc84_30 rfl rfl) xc84_31 rfl rfl) xc84_32 rfl rfl) xc84_33 rfl rfl) xc84_34 rfl rfl) xc84_35 rfl rfl) xc84_36 rfl rfl) xc84_37 rfl rfl) xc84_38 rfl rfl) xc84_39 rfl rfl) xc84_40 rfl rfl) xc84_41 rfl rfl) xc84_42 rfl rfl) xc84_43 rfl rfl) xc84_44 rfl rfl) xc84_45 rfl rfl) xc84_46 rfl rfl) xc84_47 rfl rfl) xc84_48 rfl rfl) xc84_49 rfl rfl) xc84_50 rfl rfl) xc84_51 rfl rfl) xc84_52 rfl rfl) xc84_53 rfl rfl) xc84_54 rfl rfl) xc84_55 rfl rfl) xc84_56 rfl rfl) xc84_57 rfl rfl) xc84_58 rfl rfl) xc84_59 rfl rfl) xc84_60 rfl rfl)
theorem xl84 : link 514 false false (evenRows (read x84)) xv84 ws radial84 = true :=
  linkFull xt84 xc84 (by decide +kernel)
