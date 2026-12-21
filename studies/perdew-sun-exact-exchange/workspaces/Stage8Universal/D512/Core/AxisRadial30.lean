import Stage8Universal.D512.Core.AxesD512_30
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x30 : Data := xTaylor 30
theorem xr30_0 : block (radChecks 30 x30) 0 80 = true := radBlock_to_block 30 x30 0 80 (by decide +kernel)
theorem xr30_1 : block (radChecks 30 x30) 80 80 = true := radBlock_to_block 30 x30 80 80 (by decide +kernel)
theorem xr30_2 : block (radChecks 30 x30) 160 80 = true := radBlock_to_block 30 x30 160 80 (by decide +kernel)
theorem xr30_3 : block (radChecks 30 x30) 240 80 = true := radBlock_to_block 30 x30 240 80 (by decide +kernel)
theorem xr30_4 : block (radChecks 30 x30) 320 80 = true := radBlock_to_block 30 x30 320 80 (by decide +kernel)
theorem xr30_5 : block (radChecks 30 x30) 400 80 = true := radBlock_to_block 30 x30 400 80 (by decide +kernel)
theorem xr30_6 : block (radChecks 30 x30) 480 80 = true := radBlock_to_block 30 x30 480 80 (by decide +kernel)
theorem xr30_7 : block (radChecks 30 x30) 560 80 = true := radBlock_to_block 30 x30 560 80 (by decide +kernel)
theorem xr30_8 : block (radChecks 30 x30) 640 80 = true := radBlock_to_block 30 x30 640 80 (by decide +kernel)
theorem xr30_9 : block (radChecks 30 x30) 720 80 = true := radBlock_to_block 30 x30 720 80 (by decide +kernel)
theorem xr30_10 : block (radChecks 30 x30) 800 80 = true := radBlock_to_block 30 x30 800 80 (by decide +kernel)
theorem xr30_11 : block (radChecks 30 x30) 880 80 = true := radBlock_to_block 30 x30 880 80 (by decide +kernel)
theorem xr30_12 : block (radChecks 30 x30) 960 65 = true := radBlock_to_block 30 x30 960 65 (by decide +kernel)
theorem xr30 : radialOK (xcell 30) (read x30) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr30_0 xr30_1 rfl rfl) xr30_2 rfl rfl) xr30_3 rfl rfl) xr30_4 rfl rfl) xr30_5 rfl rfl) xr30_6 rfl rfl) xr30_7 rfl rfl) xr30_8 rfl rfl) xr30_9 rfl rfl) xr30_10 rfl rfl) xr30_11 rfl rfl) xr30_12 rfl rfl) (by decide +kernel)

def xv30 : PackedRows := xPacked 30
theorem xt30_0 : block (taylorOK (evenRows (read x30)) xv30) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 0 65 (by decide +kernel)
theorem xt30_1 : block (taylorOK (evenRows (read x30)) xv30) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 65 65 (by decide +kernel)
theorem xt30_2 : block (taylorOK (evenRows (read x30)) xv30) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 130 65 (by decide +kernel)
theorem xt30_3 : block (taylorOK (evenRows (read x30)) xv30) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 195 65 (by decide +kernel)
theorem xt30_4 : block (taylorOK (evenRows (read x30)) xv30) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 260 65 (by decide +kernel)
theorem xt30_5 : block (taylorOK (evenRows (read x30)) xv30) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 325 65 (by decide +kernel)
theorem xt30_6 : block (taylorOK (evenRows (read x30)) xv30) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 390 65 (by decide +kernel)
theorem xt30_7 : block (taylorOK (evenRows (read x30)) xv30) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x30 xv30 455 59 (by decide +kernel)
theorem xt30 : every (taylorOK (evenRows (read x30)) xv30) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt30_0 xt30_1 rfl rfl) xt30_2 rfl rfl) xt30_3 rfl rfl) xt30_4 rfl rfl) xt30_5 rfl rfl) xt30_6 rfl rfl) xt30_7 rfl rfl)
theorem xc30_0 : block (columnOK false false xv30 ws radial30) 0 1 = true := by decide +kernel
theorem xc30_1 : block (columnOK false false xv30 ws radial30) 1 1 = true := by decide +kernel
theorem xc30_2 : block (columnOK false false xv30 ws radial30) 2 1 = true := by decide +kernel
theorem xc30_3 : block (columnOK false false xv30 ws radial30) 3 1 = true := by decide +kernel
theorem xc30_4 : block (columnOK false false xv30 ws radial30) 4 1 = true := by decide +kernel
theorem xc30_5 : block (columnOK false false xv30 ws radial30) 5 1 = true := by decide +kernel
theorem xc30_6 : block (columnOK false false xv30 ws radial30) 6 1 = true := by decide +kernel
theorem xc30_7 : block (columnOK false false xv30 ws radial30) 7 1 = true := by decide +kernel
theorem xc30_8 : block (columnOK false false xv30 ws radial30) 8 1 = true := by decide +kernel
theorem xc30_9 : block (columnOK false false xv30 ws radial30) 9 1 = true := by decide +kernel
theorem xc30_10 : block (columnOK false false xv30 ws radial30) 10 1 = true := by decide +kernel
theorem xc30_11 : block (columnOK false false xv30 ws radial30) 11 1 = true := by decide +kernel
theorem xc30_12 : block (columnOK false false xv30 ws radial30) 12 1 = true := by decide +kernel
theorem xc30_13 : block (columnOK false false xv30 ws radial30) 13 1 = true := by decide +kernel
theorem xc30_14 : block (columnOK false false xv30 ws radial30) 14 1 = true := by decide +kernel
theorem xc30_15 : block (columnOK false false xv30 ws radial30) 15 1 = true := by decide +kernel
theorem xc30_16 : block (columnOK false false xv30 ws radial30) 16 1 = true := by decide +kernel
theorem xc30_17 : block (columnOK false false xv30 ws radial30) 17 1 = true := by decide +kernel
theorem xc30_18 : block (columnOK false false xv30 ws radial30) 18 1 = true := by decide +kernel
theorem xc30_19 : block (columnOK false false xv30 ws radial30) 19 1 = true := by decide +kernel
theorem xc30_20 : block (columnOK false false xv30 ws radial30) 20 1 = true := by decide +kernel
theorem xc30_21 : block (columnOK false false xv30 ws radial30) 21 1 = true := by decide +kernel
theorem xc30_22 : block (columnOK false false xv30 ws radial30) 22 1 = true := by decide +kernel
theorem xc30_23 : block (columnOK false false xv30 ws radial30) 23 1 = true := by decide +kernel
theorem xc30_24 : block (columnOK false false xv30 ws radial30) 24 1 = true := by decide +kernel
theorem xc30_25 : block (columnOK false false xv30 ws radial30) 25 1 = true := by decide +kernel
theorem xc30_26 : block (columnOK false false xv30 ws radial30) 26 1 = true := by decide +kernel
theorem xc30_27 : block (columnOK false false xv30 ws radial30) 27 1 = true := by decide +kernel
theorem xc30_28 : block (columnOK false false xv30 ws radial30) 28 1 = true := by decide +kernel
theorem xc30_29 : block (columnOK false false xv30 ws radial30) 29 1 = true := by decide +kernel
theorem xc30_30 : block (columnOK false false xv30 ws radial30) 30 1 = true := by decide +kernel
theorem xc30_31 : block (columnOK false false xv30 ws radial30) 31 1 = true := by decide +kernel
theorem xc30_32 : block (columnOK false false xv30 ws radial30) 32 1 = true := by decide +kernel
theorem xc30_33 : block (columnOK false false xv30 ws radial30) 33 1 = true := by decide +kernel
theorem xc30_34 : block (columnOK false false xv30 ws radial30) 34 1 = true := by decide +kernel
theorem xc30_35 : block (columnOK false false xv30 ws radial30) 35 1 = true := by decide +kernel
theorem xc30_36 : block (columnOK false false xv30 ws radial30) 36 1 = true := by decide +kernel
theorem xc30_37 : block (columnOK false false xv30 ws radial30) 37 1 = true := by decide +kernel
theorem xc30_38 : block (columnOK false false xv30 ws radial30) 38 1 = true := by decide +kernel
theorem xc30_39 : block (columnOK false false xv30 ws radial30) 39 1 = true := by decide +kernel
theorem xc30_40 : block (columnOK false false xv30 ws radial30) 40 1 = true := by decide +kernel
theorem xc30_41 : block (columnOK false false xv30 ws radial30) 41 1 = true := by decide +kernel
theorem xc30_42 : block (columnOK false false xv30 ws radial30) 42 1 = true := by decide +kernel
theorem xc30_43 : block (columnOK false false xv30 ws radial30) 43 1 = true := by decide +kernel
theorem xc30_44 : block (columnOK false false xv30 ws radial30) 44 1 = true := by decide +kernel
theorem xc30_45 : block (columnOK false false xv30 ws radial30) 45 1 = true := by decide +kernel
theorem xc30_46 : block (columnOK false false xv30 ws radial30) 46 1 = true := by decide +kernel
theorem xc30_47 : block (columnOK false false xv30 ws radial30) 47 1 = true := by decide +kernel
theorem xc30_48 : block (columnOK false false xv30 ws radial30) 48 1 = true := by decide +kernel
theorem xc30_49 : block (columnOK false false xv30 ws radial30) 49 1 = true := by decide +kernel
theorem xc30_50 : block (columnOK false false xv30 ws radial30) 50 1 = true := by decide +kernel
theorem xc30_51 : block (columnOK false false xv30 ws radial30) 51 1 = true := by decide +kernel
theorem xc30_52 : block (columnOK false false xv30 ws radial30) 52 1 = true := by decide +kernel
theorem xc30_53 : block (columnOK false false xv30 ws radial30) 53 1 = true := by decide +kernel
theorem xc30_54 : block (columnOK false false xv30 ws radial30) 54 1 = true := by decide +kernel
theorem xc30_55 : block (columnOK false false xv30 ws radial30) 55 1 = true := by decide +kernel
theorem xc30_56 : block (columnOK false false xv30 ws radial30) 56 1 = true := by decide +kernel
theorem xc30_57 : block (columnOK false false xv30 ws radial30) 57 1 = true := by decide +kernel
theorem xc30_58 : block (columnOK false false xv30 ws radial30) 58 1 = true := by decide +kernel
theorem xc30_59 : block (columnOK false false xv30 ws radial30) 59 1 = true := by decide +kernel
theorem xc30_60 : block (columnOK false false xv30 ws radial30) 60 1 = true := by decide +kernel
theorem xc30 : every (columnOK false false xv30 ws radial30) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc30_0 xc30_1 rfl rfl) xc30_2 rfl rfl) xc30_3 rfl rfl) xc30_4 rfl rfl) xc30_5 rfl rfl) xc30_6 rfl rfl) xc30_7 rfl rfl) xc30_8 rfl rfl) xc30_9 rfl rfl) xc30_10 rfl rfl) xc30_11 rfl rfl) xc30_12 rfl rfl) xc30_13 rfl rfl) xc30_14 rfl rfl) xc30_15 rfl rfl) xc30_16 rfl rfl) xc30_17 rfl rfl) xc30_18 rfl rfl) xc30_19 rfl rfl) xc30_20 rfl rfl) xc30_21 rfl rfl) xc30_22 rfl rfl) xc30_23 rfl rfl) xc30_24 rfl rfl) xc30_25 rfl rfl) xc30_26 rfl rfl) xc30_27 rfl rfl) xc30_28 rfl rfl) xc30_29 rfl rfl) xc30_30 rfl rfl) xc30_31 rfl rfl) xc30_32 rfl rfl) xc30_33 rfl rfl) xc30_34 rfl rfl) xc30_35 rfl rfl) xc30_36 rfl rfl) xc30_37 rfl rfl) xc30_38 rfl rfl) xc30_39 rfl rfl) xc30_40 rfl rfl) xc30_41 rfl rfl) xc30_42 rfl rfl) xc30_43 rfl rfl) xc30_44 rfl rfl) xc30_45 rfl rfl) xc30_46 rfl rfl) xc30_47 rfl rfl) xc30_48 rfl rfl) xc30_49 rfl rfl) xc30_50 rfl rfl) xc30_51 rfl rfl) xc30_52 rfl rfl) xc30_53 rfl rfl) xc30_54 rfl rfl) xc30_55 rfl rfl) xc30_56 rfl rfl) xc30_57 rfl rfl) xc30_58 rfl rfl) xc30_59 rfl rfl) xc30_60 rfl rfl)
theorem xl30 : link 514 false false (evenRows (read x30)) xv30 ws radial30 = true :=
  linkFull xt30 xc30 (by decide +kernel)
