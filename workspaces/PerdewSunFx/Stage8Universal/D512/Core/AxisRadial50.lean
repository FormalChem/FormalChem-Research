import Stage8Universal.D512.Core.AxesD512_18
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x50 : Data := xTaylor 50
theorem xr50_0 : block (radChecks 50 x50) 0 80 = true := radBlock_to_block 50 x50 0 80 (by decide +kernel)
theorem xr50_1 : block (radChecks 50 x50) 80 80 = true := radBlock_to_block 50 x50 80 80 (by decide +kernel)
theorem xr50_2 : block (radChecks 50 x50) 160 80 = true := radBlock_to_block 50 x50 160 80 (by decide +kernel)
theorem xr50_3 : block (radChecks 50 x50) 240 80 = true := radBlock_to_block 50 x50 240 80 (by decide +kernel)
theorem xr50_4 : block (radChecks 50 x50) 320 80 = true := radBlock_to_block 50 x50 320 80 (by decide +kernel)
theorem xr50_5 : block (radChecks 50 x50) 400 80 = true := radBlock_to_block 50 x50 400 80 (by decide +kernel)
theorem xr50_6 : block (radChecks 50 x50) 480 80 = true := radBlock_to_block 50 x50 480 80 (by decide +kernel)
theorem xr50_7 : block (radChecks 50 x50) 560 80 = true := radBlock_to_block 50 x50 560 80 (by decide +kernel)
theorem xr50_8 : block (radChecks 50 x50) 640 80 = true := radBlock_to_block 50 x50 640 80 (by decide +kernel)
theorem xr50_9 : block (radChecks 50 x50) 720 80 = true := radBlock_to_block 50 x50 720 80 (by decide +kernel)
theorem xr50_10 : block (radChecks 50 x50) 800 80 = true := radBlock_to_block 50 x50 800 80 (by decide +kernel)
theorem xr50_11 : block (radChecks 50 x50) 880 80 = true := radBlock_to_block 50 x50 880 80 (by decide +kernel)
theorem xr50_12 : block (radChecks 50 x50) 960 65 = true := radBlock_to_block 50 x50 960 65 (by decide +kernel)
theorem xr50 : radialOK (xcell 50) (read x50) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr50_0 xr50_1 rfl rfl) xr50_2 rfl rfl) xr50_3 rfl rfl) xr50_4 rfl rfl) xr50_5 rfl rfl) xr50_6 rfl rfl) xr50_7 rfl rfl) xr50_8 rfl rfl) xr50_9 rfl rfl) xr50_10 rfl rfl) xr50_11 rfl rfl) xr50_12 rfl rfl) (by decide +kernel)

def xv50 : PackedRows := xPacked 50
theorem xt50_0 : block (taylorOK (evenRows (read x50)) xv50) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 0 65 (by decide +kernel)
theorem xt50_1 : block (taylorOK (evenRows (read x50)) xv50) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 65 65 (by decide +kernel)
theorem xt50_2 : block (taylorOK (evenRows (read x50)) xv50) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 130 65 (by decide +kernel)
theorem xt50_3 : block (taylorOK (evenRows (read x50)) xv50) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 195 65 (by decide +kernel)
theorem xt50_4 : block (taylorOK (evenRows (read x50)) xv50) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 260 65 (by decide +kernel)
theorem xt50_5 : block (taylorOK (evenRows (read x50)) xv50) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 325 65 (by decide +kernel)
theorem xt50_6 : block (taylorOK (evenRows (read x50)) xv50) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 390 65 (by decide +kernel)
theorem xt50_7 : block (taylorOK (evenRows (read x50)) xv50) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x50 xv50 455 59 (by decide +kernel)
theorem xt50 : every (taylorOK (evenRows (read x50)) xv50) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt50_0 xt50_1 rfl rfl) xt50_2 rfl rfl) xt50_3 rfl rfl) xt50_4 rfl rfl) xt50_5 rfl rfl) xt50_6 rfl rfl) xt50_7 rfl rfl)
theorem xc50_0 : block (columnOK false false xv50 ws radial50) 0 1 = true := by decide +kernel
theorem xc50_1 : block (columnOK false false xv50 ws radial50) 1 1 = true := by decide +kernel
theorem xc50_2 : block (columnOK false false xv50 ws radial50) 2 1 = true := by decide +kernel
theorem xc50_3 : block (columnOK false false xv50 ws radial50) 3 1 = true := by decide +kernel
theorem xc50_4 : block (columnOK false false xv50 ws radial50) 4 1 = true := by decide +kernel
theorem xc50_5 : block (columnOK false false xv50 ws radial50) 5 1 = true := by decide +kernel
theorem xc50_6 : block (columnOK false false xv50 ws radial50) 6 1 = true := by decide +kernel
theorem xc50_7 : block (columnOK false false xv50 ws radial50) 7 1 = true := by decide +kernel
theorem xc50_8 : block (columnOK false false xv50 ws radial50) 8 1 = true := by decide +kernel
theorem xc50_9 : block (columnOK false false xv50 ws radial50) 9 1 = true := by decide +kernel
theorem xc50_10 : block (columnOK false false xv50 ws radial50) 10 1 = true := by decide +kernel
theorem xc50_11 : block (columnOK false false xv50 ws radial50) 11 1 = true := by decide +kernel
theorem xc50_12 : block (columnOK false false xv50 ws radial50) 12 1 = true := by decide +kernel
theorem xc50_13 : block (columnOK false false xv50 ws radial50) 13 1 = true := by decide +kernel
theorem xc50_14 : block (columnOK false false xv50 ws radial50) 14 1 = true := by decide +kernel
theorem xc50_15 : block (columnOK false false xv50 ws radial50) 15 1 = true := by decide +kernel
theorem xc50_16 : block (columnOK false false xv50 ws radial50) 16 1 = true := by decide +kernel
theorem xc50_17 : block (columnOK false false xv50 ws radial50) 17 1 = true := by decide +kernel
theorem xc50_18 : block (columnOK false false xv50 ws radial50) 18 1 = true := by decide +kernel
theorem xc50_19 : block (columnOK false false xv50 ws radial50) 19 1 = true := by decide +kernel
theorem xc50_20 : block (columnOK false false xv50 ws radial50) 20 1 = true := by decide +kernel
theorem xc50_21 : block (columnOK false false xv50 ws radial50) 21 1 = true := by decide +kernel
theorem xc50_22 : block (columnOK false false xv50 ws radial50) 22 1 = true := by decide +kernel
theorem xc50_23 : block (columnOK false false xv50 ws radial50) 23 1 = true := by decide +kernel
theorem xc50_24 : block (columnOK false false xv50 ws radial50) 24 1 = true := by decide +kernel
theorem xc50_25 : block (columnOK false false xv50 ws radial50) 25 1 = true := by decide +kernel
theorem xc50_26 : block (columnOK false false xv50 ws radial50) 26 1 = true := by decide +kernel
theorem xc50_27 : block (columnOK false false xv50 ws radial50) 27 1 = true := by decide +kernel
theorem xc50_28 : block (columnOK false false xv50 ws radial50) 28 1 = true := by decide +kernel
theorem xc50_29 : block (columnOK false false xv50 ws radial50) 29 1 = true := by decide +kernel
theorem xc50_30 : block (columnOK false false xv50 ws radial50) 30 1 = true := by decide +kernel
theorem xc50_31 : block (columnOK false false xv50 ws radial50) 31 1 = true := by decide +kernel
theorem xc50_32 : block (columnOK false false xv50 ws radial50) 32 1 = true := by decide +kernel
theorem xc50_33 : block (columnOK false false xv50 ws radial50) 33 1 = true := by decide +kernel
theorem xc50_34 : block (columnOK false false xv50 ws radial50) 34 1 = true := by decide +kernel
theorem xc50_35 : block (columnOK false false xv50 ws radial50) 35 1 = true := by decide +kernel
theorem xc50_36 : block (columnOK false false xv50 ws radial50) 36 1 = true := by decide +kernel
theorem xc50_37 : block (columnOK false false xv50 ws radial50) 37 1 = true := by decide +kernel
theorem xc50_38 : block (columnOK false false xv50 ws radial50) 38 1 = true := by decide +kernel
theorem xc50_39 : block (columnOK false false xv50 ws radial50) 39 1 = true := by decide +kernel
theorem xc50_40 : block (columnOK false false xv50 ws radial50) 40 1 = true := by decide +kernel
theorem xc50_41 : block (columnOK false false xv50 ws radial50) 41 1 = true := by decide +kernel
theorem xc50_42 : block (columnOK false false xv50 ws radial50) 42 1 = true := by decide +kernel
theorem xc50_43 : block (columnOK false false xv50 ws radial50) 43 1 = true := by decide +kernel
theorem xc50_44 : block (columnOK false false xv50 ws radial50) 44 1 = true := by decide +kernel
theorem xc50_45 : block (columnOK false false xv50 ws radial50) 45 1 = true := by decide +kernel
theorem xc50_46 : block (columnOK false false xv50 ws radial50) 46 1 = true := by decide +kernel
theorem xc50_47 : block (columnOK false false xv50 ws radial50) 47 1 = true := by decide +kernel
theorem xc50_48 : block (columnOK false false xv50 ws radial50) 48 1 = true := by decide +kernel
theorem xc50_49 : block (columnOK false false xv50 ws radial50) 49 1 = true := by decide +kernel
theorem xc50_50 : block (columnOK false false xv50 ws radial50) 50 1 = true := by decide +kernel
theorem xc50_51 : block (columnOK false false xv50 ws radial50) 51 1 = true := by decide +kernel
theorem xc50_52 : block (columnOK false false xv50 ws radial50) 52 1 = true := by decide +kernel
theorem xc50_53 : block (columnOK false false xv50 ws radial50) 53 1 = true := by decide +kernel
theorem xc50_54 : block (columnOK false false xv50 ws radial50) 54 1 = true := by decide +kernel
theorem xc50_55 : block (columnOK false false xv50 ws radial50) 55 1 = true := by decide +kernel
theorem xc50_56 : block (columnOK false false xv50 ws radial50) 56 1 = true := by decide +kernel
theorem xc50_57 : block (columnOK false false xv50 ws radial50) 57 1 = true := by decide +kernel
theorem xc50_58 : block (columnOK false false xv50 ws radial50) 58 1 = true := by decide +kernel
theorem xc50_59 : block (columnOK false false xv50 ws radial50) 59 1 = true := by decide +kernel
theorem xc50_60 : block (columnOK false false xv50 ws radial50) 60 1 = true := by decide +kernel
theorem xc50 : every (columnOK false false xv50 ws radial50) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc50_0 xc50_1 rfl rfl) xc50_2 rfl rfl) xc50_3 rfl rfl) xc50_4 rfl rfl) xc50_5 rfl rfl) xc50_6 rfl rfl) xc50_7 rfl rfl) xc50_8 rfl rfl) xc50_9 rfl rfl) xc50_10 rfl rfl) xc50_11 rfl rfl) xc50_12 rfl rfl) xc50_13 rfl rfl) xc50_14 rfl rfl) xc50_15 rfl rfl) xc50_16 rfl rfl) xc50_17 rfl rfl) xc50_18 rfl rfl) xc50_19 rfl rfl) xc50_20 rfl rfl) xc50_21 rfl rfl) xc50_22 rfl rfl) xc50_23 rfl rfl) xc50_24 rfl rfl) xc50_25 rfl rfl) xc50_26 rfl rfl) xc50_27 rfl rfl) xc50_28 rfl rfl) xc50_29 rfl rfl) xc50_30 rfl rfl) xc50_31 rfl rfl) xc50_32 rfl rfl) xc50_33 rfl rfl) xc50_34 rfl rfl) xc50_35 rfl rfl) xc50_36 rfl rfl) xc50_37 rfl rfl) xc50_38 rfl rfl) xc50_39 rfl rfl) xc50_40 rfl rfl) xc50_41 rfl rfl) xc50_42 rfl rfl) xc50_43 rfl rfl) xc50_44 rfl rfl) xc50_45 rfl rfl) xc50_46 rfl rfl) xc50_47 rfl rfl) xc50_48 rfl rfl) xc50_49 rfl rfl) xc50_50 rfl rfl) xc50_51 rfl rfl) xc50_52 rfl rfl) xc50_53 rfl rfl) xc50_54 rfl rfl) xc50_55 rfl rfl) xc50_56 rfl rfl) xc50_57 rfl rfl) xc50_58 rfl rfl) xc50_59 rfl rfl) xc50_60 rfl rfl)
theorem xl50 : link 514 false false (evenRows (read x50)) xv50 ws radial50 = true :=
  linkFull xt50 xc50 (by decide +kernel)
