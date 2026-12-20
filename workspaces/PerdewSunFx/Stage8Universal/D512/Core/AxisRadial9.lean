import Stage8Universal.D512.Core.AxesD512_9
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x9 : Data := xTaylor 9
theorem xr9_0 : block (radChecks 9 x9) 0 80 = true := radBlock_to_block 9 x9 0 80 (by decide +kernel)
theorem xr9_1 : block (radChecks 9 x9) 80 80 = true := radBlock_to_block 9 x9 80 80 (by decide +kernel)
theorem xr9_2 : block (radChecks 9 x9) 160 80 = true := radBlock_to_block 9 x9 160 80 (by decide +kernel)
theorem xr9_3 : block (radChecks 9 x9) 240 80 = true := radBlock_to_block 9 x9 240 80 (by decide +kernel)
theorem xr9_4 : block (radChecks 9 x9) 320 80 = true := radBlock_to_block 9 x9 320 80 (by decide +kernel)
theorem xr9_5 : block (radChecks 9 x9) 400 80 = true := radBlock_to_block 9 x9 400 80 (by decide +kernel)
theorem xr9_6 : block (radChecks 9 x9) 480 80 = true := radBlock_to_block 9 x9 480 80 (by decide +kernel)
theorem xr9_7 : block (radChecks 9 x9) 560 80 = true := radBlock_to_block 9 x9 560 80 (by decide +kernel)
theorem xr9_8 : block (radChecks 9 x9) 640 80 = true := radBlock_to_block 9 x9 640 80 (by decide +kernel)
theorem xr9_9 : block (radChecks 9 x9) 720 80 = true := radBlock_to_block 9 x9 720 80 (by decide +kernel)
theorem xr9_10 : block (radChecks 9 x9) 800 80 = true := radBlock_to_block 9 x9 800 80 (by decide +kernel)
theorem xr9_11 : block (radChecks 9 x9) 880 80 = true := radBlock_to_block 9 x9 880 80 (by decide +kernel)
theorem xr9_12 : block (radChecks 9 x9) 960 65 = true := radBlock_to_block 9 x9 960 65 (by decide +kernel)
theorem xr9 : radialOK (xcell 9) (read x9) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr9_0 xr9_1 rfl rfl) xr9_2 rfl rfl) xr9_3 rfl rfl) xr9_4 rfl rfl) xr9_5 rfl rfl) xr9_6 rfl rfl) xr9_7 rfl rfl) xr9_8 rfl rfl) xr9_9 rfl rfl) xr9_10 rfl rfl) xr9_11 rfl rfl) xr9_12 rfl rfl) (by decide +kernel)

def xv9 : PackedRows := xPacked 9
theorem xt9_0 : block (taylorOK (evenRows (read x9)) xv9) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 0 65 (by decide +kernel)
theorem xt9_1 : block (taylorOK (evenRows (read x9)) xv9) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 65 65 (by decide +kernel)
theorem xt9_2 : block (taylorOK (evenRows (read x9)) xv9) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 130 65 (by decide +kernel)
theorem xt9_3 : block (taylorOK (evenRows (read x9)) xv9) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 195 65 (by decide +kernel)
theorem xt9_4 : block (taylorOK (evenRows (read x9)) xv9) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 260 65 (by decide +kernel)
theorem xt9_5 : block (taylorOK (evenRows (read x9)) xv9) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 325 65 (by decide +kernel)
theorem xt9_6 : block (taylorOK (evenRows (read x9)) xv9) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 390 65 (by decide +kernel)
theorem xt9_7 : block (taylorOK (evenRows (read x9)) xv9) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x9 xv9 455 59 (by decide +kernel)
theorem xt9 : every (taylorOK (evenRows (read x9)) xv9) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt9_0 xt9_1 rfl rfl) xt9_2 rfl rfl) xt9_3 rfl rfl) xt9_4 rfl rfl) xt9_5 rfl rfl) xt9_6 rfl rfl) xt9_7 rfl rfl)
theorem xc9_0 : block (columnOK false false xv9 ws radial9) 0 1 = true := by decide +kernel
theorem xc9_1 : block (columnOK false false xv9 ws radial9) 1 1 = true := by decide +kernel
theorem xc9_2 : block (columnOK false false xv9 ws radial9) 2 1 = true := by decide +kernel
theorem xc9_3 : block (columnOK false false xv9 ws radial9) 3 1 = true := by decide +kernel
theorem xc9_4 : block (columnOK false false xv9 ws radial9) 4 1 = true := by decide +kernel
theorem xc9_5 : block (columnOK false false xv9 ws radial9) 5 1 = true := by decide +kernel
theorem xc9_6 : block (columnOK false false xv9 ws radial9) 6 1 = true := by decide +kernel
theorem xc9_7 : block (columnOK false false xv9 ws radial9) 7 1 = true := by decide +kernel
theorem xc9_8 : block (columnOK false false xv9 ws radial9) 8 1 = true := by decide +kernel
theorem xc9_9 : block (columnOK false false xv9 ws radial9) 9 1 = true := by decide +kernel
theorem xc9_10 : block (columnOK false false xv9 ws radial9) 10 1 = true := by decide +kernel
theorem xc9_11 : block (columnOK false false xv9 ws radial9) 11 1 = true := by decide +kernel
theorem xc9_12 : block (columnOK false false xv9 ws radial9) 12 1 = true := by decide +kernel
theorem xc9_13 : block (columnOK false false xv9 ws radial9) 13 1 = true := by decide +kernel
theorem xc9_14 : block (columnOK false false xv9 ws radial9) 14 1 = true := by decide +kernel
theorem xc9_15 : block (columnOK false false xv9 ws radial9) 15 1 = true := by decide +kernel
theorem xc9_16 : block (columnOK false false xv9 ws radial9) 16 1 = true := by decide +kernel
theorem xc9_17 : block (columnOK false false xv9 ws radial9) 17 1 = true := by decide +kernel
theorem xc9_18 : block (columnOK false false xv9 ws radial9) 18 1 = true := by decide +kernel
theorem xc9_19 : block (columnOK false false xv9 ws radial9) 19 1 = true := by decide +kernel
theorem xc9_20 : block (columnOK false false xv9 ws radial9) 20 1 = true := by decide +kernel
theorem xc9_21 : block (columnOK false false xv9 ws radial9) 21 1 = true := by decide +kernel
theorem xc9_22 : block (columnOK false false xv9 ws radial9) 22 1 = true := by decide +kernel
theorem xc9_23 : block (columnOK false false xv9 ws radial9) 23 1 = true := by decide +kernel
theorem xc9_24 : block (columnOK false false xv9 ws radial9) 24 1 = true := by decide +kernel
theorem xc9_25 : block (columnOK false false xv9 ws radial9) 25 1 = true := by decide +kernel
theorem xc9_26 : block (columnOK false false xv9 ws radial9) 26 1 = true := by decide +kernel
theorem xc9_27 : block (columnOK false false xv9 ws radial9) 27 1 = true := by decide +kernel
theorem xc9_28 : block (columnOK false false xv9 ws radial9) 28 1 = true := by decide +kernel
theorem xc9_29 : block (columnOK false false xv9 ws radial9) 29 1 = true := by decide +kernel
theorem xc9_30 : block (columnOK false false xv9 ws radial9) 30 1 = true := by decide +kernel
theorem xc9_31 : block (columnOK false false xv9 ws radial9) 31 1 = true := by decide +kernel
theorem xc9_32 : block (columnOK false false xv9 ws radial9) 32 1 = true := by decide +kernel
theorem xc9_33 : block (columnOK false false xv9 ws radial9) 33 1 = true := by decide +kernel
theorem xc9_34 : block (columnOK false false xv9 ws radial9) 34 1 = true := by decide +kernel
theorem xc9_35 : block (columnOK false false xv9 ws radial9) 35 1 = true := by decide +kernel
theorem xc9_36 : block (columnOK false false xv9 ws radial9) 36 1 = true := by decide +kernel
theorem xc9_37 : block (columnOK false false xv9 ws radial9) 37 1 = true := by decide +kernel
theorem xc9_38 : block (columnOK false false xv9 ws radial9) 38 1 = true := by decide +kernel
theorem xc9_39 : block (columnOK false false xv9 ws radial9) 39 1 = true := by decide +kernel
theorem xc9_40 : block (columnOK false false xv9 ws radial9) 40 1 = true := by decide +kernel
theorem xc9_41 : block (columnOK false false xv9 ws radial9) 41 1 = true := by decide +kernel
theorem xc9_42 : block (columnOK false false xv9 ws radial9) 42 1 = true := by decide +kernel
theorem xc9_43 : block (columnOK false false xv9 ws radial9) 43 1 = true := by decide +kernel
theorem xc9_44 : block (columnOK false false xv9 ws radial9) 44 1 = true := by decide +kernel
theorem xc9_45 : block (columnOK false false xv9 ws radial9) 45 1 = true := by decide +kernel
theorem xc9_46 : block (columnOK false false xv9 ws radial9) 46 1 = true := by decide +kernel
theorem xc9_47 : block (columnOK false false xv9 ws radial9) 47 1 = true := by decide +kernel
theorem xc9_48 : block (columnOK false false xv9 ws radial9) 48 1 = true := by decide +kernel
theorem xc9_49 : block (columnOK false false xv9 ws radial9) 49 1 = true := by decide +kernel
theorem xc9_50 : block (columnOK false false xv9 ws radial9) 50 1 = true := by decide +kernel
theorem xc9_51 : block (columnOK false false xv9 ws radial9) 51 1 = true := by decide +kernel
theorem xc9_52 : block (columnOK false false xv9 ws radial9) 52 1 = true := by decide +kernel
theorem xc9_53 : block (columnOK false false xv9 ws radial9) 53 1 = true := by decide +kernel
theorem xc9_54 : block (columnOK false false xv9 ws radial9) 54 1 = true := by decide +kernel
theorem xc9_55 : block (columnOK false false xv9 ws radial9) 55 1 = true := by decide +kernel
theorem xc9_56 : block (columnOK false false xv9 ws radial9) 56 1 = true := by decide +kernel
theorem xc9_57 : block (columnOK false false xv9 ws radial9) 57 1 = true := by decide +kernel
theorem xc9_58 : block (columnOK false false xv9 ws radial9) 58 1 = true := by decide +kernel
theorem xc9_59 : block (columnOK false false xv9 ws radial9) 59 1 = true := by decide +kernel
theorem xc9_60 : block (columnOK false false xv9 ws radial9) 60 1 = true := by decide +kernel
theorem xc9 : every (columnOK false false xv9 ws radial9) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc9_0 xc9_1 rfl rfl) xc9_2 rfl rfl) xc9_3 rfl rfl) xc9_4 rfl rfl) xc9_5 rfl rfl) xc9_6 rfl rfl) xc9_7 rfl rfl) xc9_8 rfl rfl) xc9_9 rfl rfl) xc9_10 rfl rfl) xc9_11 rfl rfl) xc9_12 rfl rfl) xc9_13 rfl rfl) xc9_14 rfl rfl) xc9_15 rfl rfl) xc9_16 rfl rfl) xc9_17 rfl rfl) xc9_18 rfl rfl) xc9_19 rfl rfl) xc9_20 rfl rfl) xc9_21 rfl rfl) xc9_22 rfl rfl) xc9_23 rfl rfl) xc9_24 rfl rfl) xc9_25 rfl rfl) xc9_26 rfl rfl) xc9_27 rfl rfl) xc9_28 rfl rfl) xc9_29 rfl rfl) xc9_30 rfl rfl) xc9_31 rfl rfl) xc9_32 rfl rfl) xc9_33 rfl rfl) xc9_34 rfl rfl) xc9_35 rfl rfl) xc9_36 rfl rfl) xc9_37 rfl rfl) xc9_38 rfl rfl) xc9_39 rfl rfl) xc9_40 rfl rfl) xc9_41 rfl rfl) xc9_42 rfl rfl) xc9_43 rfl rfl) xc9_44 rfl rfl) xc9_45 rfl rfl) xc9_46 rfl rfl) xc9_47 rfl rfl) xc9_48 rfl rfl) xc9_49 rfl rfl) xc9_50 rfl rfl) xc9_51 rfl rfl) xc9_52 rfl rfl) xc9_53 rfl rfl) xc9_54 rfl rfl) xc9_55 rfl rfl) xc9_56 rfl rfl) xc9_57 rfl rfl) xc9_58 rfl rfl) xc9_59 rfl rfl) xc9_60 rfl rfl)
theorem xl9 : link 514 false false (evenRows (read x9)) xv9 ws radial9 = true :=
  linkFull xt9 xc9 (by decide +kernel)
