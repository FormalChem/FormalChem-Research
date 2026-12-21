import Stage8Universal.D512.Core.AxesD512_31
import Stage8Universal.D512.Core.AxisWeights
namespace Stage8Universal.D512.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x63 : Data := xTaylor 63
theorem xr63_0 : block (radChecks 63 x63) 0 80 = true := radBlock_to_block 63 x63 0 80 (by decide +kernel)
theorem xr63_1 : block (radChecks 63 x63) 80 80 = true := radBlock_to_block 63 x63 80 80 (by decide +kernel)
theorem xr63_2 : block (radChecks 63 x63) 160 80 = true := radBlock_to_block 63 x63 160 80 (by decide +kernel)
theorem xr63_3 : block (radChecks 63 x63) 240 80 = true := radBlock_to_block 63 x63 240 80 (by decide +kernel)
theorem xr63_4 : block (radChecks 63 x63) 320 80 = true := radBlock_to_block 63 x63 320 80 (by decide +kernel)
theorem xr63_5 : block (radChecks 63 x63) 400 80 = true := radBlock_to_block 63 x63 400 80 (by decide +kernel)
theorem xr63_6 : block (radChecks 63 x63) 480 80 = true := radBlock_to_block 63 x63 480 80 (by decide +kernel)
theorem xr63_7 : block (radChecks 63 x63) 560 80 = true := radBlock_to_block 63 x63 560 80 (by decide +kernel)
theorem xr63_8 : block (radChecks 63 x63) 640 80 = true := radBlock_to_block 63 x63 640 80 (by decide +kernel)
theorem xr63_9 : block (radChecks 63 x63) 720 80 = true := radBlock_to_block 63 x63 720 80 (by decide +kernel)
theorem xr63_10 : block (radChecks 63 x63) 800 80 = true := radBlock_to_block 63 x63 800 80 (by decide +kernel)
theorem xr63_11 : block (radChecks 63 x63) 880 80 = true := radBlock_to_block 63 x63 880 80 (by decide +kernel)
theorem xr63_12 : block (radChecks 63 x63) 960 65 = true := radBlock_to_block 63 x63 960 65 (by decide +kernel)
theorem xr63 : radialOK (xcell 63) (read x63) = true :=
  radFull (merge (n := 1025) (merge (n := 960) (merge (n := 880) (merge (n := 800) (merge (n := 720) (merge (n := 640) (merge (n := 560) (merge (n := 480) (merge (n := 400) (merge (n := 320) (merge (n := 240) (merge (n := 160) xr63_0 xr63_1 rfl rfl) xr63_2 rfl rfl) xr63_3 rfl rfl) xr63_4 rfl rfl) xr63_5 rfl rfl) xr63_6 rfl rfl) xr63_7 rfl rfl) xr63_8 rfl rfl) xr63_9 rfl rfl) xr63_10 rfl rfl) xr63_11 rfl rfl) xr63_12 rfl rfl) (by decide +kernel)

def xv63 : PackedRows := xPacked 63
theorem xt63_0 : block (taylorOK (evenRows (read x63)) xv63) 0 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 0 65 (by decide +kernel)
theorem xt63_1 : block (taylorOK (evenRows (read x63)) xv63) 65 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 65 65 (by decide +kernel)
theorem xt63_2 : block (taylorOK (evenRows (read x63)) xv63) 130 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 130 65 (by decide +kernel)
theorem xt63_3 : block (taylorOK (evenRows (read x63)) xv63) 195 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 195 65 (by decide +kernel)
theorem xt63_4 : block (taylorOK (evenRows (read x63)) xv63) 260 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 260 65 (by decide +kernel)
theorem xt63_5 : block (taylorOK (evenRows (read x63)) xv63) 325 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 325 65 (by decide +kernel)
theorem xt63_6 : block (taylorOK (evenRows (read x63)) xv63) 390 65 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 390 65 (by decide +kernel)
theorem xt63_7 : block (taylorOK (evenRows (read x63)) xv63) 455 59 = true := taylorBlock_sound 2 (by decide +kernel) x63 xv63 455 59 (by decide +kernel)
theorem xt63 : every (taylorOK (evenRows (read x63)) xv63) 514 = true := full (merge (n := 514) (merge (n := 455) (merge (n := 390) (merge (n := 325) (merge (n := 260) (merge (n := 195) (merge (n := 130) xt63_0 xt63_1 rfl rfl) xt63_2 rfl rfl) xt63_3 rfl rfl) xt63_4 rfl rfl) xt63_5 rfl rfl) xt63_6 rfl rfl) xt63_7 rfl rfl)
theorem xc63_0 : block (columnOK false false xv63 ws radial63) 0 1 = true := by decide +kernel
theorem xc63_1 : block (columnOK false false xv63 ws radial63) 1 1 = true := by decide +kernel
theorem xc63_2 : block (columnOK false false xv63 ws radial63) 2 1 = true := by decide +kernel
theorem xc63_3 : block (columnOK false false xv63 ws radial63) 3 1 = true := by decide +kernel
theorem xc63_4 : block (columnOK false false xv63 ws radial63) 4 1 = true := by decide +kernel
theorem xc63_5 : block (columnOK false false xv63 ws radial63) 5 1 = true := by decide +kernel
theorem xc63_6 : block (columnOK false false xv63 ws radial63) 6 1 = true := by decide +kernel
theorem xc63_7 : block (columnOK false false xv63 ws radial63) 7 1 = true := by decide +kernel
theorem xc63_8 : block (columnOK false false xv63 ws radial63) 8 1 = true := by decide +kernel
theorem xc63_9 : block (columnOK false false xv63 ws radial63) 9 1 = true := by decide +kernel
theorem xc63_10 : block (columnOK false false xv63 ws radial63) 10 1 = true := by decide +kernel
theorem xc63_11 : block (columnOK false false xv63 ws radial63) 11 1 = true := by decide +kernel
theorem xc63_12 : block (columnOK false false xv63 ws radial63) 12 1 = true := by decide +kernel
theorem xc63_13 : block (columnOK false false xv63 ws radial63) 13 1 = true := by decide +kernel
theorem xc63_14 : block (columnOK false false xv63 ws radial63) 14 1 = true := by decide +kernel
theorem xc63_15 : block (columnOK false false xv63 ws radial63) 15 1 = true := by decide +kernel
theorem xc63_16 : block (columnOK false false xv63 ws radial63) 16 1 = true := by decide +kernel
theorem xc63_17 : block (columnOK false false xv63 ws radial63) 17 1 = true := by decide +kernel
theorem xc63_18 : block (columnOK false false xv63 ws radial63) 18 1 = true := by decide +kernel
theorem xc63_19 : block (columnOK false false xv63 ws radial63) 19 1 = true := by decide +kernel
theorem xc63_20 : block (columnOK false false xv63 ws radial63) 20 1 = true := by decide +kernel
theorem xc63_21 : block (columnOK false false xv63 ws radial63) 21 1 = true := by decide +kernel
theorem xc63_22 : block (columnOK false false xv63 ws radial63) 22 1 = true := by decide +kernel
theorem xc63_23 : block (columnOK false false xv63 ws radial63) 23 1 = true := by decide +kernel
theorem xc63_24 : block (columnOK false false xv63 ws radial63) 24 1 = true := by decide +kernel
theorem xc63_25 : block (columnOK false false xv63 ws radial63) 25 1 = true := by decide +kernel
theorem xc63_26 : block (columnOK false false xv63 ws radial63) 26 1 = true := by decide +kernel
theorem xc63_27 : block (columnOK false false xv63 ws radial63) 27 1 = true := by decide +kernel
theorem xc63_28 : block (columnOK false false xv63 ws radial63) 28 1 = true := by decide +kernel
theorem xc63_29 : block (columnOK false false xv63 ws radial63) 29 1 = true := by decide +kernel
theorem xc63_30 : block (columnOK false false xv63 ws radial63) 30 1 = true := by decide +kernel
theorem xc63_31 : block (columnOK false false xv63 ws radial63) 31 1 = true := by decide +kernel
theorem xc63_32 : block (columnOK false false xv63 ws radial63) 32 1 = true := by decide +kernel
theorem xc63_33 : block (columnOK false false xv63 ws radial63) 33 1 = true := by decide +kernel
theorem xc63_34 : block (columnOK false false xv63 ws radial63) 34 1 = true := by decide +kernel
theorem xc63_35 : block (columnOK false false xv63 ws radial63) 35 1 = true := by decide +kernel
theorem xc63_36 : block (columnOK false false xv63 ws radial63) 36 1 = true := by decide +kernel
theorem xc63_37 : block (columnOK false false xv63 ws radial63) 37 1 = true := by decide +kernel
theorem xc63_38 : block (columnOK false false xv63 ws radial63) 38 1 = true := by decide +kernel
theorem xc63_39 : block (columnOK false false xv63 ws radial63) 39 1 = true := by decide +kernel
theorem xc63_40 : block (columnOK false false xv63 ws radial63) 40 1 = true := by decide +kernel
theorem xc63_41 : block (columnOK false false xv63 ws radial63) 41 1 = true := by decide +kernel
theorem xc63_42 : block (columnOK false false xv63 ws radial63) 42 1 = true := by decide +kernel
theorem xc63_43 : block (columnOK false false xv63 ws radial63) 43 1 = true := by decide +kernel
theorem xc63_44 : block (columnOK false false xv63 ws radial63) 44 1 = true := by decide +kernel
theorem xc63_45 : block (columnOK false false xv63 ws radial63) 45 1 = true := by decide +kernel
theorem xc63_46 : block (columnOK false false xv63 ws radial63) 46 1 = true := by decide +kernel
theorem xc63_47 : block (columnOK false false xv63 ws radial63) 47 1 = true := by decide +kernel
theorem xc63_48 : block (columnOK false false xv63 ws radial63) 48 1 = true := by decide +kernel
theorem xc63_49 : block (columnOK false false xv63 ws radial63) 49 1 = true := by decide +kernel
theorem xc63_50 : block (columnOK false false xv63 ws radial63) 50 1 = true := by decide +kernel
theorem xc63_51 : block (columnOK false false xv63 ws radial63) 51 1 = true := by decide +kernel
theorem xc63_52 : block (columnOK false false xv63 ws radial63) 52 1 = true := by decide +kernel
theorem xc63_53 : block (columnOK false false xv63 ws radial63) 53 1 = true := by decide +kernel
theorem xc63_54 : block (columnOK false false xv63 ws radial63) 54 1 = true := by decide +kernel
theorem xc63_55 : block (columnOK false false xv63 ws radial63) 55 1 = true := by decide +kernel
theorem xc63_56 : block (columnOK false false xv63 ws radial63) 56 1 = true := by decide +kernel
theorem xc63_57 : block (columnOK false false xv63 ws radial63) 57 1 = true := by decide +kernel
theorem xc63_58 : block (columnOK false false xv63 ws radial63) 58 1 = true := by decide +kernel
theorem xc63_59 : block (columnOK false false xv63 ws radial63) 59 1 = true := by decide +kernel
theorem xc63_60 : block (columnOK false false xv63 ws radial63) 60 1 = true := by decide +kernel
theorem xc63 : every (columnOK false false xv63 ws radial63) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 59) (merge (n := 58) (merge (n := 57) (merge (n := 56) (merge (n := 55) (merge (n := 54) (merge (n := 53) (merge (n := 52) (merge (n := 51) (merge (n := 50) (merge (n := 49) (merge (n := 48) (merge (n := 47) (merge (n := 46) (merge (n := 45) (merge (n := 44) (merge (n := 43) (merge (n := 42) (merge (n := 41) (merge (n := 40) (merge (n := 39) (merge (n := 38) (merge (n := 37) (merge (n := 36) (merge (n := 35) (merge (n := 34) (merge (n := 33) (merge (n := 32) (merge (n := 31) (merge (n := 30) (merge (n := 29) (merge (n := 28) (merge (n := 27) (merge (n := 26) (merge (n := 25) (merge (n := 24) (merge (n := 23) (merge (n := 22) (merge (n := 21) (merge (n := 20) (merge (n := 19) (merge (n := 18) (merge (n := 17) (merge (n := 16) (merge (n := 15) (merge (n := 14) (merge (n := 13) (merge (n := 12) (merge (n := 11) (merge (n := 10) (merge (n := 9) (merge (n := 8) (merge (n := 7) (merge (n := 6) (merge (n := 5) (merge (n := 4) (merge (n := 3) (merge (n := 2) xc63_0 xc63_1 rfl rfl) xc63_2 rfl rfl) xc63_3 rfl rfl) xc63_4 rfl rfl) xc63_5 rfl rfl) xc63_6 rfl rfl) xc63_7 rfl rfl) xc63_8 rfl rfl) xc63_9 rfl rfl) xc63_10 rfl rfl) xc63_11 rfl rfl) xc63_12 rfl rfl) xc63_13 rfl rfl) xc63_14 rfl rfl) xc63_15 rfl rfl) xc63_16 rfl rfl) xc63_17 rfl rfl) xc63_18 rfl rfl) xc63_19 rfl rfl) xc63_20 rfl rfl) xc63_21 rfl rfl) xc63_22 rfl rfl) xc63_23 rfl rfl) xc63_24 rfl rfl) xc63_25 rfl rfl) xc63_26 rfl rfl) xc63_27 rfl rfl) xc63_28 rfl rfl) xc63_29 rfl rfl) xc63_30 rfl rfl) xc63_31 rfl rfl) xc63_32 rfl rfl) xc63_33 rfl rfl) xc63_34 rfl rfl) xc63_35 rfl rfl) xc63_36 rfl rfl) xc63_37 rfl rfl) xc63_38 rfl rfl) xc63_39 rfl rfl) xc63_40 rfl rfl) xc63_41 rfl rfl) xc63_42 rfl rfl) xc63_43 rfl rfl) xc63_44 rfl rfl) xc63_45 rfl rfl) xc63_46 rfl rfl) xc63_47 rfl rfl) xc63_48 rfl rfl) xc63_49 rfl rfl) xc63_50 rfl rfl) xc63_51 rfl rfl) xc63_52 rfl rfl) xc63_53 rfl rfl) xc63_54 rfl rfl) xc63_55 rfl rfl) xc63_56 rfl rfl) xc63_57 rfl rfl) xc63_58 rfl rfl) xc63_59 rfl rfl) xc63_60 rfl rfl)
theorem xl63 : link 514 false false (evenRows (read x63)) xv63 ws radial63 = true :=
  linkFull xt63 xc63 (by decide +kernel)
