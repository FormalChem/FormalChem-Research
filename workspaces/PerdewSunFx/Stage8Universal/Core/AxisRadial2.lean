import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x2 : Data := xTaylor 2
theorem xr2_0 : block (radChecks 2 x2) 0 80 = true := by decide +kernel
theorem xr2_80 : block (radChecks 2 x2) 80 80 = true := by decide +kernel
theorem xr2_160 : block (radChecks 2 x2) 160 80 = true := by decide +kernel
theorem xr2_240 : block (radChecks 2 x2) 240 17 = true := by decide +kernel
theorem xr2 : radialOK (xcell 2) (read x2) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr2_0 xr2_80 rfl rfl) xr2_160 rfl rfl) xr2_240 rfl rfl) (by decide +kernel)

def xv2 : PackedRows := xPacked 2
theorem xt2_0 : block (taylorOK (evenRows (read x2)) xv2) 0 65 = true := by decide +kernel
theorem xt2_65 : block (taylorOK (evenRows (read x2)) xv2) 65 65 = true := by decide +kernel
theorem xt2 : every (taylorOK (evenRows (read x2)) xv2) 130 = true := full (merge (n := 130) xt2_0 xt2_65 rfl rfl)
theorem xc2_0 : block (columnOK false false xv2 ws radial2) 0 20 = true := by decide +kernel
theorem xc2_20 : block (columnOK false false xv2 ws radial2) 20 20 = true := by decide +kernel
theorem xc2_40 : block (columnOK false false xv2 ws radial2) 40 20 = true := by decide +kernel
theorem xc2_60 : block (columnOK false false xv2 ws radial2) 60 1 = true := by decide +kernel
theorem xc2 : every (columnOK false false xv2 ws radial2) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc2_0 xc2_20 rfl rfl) xc2_40 rfl rfl) xc2_60 rfl rfl)
theorem xl2 : link 130 false false (evenRows (read x2)) xv2 ws radial2 = true :=
  linkFull xt2 xc2 (by decide +kernel)
