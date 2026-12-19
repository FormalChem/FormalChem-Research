import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x0 : Data := xTaylor 0
theorem xr0_0 : block (radChecks 0 x0) 0 80 = true := by decide +kernel
theorem xr0_80 : block (radChecks 0 x0) 80 80 = true := by decide +kernel
theorem xr0_160 : block (radChecks 0 x0) 160 80 = true := by decide +kernel
theorem xr0_240 : block (radChecks 0 x0) 240 17 = true := by decide +kernel
theorem xr0 : radialOK (xcell 0) (read x0) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr0_0 xr0_80 rfl rfl) xr0_160 rfl rfl) xr0_240 rfl rfl) (by decide +kernel)

def xv0 : PackedRows := xPacked 0
theorem xt0_0 : block (taylorOK (evenRows (read x0)) xv0) 0 65 = true := by decide +kernel
theorem xt0_65 : block (taylorOK (evenRows (read x0)) xv0) 65 65 = true := by decide +kernel
theorem xt0 : every (taylorOK (evenRows (read x0)) xv0) 130 = true := full (merge (n := 130) xt0_0 xt0_65 rfl rfl)
theorem xc0_0 : block (columnOK false false xv0 ws radial0) 0 20 = true := by decide +kernel
theorem xc0_20 : block (columnOK false false xv0 ws radial0) 20 20 = true := by decide +kernel
theorem xc0_40 : block (columnOK false false xv0 ws radial0) 40 20 = true := by decide +kernel
theorem xc0_60 : block (columnOK false false xv0 ws radial0) 60 1 = true := by decide +kernel
theorem xc0 : every (columnOK false false xv0 ws radial0) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc0_0 xc0_20 rfl rfl) xc0_40 rfl rfl) xc0_60 rfl rfl)
theorem xl0 : link 130 false false (evenRows (read x0)) xv0 ws radial0 = true :=
  linkFull xt0 xc0 (by decide +kernel)
