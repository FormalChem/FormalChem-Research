import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x22 : Data := xTaylor 22
theorem xr22_0 : block (radChecks 22 x22) 0 80 = true := by decide +kernel
theorem xr22_80 : block (radChecks 22 x22) 80 80 = true := by decide +kernel
theorem xr22_160 : block (radChecks 22 x22) 160 80 = true := by decide +kernel
theorem xr22_240 : block (radChecks 22 x22) 240 17 = true := by decide +kernel
theorem xr22 : radialOK (xcell 22) (read x22) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr22_0 xr22_80 rfl rfl) xr22_160 rfl rfl) xr22_240 rfl rfl) (by decide +kernel)

def xv22 : PackedRows := xPacked 22
theorem xt22_0 : block (taylorOK (evenRows (read x22)) xv22) 0 65 = true := by decide +kernel
theorem xt22_65 : block (taylorOK (evenRows (read x22)) xv22) 65 65 = true := by decide +kernel
theorem xt22 : every (taylorOK (evenRows (read x22)) xv22) 130 = true := full (merge (n := 130) xt22_0 xt22_65 rfl rfl)
theorem xc22_0 : block (columnOK false false xv22 ws radial22) 0 20 = true := by decide +kernel
theorem xc22_20 : block (columnOK false false xv22 ws radial22) 20 20 = true := by decide +kernel
theorem xc22_40 : block (columnOK false false xv22 ws radial22) 40 20 = true := by decide +kernel
theorem xc22_60 : block (columnOK false false xv22 ws radial22) 60 1 = true := by decide +kernel
theorem xc22 : every (columnOK false false xv22 ws radial22) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc22_0 xc22_20 rfl rfl) xc22_40 rfl rfl) xc22_60 rfl rfl)
theorem xl22 : link 130 false false (evenRows (read x22)) xv22 ws radial22 = true :=
  linkFull xt22 xc22 (by decide +kernel)
