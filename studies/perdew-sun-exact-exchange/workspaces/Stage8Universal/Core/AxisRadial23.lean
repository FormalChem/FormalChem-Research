import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x23 : Data := xTaylor 23
theorem xr23_0 : block (radChecks 23 x23) 0 80 = true := by decide +kernel
theorem xr23_80 : block (radChecks 23 x23) 80 80 = true := by decide +kernel
theorem xr23_160 : block (radChecks 23 x23) 160 80 = true := by decide +kernel
theorem xr23_240 : block (radChecks 23 x23) 240 17 = true := by decide +kernel
theorem xr23 : radialOK (xcell 23) (read x23) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr23_0 xr23_80 rfl rfl) xr23_160 rfl rfl) xr23_240 rfl rfl) (by decide +kernel)

def xv23 : PackedRows := xPacked 23
theorem xt23_0 : block (taylorOK (evenRows (read x23)) xv23) 0 65 = true := by decide +kernel
theorem xt23_65 : block (taylorOK (evenRows (read x23)) xv23) 65 65 = true := by decide +kernel
theorem xt23 : every (taylorOK (evenRows (read x23)) xv23) 130 = true := full (merge (n := 130) xt23_0 xt23_65 rfl rfl)
theorem xc23_0 : block (columnOK false false xv23 ws radial23) 0 20 = true := by decide +kernel
theorem xc23_20 : block (columnOK false false xv23 ws radial23) 20 20 = true := by decide +kernel
theorem xc23_40 : block (columnOK false false xv23 ws radial23) 40 20 = true := by decide +kernel
theorem xc23_60 : block (columnOK false false xv23 ws radial23) 60 1 = true := by decide +kernel
theorem xc23 : every (columnOK false false xv23 ws radial23) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc23_0 xc23_20 rfl rfl) xc23_40 rfl rfl) xc23_60 rfl rfl)
theorem xl23 : link 130 false false (evenRows (read x23)) xv23 ws radial23 = true :=
  linkFull xt23 xc23 (by decide +kernel)
