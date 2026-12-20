import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x14 : Data := xTaylor 14
theorem xr14_0 : block (radChecks 14 x14) 0 80 = true := by decide +kernel
theorem xr14_80 : block (radChecks 14 x14) 80 80 = true := by decide +kernel
theorem xr14_160 : block (radChecks 14 x14) 160 80 = true := by decide +kernel
theorem xr14_240 : block (radChecks 14 x14) 240 17 = true := by decide +kernel
theorem xr14 : radialOK (xcell 14) (read x14) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr14_0 xr14_80 rfl rfl) xr14_160 rfl rfl) xr14_240 rfl rfl) (by decide +kernel)

def xv14 : PackedRows := xPacked 14
theorem xt14_0 : block (taylorOK (evenRows (read x14)) xv14) 0 65 = true := by decide +kernel
theorem xt14_65 : block (taylorOK (evenRows (read x14)) xv14) 65 65 = true := by decide +kernel
theorem xt14 : every (taylorOK (evenRows (read x14)) xv14) 130 = true := full (merge (n := 130) xt14_0 xt14_65 rfl rfl)
theorem xc14_0 : block (columnOK false false xv14 ws radial14) 0 20 = true := by decide +kernel
theorem xc14_20 : block (columnOK false false xv14 ws radial14) 20 20 = true := by decide +kernel
theorem xc14_40 : block (columnOK false false xv14 ws radial14) 40 20 = true := by decide +kernel
theorem xc14_60 : block (columnOK false false xv14 ws radial14) 60 1 = true := by decide +kernel
theorem xc14 : every (columnOK false false xv14 ws radial14) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc14_0 xc14_20 rfl rfl) xc14_40 rfl rfl) xc14_60 rfl rfl)
theorem xl14 : link 130 false false (evenRows (read x14)) xv14 ws radial14 = true :=
  linkFull xt14 xc14 (by decide +kernel)
