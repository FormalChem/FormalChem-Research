import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x7 : Data := xTaylor 7
theorem xr7_0 : block (radChecks 7 x7) 0 80 = true := by decide +kernel
theorem xr7_80 : block (radChecks 7 x7) 80 80 = true := by decide +kernel
theorem xr7_160 : block (radChecks 7 x7) 160 80 = true := by decide +kernel
theorem xr7_240 : block (radChecks 7 x7) 240 17 = true := by decide +kernel
theorem xr7 : radialOK (xcell 7) (read x7) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr7_0 xr7_80 rfl rfl) xr7_160 rfl rfl) xr7_240 rfl rfl) (by decide +kernel)

def xv7 : PackedRows := xPacked 7
theorem xt7_0 : block (taylorOK (evenRows (read x7)) xv7) 0 65 = true := by decide +kernel
theorem xt7_65 : block (taylorOK (evenRows (read x7)) xv7) 65 65 = true := by decide +kernel
theorem xt7 : every (taylorOK (evenRows (read x7)) xv7) 130 = true := full (merge (n := 130) xt7_0 xt7_65 rfl rfl)
theorem xc7_0 : block (columnOK false false xv7 ws radial7) 0 20 = true := by decide +kernel
theorem xc7_20 : block (columnOK false false xv7 ws radial7) 20 20 = true := by decide +kernel
theorem xc7_40 : block (columnOK false false xv7 ws radial7) 40 20 = true := by decide +kernel
theorem xc7_60 : block (columnOK false false xv7 ws radial7) 60 1 = true := by decide +kernel
theorem xc7 : every (columnOK false false xv7 ws radial7) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc7_0 xc7_20 rfl rfl) xc7_40 rfl rfl) xc7_60 rfl rfl)
theorem xl7 : link 130 false false (evenRows (read x7)) xv7 ws radial7 = true :=
  linkFull xt7 xc7 (by decide +kernel)
