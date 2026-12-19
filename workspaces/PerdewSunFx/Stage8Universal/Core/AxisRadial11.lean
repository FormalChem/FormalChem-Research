import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x11 : Data := xTaylor 11
theorem xr11_0 : block (radChecks 11 x11) 0 80 = true := by decide +kernel
theorem xr11_80 : block (radChecks 11 x11) 80 80 = true := by decide +kernel
theorem xr11_160 : block (radChecks 11 x11) 160 80 = true := by decide +kernel
theorem xr11_240 : block (radChecks 11 x11) 240 17 = true := by decide +kernel
theorem xr11 : radialOK (xcell 11) (read x11) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr11_0 xr11_80 rfl rfl) xr11_160 rfl rfl) xr11_240 rfl rfl) (by decide +kernel)

def xv11 : PackedRows := xPacked 11
theorem xt11_0 : block (taylorOK (evenRows (read x11)) xv11) 0 65 = true := by decide +kernel
theorem xt11_65 : block (taylorOK (evenRows (read x11)) xv11) 65 65 = true := by decide +kernel
theorem xt11 : every (taylorOK (evenRows (read x11)) xv11) 130 = true := full (merge (n := 130) xt11_0 xt11_65 rfl rfl)
theorem xc11_0 : block (columnOK false false xv11 ws radial11) 0 20 = true := by decide +kernel
theorem xc11_20 : block (columnOK false false xv11 ws radial11) 20 20 = true := by decide +kernel
theorem xc11_40 : block (columnOK false false xv11 ws radial11) 40 20 = true := by decide +kernel
theorem xc11_60 : block (columnOK false false xv11 ws radial11) 60 1 = true := by decide +kernel
theorem xc11 : every (columnOK false false xv11 ws radial11) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc11_0 xc11_20 rfl rfl) xc11_40 rfl rfl) xc11_60 rfl rfl)
theorem xl11 : link 130 false false (evenRows (read x11)) xv11 ws radial11 = true :=
  linkFull xt11 xc11 (by decide +kernel)
