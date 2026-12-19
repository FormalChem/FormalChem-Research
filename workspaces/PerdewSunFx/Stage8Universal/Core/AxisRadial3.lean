import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x3 : Data := xTaylor 3
theorem xr3_0 : block (radChecks 3 x3) 0 80 = true := by decide +kernel
theorem xr3_80 : block (radChecks 3 x3) 80 80 = true := by decide +kernel
theorem xr3_160 : block (radChecks 3 x3) 160 80 = true := by decide +kernel
theorem xr3_240 : block (radChecks 3 x3) 240 17 = true := by decide +kernel
theorem xr3 : radialOK (xcell 3) (read x3) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr3_0 xr3_80 rfl rfl) xr3_160 rfl rfl) xr3_240 rfl rfl) (by decide +kernel)

def xv3 : PackedRows := xPacked 3
theorem xt3_0 : block (taylorOK (evenRows (read x3)) xv3) 0 65 = true := by decide +kernel
theorem xt3_65 : block (taylorOK (evenRows (read x3)) xv3) 65 65 = true := by decide +kernel
theorem xt3 : every (taylorOK (evenRows (read x3)) xv3) 130 = true := full (merge (n := 130) xt3_0 xt3_65 rfl rfl)
theorem xc3_0 : block (columnOK false false xv3 ws radial3) 0 20 = true := by decide +kernel
theorem xc3_20 : block (columnOK false false xv3 ws radial3) 20 20 = true := by decide +kernel
theorem xc3_40 : block (columnOK false false xv3 ws radial3) 40 20 = true := by decide +kernel
theorem xc3_60 : block (columnOK false false xv3 ws radial3) 60 1 = true := by decide +kernel
theorem xc3 : every (columnOK false false xv3 ws radial3) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc3_0 xc3_20 rfl rfl) xc3_40 rfl rfl) xc3_60 rfl rfl)
theorem xl3 : link 130 false false (evenRows (read x3)) xv3 ws radial3 = true :=
  linkFull xt3 xc3 (by decide +kernel)
