import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x5 : Data := xTaylor 5
theorem xr5_0 : block (radChecks 5 x5) 0 80 = true := by decide +kernel
theorem xr5_80 : block (radChecks 5 x5) 80 80 = true := by decide +kernel
theorem xr5_160 : block (radChecks 5 x5) 160 80 = true := by decide +kernel
theorem xr5_240 : block (radChecks 5 x5) 240 17 = true := by decide +kernel
theorem xr5 : radialOK (xcell 5) (read x5) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr5_0 xr5_80 rfl rfl) xr5_160 rfl rfl) xr5_240 rfl rfl) (by decide +kernel)

def xv5 : PackedRows := xPacked 5
theorem xt5_0 : block (taylorOK (evenRows (read x5)) xv5) 0 65 = true := by decide +kernel
theorem xt5_65 : block (taylorOK (evenRows (read x5)) xv5) 65 65 = true := by decide +kernel
theorem xt5 : every (taylorOK (evenRows (read x5)) xv5) 130 = true := full (merge (n := 130) xt5_0 xt5_65 rfl rfl)
theorem xc5_0 : block (columnOK false false xv5 ws radial5) 0 20 = true := by decide +kernel
theorem xc5_20 : block (columnOK false false xv5 ws radial5) 20 20 = true := by decide +kernel
theorem xc5_40 : block (columnOK false false xv5 ws radial5) 40 20 = true := by decide +kernel
theorem xc5_60 : block (columnOK false false xv5 ws radial5) 60 1 = true := by decide +kernel
theorem xc5 : every (columnOK false false xv5 ws radial5) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc5_0 xc5_20 rfl rfl) xc5_40 rfl rfl) xc5_60 rfl rfl)
theorem xl5 : link 130 false false (evenRows (read x5)) xv5 ws radial5 = true :=
  linkFull xt5 xc5 (by decide +kernel)
