import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x10 : Data := xTaylor 10
theorem xr10_0 : block (radChecks 10 x10) 0 80 = true := by decide +kernel
theorem xr10_80 : block (radChecks 10 x10) 80 80 = true := by decide +kernel
theorem xr10_160 : block (radChecks 10 x10) 160 80 = true := by decide +kernel
theorem xr10_240 : block (radChecks 10 x10) 240 17 = true := by decide +kernel
theorem xr10 : radialOK (xcell 10) (read x10) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr10_0 xr10_80 rfl rfl) xr10_160 rfl rfl) xr10_240 rfl rfl) (by decide +kernel)

def xv10 : PackedRows := xPacked 10
theorem xt10_0 : block (taylorOK (evenRows (read x10)) xv10) 0 65 = true := by decide +kernel
theorem xt10_65 : block (taylorOK (evenRows (read x10)) xv10) 65 65 = true := by decide +kernel
theorem xt10 : every (taylorOK (evenRows (read x10)) xv10) 130 = true := full (merge (n := 130) xt10_0 xt10_65 rfl rfl)
theorem xc10_0 : block (columnOK false false xv10 ws radial10) 0 20 = true := by decide +kernel
theorem xc10_20 : block (columnOK false false xv10 ws radial10) 20 20 = true := by decide +kernel
theorem xc10_40 : block (columnOK false false xv10 ws radial10) 40 20 = true := by decide +kernel
theorem xc10_60 : block (columnOK false false xv10 ws radial10) 60 1 = true := by decide +kernel
theorem xc10 : every (columnOK false false xv10 ws radial10) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc10_0 xc10_20 rfl rfl) xc10_40 rfl rfl) xc10_60 rfl rfl)
theorem xl10 : link 130 false false (evenRows (read x10)) xv10 ws radial10 = true :=
  linkFull xt10 xc10 (by decide +kernel)
