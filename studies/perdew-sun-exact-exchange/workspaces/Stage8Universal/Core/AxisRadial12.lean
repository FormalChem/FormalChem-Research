import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x12 : Data := xTaylor 12
theorem xr12_0 : block (radChecks 12 x12) 0 80 = true := by decide +kernel
theorem xr12_80 : block (radChecks 12 x12) 80 80 = true := by decide +kernel
theorem xr12_160 : block (radChecks 12 x12) 160 80 = true := by decide +kernel
theorem xr12_240 : block (radChecks 12 x12) 240 17 = true := by decide +kernel
theorem xr12 : radialOK (xcell 12) (read x12) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr12_0 xr12_80 rfl rfl) xr12_160 rfl rfl) xr12_240 rfl rfl) (by decide +kernel)

def xv12 : PackedRows := xPacked 12
theorem xt12_0 : block (taylorOK (evenRows (read x12)) xv12) 0 65 = true := by decide +kernel
theorem xt12_65 : block (taylorOK (evenRows (read x12)) xv12) 65 65 = true := by decide +kernel
theorem xt12 : every (taylorOK (evenRows (read x12)) xv12) 130 = true := full (merge (n := 130) xt12_0 xt12_65 rfl rfl)
theorem xc12_0 : block (columnOK false false xv12 ws radial12) 0 20 = true := by decide +kernel
theorem xc12_20 : block (columnOK false false xv12 ws radial12) 20 20 = true := by decide +kernel
theorem xc12_40 : block (columnOK false false xv12 ws radial12) 40 20 = true := by decide +kernel
theorem xc12_60 : block (columnOK false false xv12 ws radial12) 60 1 = true := by decide +kernel
theorem xc12 : every (columnOK false false xv12 ws radial12) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc12_0 xc12_20 rfl rfl) xc12_40 rfl rfl) xc12_60 rfl rfl)
theorem xl12 : link 130 false false (evenRows (read x12)) xv12 ws radial12 = true :=
  linkFull xt12 xc12 (by decide +kernel)
