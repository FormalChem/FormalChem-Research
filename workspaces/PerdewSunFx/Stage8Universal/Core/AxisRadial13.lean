import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x13 : Data := xTaylor 13
theorem xr13_0 : block (radChecks 13 x13) 0 80 = true := by decide +kernel
theorem xr13_80 : block (radChecks 13 x13) 80 80 = true := by decide +kernel
theorem xr13_160 : block (radChecks 13 x13) 160 80 = true := by decide +kernel
theorem xr13_240 : block (radChecks 13 x13) 240 17 = true := by decide +kernel
theorem xr13 : radialOK (xcell 13) (read x13) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr13_0 xr13_80 rfl rfl) xr13_160 rfl rfl) xr13_240 rfl rfl) (by decide +kernel)

def xv13 : PackedRows := xPacked 13
theorem xt13_0 : block (taylorOK (evenRows (read x13)) xv13) 0 65 = true := by decide +kernel
theorem xt13_65 : block (taylorOK (evenRows (read x13)) xv13) 65 65 = true := by decide +kernel
theorem xt13 : every (taylorOK (evenRows (read x13)) xv13) 130 = true := full (merge (n := 130) xt13_0 xt13_65 rfl rfl)
theorem xc13_0 : block (columnOK false false xv13 ws radial13) 0 20 = true := by decide +kernel
theorem xc13_20 : block (columnOK false false xv13 ws radial13) 20 20 = true := by decide +kernel
theorem xc13_40 : block (columnOK false false xv13 ws radial13) 40 20 = true := by decide +kernel
theorem xc13_60 : block (columnOK false false xv13 ws radial13) 60 1 = true := by decide +kernel
theorem xc13 : every (columnOK false false xv13 ws radial13) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc13_0 xc13_20 rfl rfl) xc13_40 rfl rfl) xc13_60 rfl rfl)
theorem xl13 : link 130 false false (evenRows (read x13)) xv13 ws radial13 = true :=
  linkFull xt13 xc13 (by decide +kernel)
