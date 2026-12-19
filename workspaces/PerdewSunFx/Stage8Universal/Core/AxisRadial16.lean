import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x16 : Data := xTaylor 16
theorem xr16_0 : block (radChecks 16 x16) 0 80 = true := by decide +kernel
theorem xr16_80 : block (radChecks 16 x16) 80 80 = true := by decide +kernel
theorem xr16_160 : block (radChecks 16 x16) 160 80 = true := by decide +kernel
theorem xr16_240 : block (radChecks 16 x16) 240 17 = true := by decide +kernel
theorem xr16 : radialOK (xcell 16) (read x16) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr16_0 xr16_80 rfl rfl) xr16_160 rfl rfl) xr16_240 rfl rfl) (by decide +kernel)

def xv16 : PackedRows := xPacked 16
theorem xt16_0 : block (taylorOK (evenRows (read x16)) xv16) 0 65 = true := by decide +kernel
theorem xt16_65 : block (taylorOK (evenRows (read x16)) xv16) 65 65 = true := by decide +kernel
theorem xt16 : every (taylorOK (evenRows (read x16)) xv16) 130 = true := full (merge (n := 130) xt16_0 xt16_65 rfl rfl)
theorem xc16_0 : block (columnOK false false xv16 ws radial16) 0 20 = true := by decide +kernel
theorem xc16_20 : block (columnOK false false xv16 ws radial16) 20 20 = true := by decide +kernel
theorem xc16_40 : block (columnOK false false xv16 ws radial16) 40 20 = true := by decide +kernel
theorem xc16_60 : block (columnOK false false xv16 ws radial16) 60 1 = true := by decide +kernel
theorem xc16 : every (columnOK false false xv16 ws radial16) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc16_0 xc16_20 rfl rfl) xc16_40 rfl rfl) xc16_60 rfl rfl)
theorem xl16 : link 130 false false (evenRows (read x16)) xv16 ws radial16 = true :=
  linkFull xt16 xc16 (by decide +kernel)
