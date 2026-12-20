import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x15 : Data := xTaylor 15
theorem xr15_0 : block (radChecks 15 x15) 0 80 = true := by decide +kernel
theorem xr15_80 : block (radChecks 15 x15) 80 80 = true := by decide +kernel
theorem xr15_160 : block (radChecks 15 x15) 160 80 = true := by decide +kernel
theorem xr15_240 : block (radChecks 15 x15) 240 17 = true := by decide +kernel
theorem xr15 : radialOK (xcell 15) (read x15) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr15_0 xr15_80 rfl rfl) xr15_160 rfl rfl) xr15_240 rfl rfl) (by decide +kernel)

def xv15 : PackedRows := xPacked 15
theorem xt15_0 : block (taylorOK (evenRows (read x15)) xv15) 0 65 = true := by decide +kernel
theorem xt15_65 : block (taylorOK (evenRows (read x15)) xv15) 65 65 = true := by decide +kernel
theorem xt15 : every (taylorOK (evenRows (read x15)) xv15) 130 = true := full (merge (n := 130) xt15_0 xt15_65 rfl rfl)
theorem xc15_0 : block (columnOK false false xv15 ws radial15) 0 20 = true := by decide +kernel
theorem xc15_20 : block (columnOK false false xv15 ws radial15) 20 20 = true := by decide +kernel
theorem xc15_40 : block (columnOK false false xv15 ws radial15) 40 20 = true := by decide +kernel
theorem xc15_60 : block (columnOK false false xv15 ws radial15) 60 1 = true := by decide +kernel
theorem xc15 : every (columnOK false false xv15 ws radial15) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc15_0 xc15_20 rfl rfl) xc15_40 rfl rfl) xc15_60 rfl rfl)
theorem xl15 : link 130 false false (evenRows (read x15)) xv15 ws radial15 = true :=
  linkFull xt15 xc15 (by decide +kernel)
