import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x8 : Data := xTaylor 8
theorem xr8_0 : block (radChecks 8 x8) 0 80 = true := by decide +kernel
theorem xr8_80 : block (radChecks 8 x8) 80 80 = true := by decide +kernel
theorem xr8_160 : block (radChecks 8 x8) 160 80 = true := by decide +kernel
theorem xr8_240 : block (radChecks 8 x8) 240 17 = true := by decide +kernel
theorem xr8 : radialOK (xcell 8) (read x8) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr8_0 xr8_80 rfl rfl) xr8_160 rfl rfl) xr8_240 rfl rfl) (by decide +kernel)

def xv8 : PackedRows := xPacked 8
theorem xt8_0 : block (taylorOK (evenRows (read x8)) xv8) 0 65 = true := by decide +kernel
theorem xt8_65 : block (taylorOK (evenRows (read x8)) xv8) 65 65 = true := by decide +kernel
theorem xt8 : every (taylorOK (evenRows (read x8)) xv8) 130 = true := full (merge (n := 130) xt8_0 xt8_65 rfl rfl)
theorem xc8_0 : block (columnOK false false xv8 ws radial8) 0 20 = true := by decide +kernel
theorem xc8_20 : block (columnOK false false xv8 ws radial8) 20 20 = true := by decide +kernel
theorem xc8_40 : block (columnOK false false xv8 ws radial8) 40 20 = true := by decide +kernel
theorem xc8_60 : block (columnOK false false xv8 ws radial8) 60 1 = true := by decide +kernel
theorem xc8 : every (columnOK false false xv8 ws radial8) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc8_0 xc8_20 rfl rfl) xc8_40 rfl rfl) xc8_60 rfl rfl)
theorem xl8 : link 130 false false (evenRows (read x8)) xv8 ws radial8 = true :=
  linkFull xt8 xc8 (by decide +kernel)
