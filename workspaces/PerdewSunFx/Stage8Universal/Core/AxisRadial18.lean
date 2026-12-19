import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x18 : Data := xTaylor 18
theorem xr18_0 : block (radChecks 18 x18) 0 80 = true := by decide +kernel
theorem xr18_80 : block (radChecks 18 x18) 80 80 = true := by decide +kernel
theorem xr18_160 : block (radChecks 18 x18) 160 80 = true := by decide +kernel
theorem xr18_240 : block (radChecks 18 x18) 240 17 = true := by decide +kernel
theorem xr18 : radialOK (xcell 18) (read x18) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr18_0 xr18_80 rfl rfl) xr18_160 rfl rfl) xr18_240 rfl rfl) (by decide +kernel)

def xv18 : PackedRows := xPacked 18
theorem xt18_0 : block (taylorOK (evenRows (read x18)) xv18) 0 65 = true := by decide +kernel
theorem xt18_65 : block (taylorOK (evenRows (read x18)) xv18) 65 65 = true := by decide +kernel
theorem xt18 : every (taylorOK (evenRows (read x18)) xv18) 130 = true := full (merge (n := 130) xt18_0 xt18_65 rfl rfl)
theorem xc18_0 : block (columnOK false false xv18 ws radial18) 0 20 = true := by decide +kernel
theorem xc18_20 : block (columnOK false false xv18 ws radial18) 20 20 = true := by decide +kernel
theorem xc18_40 : block (columnOK false false xv18 ws radial18) 40 20 = true := by decide +kernel
theorem xc18_60 : block (columnOK false false xv18 ws radial18) 60 1 = true := by decide +kernel
theorem xc18 : every (columnOK false false xv18 ws radial18) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc18_0 xc18_20 rfl rfl) xc18_40 rfl rfl) xc18_60 rfl rfl)
theorem xl18 : link 130 false false (evenRows (read x18)) xv18 ws radial18 = true :=
  linkFull xt18 xc18 (by decide +kernel)
