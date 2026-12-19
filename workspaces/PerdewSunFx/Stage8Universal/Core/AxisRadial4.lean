import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x4 : Data := xTaylor 4
theorem xr4_0 : block (radChecks 4 x4) 0 80 = true := by decide +kernel
theorem xr4_80 : block (radChecks 4 x4) 80 80 = true := by decide +kernel
theorem xr4_160 : block (radChecks 4 x4) 160 80 = true := by decide +kernel
theorem xr4_240 : block (radChecks 4 x4) 240 17 = true := by decide +kernel
theorem xr4 : radialOK (xcell 4) (read x4) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr4_0 xr4_80 rfl rfl) xr4_160 rfl rfl) xr4_240 rfl rfl) (by decide +kernel)

def xv4 : PackedRows := xPacked 4
theorem xt4_0 : block (taylorOK (evenRows (read x4)) xv4) 0 65 = true := by decide +kernel
theorem xt4_65 : block (taylorOK (evenRows (read x4)) xv4) 65 65 = true := by decide +kernel
theorem xt4 : every (taylorOK (evenRows (read x4)) xv4) 130 = true := full (merge (n := 130) xt4_0 xt4_65 rfl rfl)
theorem xc4_0 : block (columnOK false false xv4 ws radial4) 0 20 = true := by decide +kernel
theorem xc4_20 : block (columnOK false false xv4 ws radial4) 20 20 = true := by decide +kernel
theorem xc4_40 : block (columnOK false false xv4 ws radial4) 40 20 = true := by decide +kernel
theorem xc4_60 : block (columnOK false false xv4 ws radial4) 60 1 = true := by decide +kernel
theorem xc4 : every (columnOK false false xv4 ws radial4) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc4_0 xc4_20 rfl rfl) xc4_40 rfl rfl) xc4_60 rfl rfl)
theorem xl4 : link 130 false false (evenRows (read x4)) xv4 ws radial4 = true :=
  linkFull xt4 xc4 (by decide +kernel)
