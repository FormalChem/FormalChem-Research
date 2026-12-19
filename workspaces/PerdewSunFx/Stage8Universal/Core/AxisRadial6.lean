import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x6 : Data := xTaylor 6
theorem xr6_0 : block (radChecks 6 x6) 0 80 = true := by decide +kernel
theorem xr6_80 : block (radChecks 6 x6) 80 80 = true := by decide +kernel
theorem xr6_160 : block (radChecks 6 x6) 160 80 = true := by decide +kernel
theorem xr6_240 : block (radChecks 6 x6) 240 17 = true := by decide +kernel
theorem xr6 : radialOK (xcell 6) (read x6) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr6_0 xr6_80 rfl rfl) xr6_160 rfl rfl) xr6_240 rfl rfl) (by decide +kernel)

def xv6 : PackedRows := xPacked 6
theorem xt6_0 : block (taylorOK (evenRows (read x6)) xv6) 0 65 = true := by decide +kernel
theorem xt6_65 : block (taylorOK (evenRows (read x6)) xv6) 65 65 = true := by decide +kernel
theorem xt6 : every (taylorOK (evenRows (read x6)) xv6) 130 = true := full (merge (n := 130) xt6_0 xt6_65 rfl rfl)
theorem xc6_0 : block (columnOK false false xv6 ws radial6) 0 20 = true := by decide +kernel
theorem xc6_20 : block (columnOK false false xv6 ws radial6) 20 20 = true := by decide +kernel
theorem xc6_40 : block (columnOK false false xv6 ws radial6) 40 20 = true := by decide +kernel
theorem xc6_60 : block (columnOK false false xv6 ws radial6) 60 1 = true := by decide +kernel
theorem xc6 : every (columnOK false false xv6 ws radial6) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc6_0 xc6_20 rfl rfl) xc6_40 rfl rfl) xc6_60 rfl rfl)
theorem xl6 : link 130 false false (evenRows (read x6)) xv6 ws radial6 = true :=
  linkFull xt6 xc6 (by decide +kernel)
