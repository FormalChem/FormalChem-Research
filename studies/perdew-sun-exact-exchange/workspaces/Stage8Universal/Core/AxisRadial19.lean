import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x19 : Data := xTaylor 19
theorem xr19_0 : block (radChecks 19 x19) 0 80 = true := by decide +kernel
theorem xr19_80 : block (radChecks 19 x19) 80 80 = true := by decide +kernel
theorem xr19_160 : block (radChecks 19 x19) 160 80 = true := by decide +kernel
theorem xr19_240 : block (radChecks 19 x19) 240 17 = true := by decide +kernel
theorem xr19 : radialOK (xcell 19) (read x19) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr19_0 xr19_80 rfl rfl) xr19_160 rfl rfl) xr19_240 rfl rfl) (by decide +kernel)

def xv19 : PackedRows := xPacked 19
theorem xt19_0 : block (taylorOK (evenRows (read x19)) xv19) 0 65 = true := by decide +kernel
theorem xt19_65 : block (taylorOK (evenRows (read x19)) xv19) 65 65 = true := by decide +kernel
theorem xt19 : every (taylorOK (evenRows (read x19)) xv19) 130 = true := full (merge (n := 130) xt19_0 xt19_65 rfl rfl)
theorem xc19_0 : block (columnOK false false xv19 ws radial19) 0 20 = true := by decide +kernel
theorem xc19_20 : block (columnOK false false xv19 ws radial19) 20 20 = true := by decide +kernel
theorem xc19_40 : block (columnOK false false xv19 ws radial19) 40 20 = true := by decide +kernel
theorem xc19_60 : block (columnOK false false xv19 ws radial19) 60 1 = true := by decide +kernel
theorem xc19 : every (columnOK false false xv19 ws radial19) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc19_0 xc19_20 rfl rfl) xc19_40 rfl rfl) xc19_60 rfl rfl)
theorem xl19 : link 130 false false (evenRows (read x19)) xv19 ws radial19 = true :=
  linkFull xt19 xc19 (by decide +kernel)
