import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x20 : Data := xTaylor 20
theorem xr20_0 : block (radChecks 20 x20) 0 80 = true := by decide +kernel
theorem xr20_80 : block (radChecks 20 x20) 80 80 = true := by decide +kernel
theorem xr20_160 : block (radChecks 20 x20) 160 80 = true := by decide +kernel
theorem xr20_240 : block (radChecks 20 x20) 240 17 = true := by decide +kernel
theorem xr20 : radialOK (xcell 20) (read x20) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr20_0 xr20_80 rfl rfl) xr20_160 rfl rfl) xr20_240 rfl rfl) (by decide +kernel)

def xv20 : PackedRows := xPacked 20
theorem xt20_0 : block (taylorOK (evenRows (read x20)) xv20) 0 65 = true := by decide +kernel
theorem xt20_65 : block (taylorOK (evenRows (read x20)) xv20) 65 65 = true := by decide +kernel
theorem xt20 : every (taylorOK (evenRows (read x20)) xv20) 130 = true := full (merge (n := 130) xt20_0 xt20_65 rfl rfl)
theorem xc20_0 : block (columnOK false false xv20 ws radial20) 0 20 = true := by decide +kernel
theorem xc20_20 : block (columnOK false false xv20 ws radial20) 20 20 = true := by decide +kernel
theorem xc20_40 : block (columnOK false false xv20 ws radial20) 40 20 = true := by decide +kernel
theorem xc20_60 : block (columnOK false false xv20 ws radial20) 60 1 = true := by decide +kernel
theorem xc20 : every (columnOK false false xv20 ws radial20) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc20_0 xc20_20 rfl rfl) xc20_40 rfl rfl) xc20_60 rfl rfl)
theorem xl20 : link 130 false false (evenRows (read x20)) xv20 ws radial20 = true :=
  linkFull xt20 xc20 (by decide +kernel)
