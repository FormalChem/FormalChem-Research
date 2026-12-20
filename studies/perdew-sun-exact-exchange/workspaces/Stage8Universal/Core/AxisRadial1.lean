import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x1 : Data := xTaylor 1
theorem xr1_0 : block (radChecks 1 x1) 0 80 = true := by decide +kernel
theorem xr1_80 : block (radChecks 1 x1) 80 80 = true := by decide +kernel
theorem xr1_160 : block (radChecks 1 x1) 160 80 = true := by decide +kernel
theorem xr1_240 : block (radChecks 1 x1) 240 17 = true := by decide +kernel
theorem xr1 : radialOK (xcell 1) (read x1) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr1_0 xr1_80 rfl rfl) xr1_160 rfl rfl) xr1_240 rfl rfl) (by decide +kernel)

def xv1 : PackedRows := xPacked 1
theorem xt1_0 : block (taylorOK (evenRows (read x1)) xv1) 0 65 = true := by decide +kernel
theorem xt1_65 : block (taylorOK (evenRows (read x1)) xv1) 65 65 = true := by decide +kernel
theorem xt1 : every (taylorOK (evenRows (read x1)) xv1) 130 = true := full (merge (n := 130) xt1_0 xt1_65 rfl rfl)
theorem xc1_0 : block (columnOK false false xv1 ws radial1) 0 20 = true := by decide +kernel
theorem xc1_20 : block (columnOK false false xv1 ws radial1) 20 20 = true := by decide +kernel
theorem xc1_40 : block (columnOK false false xv1 ws radial1) 40 20 = true := by decide +kernel
theorem xc1_60 : block (columnOK false false xv1 ws radial1) 60 1 = true := by decide +kernel
theorem xc1 : every (columnOK false false xv1 ws radial1) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc1_0 xc1_20 rfl rfl) xc1_40 rfl rfl) xc1_60 rfl rfl)
theorem xl1 : link 130 false false (evenRows (read x1)) xv1 ws radial1 = true :=
  linkFull xt1 xc1 (by decide +kernel)
