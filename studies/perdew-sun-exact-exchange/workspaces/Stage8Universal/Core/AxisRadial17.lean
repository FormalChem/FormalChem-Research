import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x17 : Data := xTaylor 17
theorem xr17_0 : block (radChecks 17 x17) 0 80 = true := by decide +kernel
theorem xr17_80 : block (radChecks 17 x17) 80 80 = true := by decide +kernel
theorem xr17_160 : block (radChecks 17 x17) 160 80 = true := by decide +kernel
theorem xr17_240 : block (radChecks 17 x17) 240 17 = true := by decide +kernel
theorem xr17 : radialOK (xcell 17) (read x17) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr17_0 xr17_80 rfl rfl) xr17_160 rfl rfl) xr17_240 rfl rfl) (by decide +kernel)

def xv17 : PackedRows := xPacked 17
theorem xt17_0 : block (taylorOK (evenRows (read x17)) xv17) 0 65 = true := by decide +kernel
theorem xt17_65 : block (taylorOK (evenRows (read x17)) xv17) 65 65 = true := by decide +kernel
theorem xt17 : every (taylorOK (evenRows (read x17)) xv17) 130 = true := full (merge (n := 130) xt17_0 xt17_65 rfl rfl)
theorem xc17_0 : block (columnOK false false xv17 ws radial17) 0 20 = true := by decide +kernel
theorem xc17_20 : block (columnOK false false xv17 ws radial17) 20 20 = true := by decide +kernel
theorem xc17_40 : block (columnOK false false xv17 ws radial17) 40 20 = true := by decide +kernel
theorem xc17_60 : block (columnOK false false xv17 ws radial17) 60 1 = true := by decide +kernel
theorem xc17 : every (columnOK false false xv17 ws radial17) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc17_0 xc17_20 rfl rfl) xc17_40 rfl rfl) xc17_60 rfl rfl)
theorem xl17 : link 130 false false (evenRows (read x17)) xv17 ws radial17 = true :=
  linkFull xt17 xc17 (by decide +kernel)
