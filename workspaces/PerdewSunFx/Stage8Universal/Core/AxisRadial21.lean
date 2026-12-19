import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x21 : Data := xTaylor 21
theorem xr21_0 : block (radChecks 21 x21) 0 80 = true := by decide +kernel
theorem xr21_80 : block (radChecks 21 x21) 80 80 = true := by decide +kernel
theorem xr21_160 : block (radChecks 21 x21) 160 80 = true := by decide +kernel
theorem xr21_240 : block (radChecks 21 x21) 240 17 = true := by decide +kernel
theorem xr21 : radialOK (xcell 21) (read x21) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr21_0 xr21_80 rfl rfl) xr21_160 rfl rfl) xr21_240 rfl rfl) (by decide +kernel)

def xv21 : PackedRows := xPacked 21
theorem xt21_0 : block (taylorOK (evenRows (read x21)) xv21) 0 65 = true := by decide +kernel
theorem xt21_65 : block (taylorOK (evenRows (read x21)) xv21) 65 65 = true := by decide +kernel
theorem xt21 : every (taylorOK (evenRows (read x21)) xv21) 130 = true := full (merge (n := 130) xt21_0 xt21_65 rfl rfl)
theorem xc21_0 : block (columnOK false false xv21 ws radial21) 0 20 = true := by decide +kernel
theorem xc21_20 : block (columnOK false false xv21 ws radial21) 20 20 = true := by decide +kernel
theorem xc21_40 : block (columnOK false false xv21 ws radial21) 40 20 = true := by decide +kernel
theorem xc21_60 : block (columnOK false false xv21 ws radial21) 60 1 = true := by decide +kernel
theorem xc21 : every (columnOK false false xv21 ws radial21) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc21_0 xc21_20 rfl rfl) xc21_40 rfl rfl) xc21_60 rfl rfl)
theorem xl21 : link 130 false false (evenRows (read x21)) xv21 ws radial21 = true :=
  linkFull xt21 xc21 (by decide +kernel)
