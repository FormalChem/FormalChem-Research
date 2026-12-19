import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def x9 : Data := xTaylor 9
theorem xr9_0 : block (radChecks 9 x9) 0 80 = true := by decide +kernel
theorem xr9_80 : block (radChecks 9 x9) 80 80 = true := by decide +kernel
theorem xr9_160 : block (radChecks 9 x9) 160 80 = true := by decide +kernel
theorem xr9_240 : block (radChecks 9 x9) 240 17 = true := by decide +kernel
theorem xr9 : radialOK (xcell 9) (read x9) = true :=
  radFull (merge (n := 257) (merge (n := 240) (merge (n := 160) xr9_0 xr9_80 rfl rfl) xr9_160 rfl rfl) xr9_240 rfl rfl) (by decide +kernel)

def xv9 : PackedRows := xPacked 9
theorem xt9_0 : block (taylorOK (evenRows (read x9)) xv9) 0 65 = true := by decide +kernel
theorem xt9_65 : block (taylorOK (evenRows (read x9)) xv9) 65 65 = true := by decide +kernel
theorem xt9 : every (taylorOK (evenRows (read x9)) xv9) 130 = true := full (merge (n := 130) xt9_0 xt9_65 rfl rfl)
theorem xc9_0 : block (columnOK false false xv9 ws radial9) 0 20 = true := by decide +kernel
theorem xc9_20 : block (columnOK false false xv9 ws radial9) 20 20 = true := by decide +kernel
theorem xc9_40 : block (columnOK false false xv9 ws radial9) 40 20 = true := by decide +kernel
theorem xc9_60 : block (columnOK false false xv9 ws radial9) 60 1 = true := by decide +kernel
theorem xc9 : every (columnOK false false xv9 ws radial9) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 40) xc9_0 xc9_20 rfl rfl) xc9_40 rfl rfl) xc9_60 rfl rfl)
theorem xl9 : link 130 false false (evenRows (read x9)) xv9 ws radial9 = true :=
  linkFull xt9 xc9 (by decide +kernel)
