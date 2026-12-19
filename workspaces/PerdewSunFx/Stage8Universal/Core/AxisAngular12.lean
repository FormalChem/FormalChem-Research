import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a12 : Data := yReal 12
def b12 : Data := yImag 12
theorem yr12_0 : block (angChecks 12 a12 b12) 0 34 = true := by decide +kernel
theorem yr12_34 : block (angChecks 12 a12 b12) 34 34 = true := by decide +kernel
theorem yr12_68 : block (angChecks 12 a12 b12) 68 34 = true := by decide +kernel
theorem yr12_102 : block (angChecks 12 a12 b12) 102 34 = true := by decide +kernel
theorem yr12_136 : block (angChecks 12 a12 b12) 136 34 = true := by decide +kernel
theorem yr12_170 : block (angChecks 12 a12 b12) 170 34 = true := by decide +kernel
theorem yr12_204 : block (angChecks 12 a12 b12) 204 34 = true := by decide +kernel
theorem yr12_238 : block (angChecks 12 a12 b12) 238 20 = true := by decide +kernel
theorem yr12 : angularOK (ycell 12) (read a12) (read b12) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr12_0 yr12_34 rfl rfl) yr12_68 rfl rfl) yr12_102 rfl rfl) yr12_136 rfl rfl) yr12_170 rfl rfl) yr12_204 rfl rfl) yr12_238 rfl rfl) (by decide +kernel)

def yv12 : PackedRows := yPacked 12
theorem yt12_0 : block (taylorOK (read b12) yv12) 0 65 = true := by decide +kernel
theorem yt12_65 : block (taylorOK (read b12) yv12) 65 65 = true := by decide +kernel
theorem yt12_130 : block (taylorOK (read b12) yv12) 130 65 = true := by decide +kernel
theorem yt12_195 : block (taylorOK (read b12) yv12) 195 63 = true := by decide +kernel
theorem yt12 : every (taylorOK (read b12) yv12) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt12_0 yt12_65 rfl rfl) yt12_130 rfl rfl) yt12_195 rfl rfl)
theorem yc12_0 : block (columnOK true (flip 12) yv12 ws angular12) 0 12 = true := by decide +kernel
theorem yc12_12 : block (columnOK true (flip 12) yv12 ws angular12) 12 12 = true := by decide +kernel
theorem yc12_24 : block (columnOK true (flip 12) yv12 ws angular12) 24 12 = true := by decide +kernel
theorem yc12_36 : block (columnOK true (flip 12) yv12 ws angular12) 36 12 = true := by decide +kernel
theorem yc12_48 : block (columnOK true (flip 12) yv12 ws angular12) 48 12 = true := by decide +kernel
theorem yc12_60 : block (columnOK true (flip 12) yv12 ws angular12) 60 1 = true := by decide +kernel
theorem yc12 : every (columnOK true (flip 12) yv12 ws angular12) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc12_0 yc12_12 rfl rfl) yc12_24 rfl rfl) yc12_36 rfl rfl) yc12_48 rfl rfl) yc12_60 rfl rfl)
theorem yl12 : link 258 true (flip 12) (read b12) yv12 ws angular12 = true :=
  linkFull yt12 yc12 (by decide +kernel)
theorem mid12 : intermediateOK angular12 = true := by decide +kernel
theorem yc37_0 : block (columnOK true (flip 37) yv12 ws angular37) 0 12 = true := by decide +kernel
theorem yc37_12 : block (columnOK true (flip 37) yv12 ws angular37) 12 12 = true := by decide +kernel
theorem yc37_24 : block (columnOK true (flip 37) yv12 ws angular37) 24 12 = true := by decide +kernel
theorem yc37_36 : block (columnOK true (flip 37) yv12 ws angular37) 36 12 = true := by decide +kernel
theorem yc37_48 : block (columnOK true (flip 37) yv12 ws angular37) 48 12 = true := by decide +kernel
theorem yc37_60 : block (columnOK true (flip 37) yv12 ws angular37) 60 1 = true := by decide +kernel
theorem yc37 : every (columnOK true (flip 37) yv12 ws angular37) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc37_0 yc37_12 rfl rfl) yc37_24 rfl rfl) yc37_36 rfl rfl) yc37_48 rfl rfl) yc37_60 rfl rfl)
theorem yl37 : link 258 true (flip 37) (read b12) yv12 ws angular37 = true :=
  linkFull yt12 yc37 (by decide +kernel)
theorem mid37 : intermediateOK angular37 = true := by decide +kernel
