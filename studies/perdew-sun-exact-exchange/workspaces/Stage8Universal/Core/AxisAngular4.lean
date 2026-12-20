import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a4 : Data := yReal 4
def b4 : Data := yImag 4
theorem yr4_0 : block (angChecks 4 a4 b4) 0 34 = true := by decide +kernel
theorem yr4_34 : block (angChecks 4 a4 b4) 34 34 = true := by decide +kernel
theorem yr4_68 : block (angChecks 4 a4 b4) 68 34 = true := by decide +kernel
theorem yr4_102 : block (angChecks 4 a4 b4) 102 34 = true := by decide +kernel
theorem yr4_136 : block (angChecks 4 a4 b4) 136 34 = true := by decide +kernel
theorem yr4_170 : block (angChecks 4 a4 b4) 170 34 = true := by decide +kernel
theorem yr4_204 : block (angChecks 4 a4 b4) 204 34 = true := by decide +kernel
theorem yr4_238 : block (angChecks 4 a4 b4) 238 20 = true := by decide +kernel
theorem yr4 : angularOK (ycell 4) (read a4) (read b4) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr4_0 yr4_34 rfl rfl) yr4_68 rfl rfl) yr4_102 rfl rfl) yr4_136 rfl rfl) yr4_170 rfl rfl) yr4_204 rfl rfl) yr4_238 rfl rfl) (by decide +kernel)

def yv4 : PackedRows := yPacked 4
theorem yt4_0 : block (taylorOK (read b4) yv4) 0 65 = true := by decide +kernel
theorem yt4_65 : block (taylorOK (read b4) yv4) 65 65 = true := by decide +kernel
theorem yt4_130 : block (taylorOK (read b4) yv4) 130 65 = true := by decide +kernel
theorem yt4_195 : block (taylorOK (read b4) yv4) 195 63 = true := by decide +kernel
theorem yt4 : every (taylorOK (read b4) yv4) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt4_0 yt4_65 rfl rfl) yt4_130 rfl rfl) yt4_195 rfl rfl)
theorem yc4_0 : block (columnOK true (flip 4) yv4 ws angular4) 0 12 = true := by decide +kernel
theorem yc4_12 : block (columnOK true (flip 4) yv4 ws angular4) 12 12 = true := by decide +kernel
theorem yc4_24 : block (columnOK true (flip 4) yv4 ws angular4) 24 12 = true := by decide +kernel
theorem yc4_36 : block (columnOK true (flip 4) yv4 ws angular4) 36 12 = true := by decide +kernel
theorem yc4_48 : block (columnOK true (flip 4) yv4 ws angular4) 48 12 = true := by decide +kernel
theorem yc4_60 : block (columnOK true (flip 4) yv4 ws angular4) 60 1 = true := by decide +kernel
theorem yc4 : every (columnOK true (flip 4) yv4 ws angular4) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc4_0 yc4_12 rfl rfl) yc4_24 rfl rfl) yc4_36 rfl rfl) yc4_48 rfl rfl) yc4_60 rfl rfl)
theorem yl4 : link 258 true (flip 4) (read b4) yv4 ws angular4 = true :=
  linkFull yt4 yc4 (by decide +kernel)
theorem mid4 : intermediateOK angular4 = true := by decide +kernel
theorem yc29_0 : block (columnOK true (flip 29) yv4 ws angular29) 0 12 = true := by decide +kernel
theorem yc29_12 : block (columnOK true (flip 29) yv4 ws angular29) 12 12 = true := by decide +kernel
theorem yc29_24 : block (columnOK true (flip 29) yv4 ws angular29) 24 12 = true := by decide +kernel
theorem yc29_36 : block (columnOK true (flip 29) yv4 ws angular29) 36 12 = true := by decide +kernel
theorem yc29_48 : block (columnOK true (flip 29) yv4 ws angular29) 48 12 = true := by decide +kernel
theorem yc29_60 : block (columnOK true (flip 29) yv4 ws angular29) 60 1 = true := by decide +kernel
theorem yc29 : every (columnOK true (flip 29) yv4 ws angular29) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc29_0 yc29_12 rfl rfl) yc29_24 rfl rfl) yc29_36 rfl rfl) yc29_48 rfl rfl) yc29_60 rfl rfl)
theorem yl29 : link 258 true (flip 29) (read b4) yv4 ws angular29 = true :=
  linkFull yt4 yc29 (by decide +kernel)
theorem mid29 : intermediateOK angular29 = true := by decide +kernel
