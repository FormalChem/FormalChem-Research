import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a18 : Data := yReal 18
def b18 : Data := yImag 18
theorem yr18_0 : block (angChecks 18 a18 b18) 0 34 = true := by decide +kernel
theorem yr18_34 : block (angChecks 18 a18 b18) 34 34 = true := by decide +kernel
theorem yr18_68 : block (angChecks 18 a18 b18) 68 34 = true := by decide +kernel
theorem yr18_102 : block (angChecks 18 a18 b18) 102 34 = true := by decide +kernel
theorem yr18_136 : block (angChecks 18 a18 b18) 136 34 = true := by decide +kernel
theorem yr18_170 : block (angChecks 18 a18 b18) 170 34 = true := by decide +kernel
theorem yr18_204 : block (angChecks 18 a18 b18) 204 34 = true := by decide +kernel
theorem yr18_238 : block (angChecks 18 a18 b18) 238 20 = true := by decide +kernel
theorem yr18 : angularOK (ycell 18) (read a18) (read b18) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr18_0 yr18_34 rfl rfl) yr18_68 rfl rfl) yr18_102 rfl rfl) yr18_136 rfl rfl) yr18_170 rfl rfl) yr18_204 rfl rfl) yr18_238 rfl rfl) (by decide +kernel)

def yv18 : PackedRows := yPacked 18
theorem yt18_0 : block (taylorOK (read b18) yv18) 0 65 = true := by decide +kernel
theorem yt18_65 : block (taylorOK (read b18) yv18) 65 65 = true := by decide +kernel
theorem yt18_130 : block (taylorOK (read b18) yv18) 130 65 = true := by decide +kernel
theorem yt18_195 : block (taylorOK (read b18) yv18) 195 63 = true := by decide +kernel
theorem yt18 : every (taylorOK (read b18) yv18) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt18_0 yt18_65 rfl rfl) yt18_130 rfl rfl) yt18_195 rfl rfl)
theorem yc18_0 : block (columnOK true (flip 18) yv18 ws angular18) 0 12 = true := by decide +kernel
theorem yc18_12 : block (columnOK true (flip 18) yv18 ws angular18) 12 12 = true := by decide +kernel
theorem yc18_24 : block (columnOK true (flip 18) yv18 ws angular18) 24 12 = true := by decide +kernel
theorem yc18_36 : block (columnOK true (flip 18) yv18 ws angular18) 36 12 = true := by decide +kernel
theorem yc18_48 : block (columnOK true (flip 18) yv18 ws angular18) 48 12 = true := by decide +kernel
theorem yc18_60 : block (columnOK true (flip 18) yv18 ws angular18) 60 1 = true := by decide +kernel
theorem yc18 : every (columnOK true (flip 18) yv18 ws angular18) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc18_0 yc18_12 rfl rfl) yc18_24 rfl rfl) yc18_36 rfl rfl) yc18_48 rfl rfl) yc18_60 rfl rfl)
theorem yl18 : link 258 true (flip 18) (read b18) yv18 ws angular18 = true :=
  linkFull yt18 yc18 (by decide +kernel)
theorem mid18 : intermediateOK angular18 = true := by decide +kernel
theorem yc43_0 : block (columnOK true (flip 43) yv18 ws angular43) 0 12 = true := by decide +kernel
theorem yc43_12 : block (columnOK true (flip 43) yv18 ws angular43) 12 12 = true := by decide +kernel
theorem yc43_24 : block (columnOK true (flip 43) yv18 ws angular43) 24 12 = true := by decide +kernel
theorem yc43_36 : block (columnOK true (flip 43) yv18 ws angular43) 36 12 = true := by decide +kernel
theorem yc43_48 : block (columnOK true (flip 43) yv18 ws angular43) 48 12 = true := by decide +kernel
theorem yc43_60 : block (columnOK true (flip 43) yv18 ws angular43) 60 1 = true := by decide +kernel
theorem yc43 : every (columnOK true (flip 43) yv18 ws angular43) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc43_0 yc43_12 rfl rfl) yc43_24 rfl rfl) yc43_36 rfl rfl) yc43_48 rfl rfl) yc43_60 rfl rfl)
theorem yl43 : link 258 true (flip 43) (read b18) yv18 ws angular43 = true :=
  linkFull yt18 yc43 (by decide +kernel)
theorem mid43 : intermediateOK angular43 = true := by decide +kernel
