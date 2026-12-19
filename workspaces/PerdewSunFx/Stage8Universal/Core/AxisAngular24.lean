import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a24 : Data := yReal 24
def b24 : Data := yImag 24
theorem yr24_0 : block (angChecks 24 a24 b24) 0 34 = true := by decide +kernel
theorem yr24_34 : block (angChecks 24 a24 b24) 34 34 = true := by decide +kernel
theorem yr24_68 : block (angChecks 24 a24 b24) 68 34 = true := by decide +kernel
theorem yr24_102 : block (angChecks 24 a24 b24) 102 34 = true := by decide +kernel
theorem yr24_136 : block (angChecks 24 a24 b24) 136 34 = true := by decide +kernel
theorem yr24_170 : block (angChecks 24 a24 b24) 170 34 = true := by decide +kernel
theorem yr24_204 : block (angChecks 24 a24 b24) 204 34 = true := by decide +kernel
theorem yr24_238 : block (angChecks 24 a24 b24) 238 20 = true := by decide +kernel
theorem yr24 : angularOK (ycell 24) (read a24) (read b24) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr24_0 yr24_34 rfl rfl) yr24_68 rfl rfl) yr24_102 rfl rfl) yr24_136 rfl rfl) yr24_170 rfl rfl) yr24_204 rfl rfl) yr24_238 rfl rfl) (by decide +kernel)

def yv24 : PackedRows := yPacked 24
theorem yt24_0 : block (taylorOK (read b24) yv24) 0 65 = true := by decide +kernel
theorem yt24_65 : block (taylorOK (read b24) yv24) 65 65 = true := by decide +kernel
theorem yt24_130 : block (taylorOK (read b24) yv24) 130 65 = true := by decide +kernel
theorem yt24_195 : block (taylorOK (read b24) yv24) 195 63 = true := by decide +kernel
theorem yt24 : every (taylorOK (read b24) yv24) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt24_0 yt24_65 rfl rfl) yt24_130 rfl rfl) yt24_195 rfl rfl)
theorem yc24_0 : block (columnOK true (flip 24) yv24 ws angular24) 0 12 = true := by decide +kernel
theorem yc24_12 : block (columnOK true (flip 24) yv24 ws angular24) 12 12 = true := by decide +kernel
theorem yc24_24 : block (columnOK true (flip 24) yv24 ws angular24) 24 12 = true := by decide +kernel
theorem yc24_36 : block (columnOK true (flip 24) yv24 ws angular24) 36 12 = true := by decide +kernel
theorem yc24_48 : block (columnOK true (flip 24) yv24 ws angular24) 48 12 = true := by decide +kernel
theorem yc24_60 : block (columnOK true (flip 24) yv24 ws angular24) 60 1 = true := by decide +kernel
theorem yc24 : every (columnOK true (flip 24) yv24 ws angular24) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc24_0 yc24_12 rfl rfl) yc24_24 rfl rfl) yc24_36 rfl rfl) yc24_48 rfl rfl) yc24_60 rfl rfl)
theorem yl24 : link 258 true (flip 24) (read b24) yv24 ws angular24 = true :=
  linkFull yt24 yc24 (by decide +kernel)
theorem mid24 : intermediateOK angular24 = true := by decide +kernel
theorem yc49_0 : block (columnOK true (flip 49) yv24 ws angular49) 0 12 = true := by decide +kernel
theorem yc49_12 : block (columnOK true (flip 49) yv24 ws angular49) 12 12 = true := by decide +kernel
theorem yc49_24 : block (columnOK true (flip 49) yv24 ws angular49) 24 12 = true := by decide +kernel
theorem yc49_36 : block (columnOK true (flip 49) yv24 ws angular49) 36 12 = true := by decide +kernel
theorem yc49_48 : block (columnOK true (flip 49) yv24 ws angular49) 48 12 = true := by decide +kernel
theorem yc49_60 : block (columnOK true (flip 49) yv24 ws angular49) 60 1 = true := by decide +kernel
theorem yc49 : every (columnOK true (flip 49) yv24 ws angular49) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc49_0 yc49_12 rfl rfl) yc49_24 rfl rfl) yc49_36 rfl rfl) yc49_48 rfl rfl) yc49_60 rfl rfl)
theorem yl49 : link 258 true (flip 49) (read b24) yv24 ws angular49 = true :=
  linkFull yt24 yc49 (by decide +kernel)
theorem mid49 : intermediateOK angular49 = true := by decide +kernel
