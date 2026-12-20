import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a7 : Data := yReal 7
def b7 : Data := yImag 7
theorem yr7_0 : block (angChecks 7 a7 b7) 0 34 = true := by decide +kernel
theorem yr7_34 : block (angChecks 7 a7 b7) 34 34 = true := by decide +kernel
theorem yr7_68 : block (angChecks 7 a7 b7) 68 34 = true := by decide +kernel
theorem yr7_102 : block (angChecks 7 a7 b7) 102 34 = true := by decide +kernel
theorem yr7_136 : block (angChecks 7 a7 b7) 136 34 = true := by decide +kernel
theorem yr7_170 : block (angChecks 7 a7 b7) 170 34 = true := by decide +kernel
theorem yr7_204 : block (angChecks 7 a7 b7) 204 34 = true := by decide +kernel
theorem yr7_238 : block (angChecks 7 a7 b7) 238 20 = true := by decide +kernel
theorem yr7 : angularOK (ycell 7) (read a7) (read b7) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr7_0 yr7_34 rfl rfl) yr7_68 rfl rfl) yr7_102 rfl rfl) yr7_136 rfl rfl) yr7_170 rfl rfl) yr7_204 rfl rfl) yr7_238 rfl rfl) (by decide +kernel)

def yv7 : PackedRows := yPacked 7
theorem yt7_0 : block (taylorOK (read b7) yv7) 0 65 = true := by decide +kernel
theorem yt7_65 : block (taylorOK (read b7) yv7) 65 65 = true := by decide +kernel
theorem yt7_130 : block (taylorOK (read b7) yv7) 130 65 = true := by decide +kernel
theorem yt7_195 : block (taylorOK (read b7) yv7) 195 63 = true := by decide +kernel
theorem yt7 : every (taylorOK (read b7) yv7) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt7_0 yt7_65 rfl rfl) yt7_130 rfl rfl) yt7_195 rfl rfl)
theorem yc7_0 : block (columnOK true (flip 7) yv7 ws angular7) 0 12 = true := by decide +kernel
theorem yc7_12 : block (columnOK true (flip 7) yv7 ws angular7) 12 12 = true := by decide +kernel
theorem yc7_24 : block (columnOK true (flip 7) yv7 ws angular7) 24 12 = true := by decide +kernel
theorem yc7_36 : block (columnOK true (flip 7) yv7 ws angular7) 36 12 = true := by decide +kernel
theorem yc7_48 : block (columnOK true (flip 7) yv7 ws angular7) 48 12 = true := by decide +kernel
theorem yc7_60 : block (columnOK true (flip 7) yv7 ws angular7) 60 1 = true := by decide +kernel
theorem yc7 : every (columnOK true (flip 7) yv7 ws angular7) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc7_0 yc7_12 rfl rfl) yc7_24 rfl rfl) yc7_36 rfl rfl) yc7_48 rfl rfl) yc7_60 rfl rfl)
theorem yl7 : link 258 true (flip 7) (read b7) yv7 ws angular7 = true :=
  linkFull yt7 yc7 (by decide +kernel)
theorem mid7 : intermediateOK angular7 = true := by decide +kernel
theorem yc32_0 : block (columnOK true (flip 32) yv7 ws angular32) 0 12 = true := by decide +kernel
theorem yc32_12 : block (columnOK true (flip 32) yv7 ws angular32) 12 12 = true := by decide +kernel
theorem yc32_24 : block (columnOK true (flip 32) yv7 ws angular32) 24 12 = true := by decide +kernel
theorem yc32_36 : block (columnOK true (flip 32) yv7 ws angular32) 36 12 = true := by decide +kernel
theorem yc32_48 : block (columnOK true (flip 32) yv7 ws angular32) 48 12 = true := by decide +kernel
theorem yc32_60 : block (columnOK true (flip 32) yv7 ws angular32) 60 1 = true := by decide +kernel
theorem yc32 : every (columnOK true (flip 32) yv7 ws angular32) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc32_0 yc32_12 rfl rfl) yc32_24 rfl rfl) yc32_36 rfl rfl) yc32_48 rfl rfl) yc32_60 rfl rfl)
theorem yl32 : link 258 true (flip 32) (read b7) yv7 ws angular32 = true :=
  linkFull yt7 yc32 (by decide +kernel)
theorem mid32 : intermediateOK angular32 = true := by decide +kernel
