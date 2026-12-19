import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a8 : Data := yReal 8
def b8 : Data := yImag 8
theorem yr8_0 : block (angChecks 8 a8 b8) 0 34 = true := by decide +kernel
theorem yr8_34 : block (angChecks 8 a8 b8) 34 34 = true := by decide +kernel
theorem yr8_68 : block (angChecks 8 a8 b8) 68 34 = true := by decide +kernel
theorem yr8_102 : block (angChecks 8 a8 b8) 102 34 = true := by decide +kernel
theorem yr8_136 : block (angChecks 8 a8 b8) 136 34 = true := by decide +kernel
theorem yr8_170 : block (angChecks 8 a8 b8) 170 34 = true := by decide +kernel
theorem yr8_204 : block (angChecks 8 a8 b8) 204 34 = true := by decide +kernel
theorem yr8_238 : block (angChecks 8 a8 b8) 238 20 = true := by decide +kernel
theorem yr8 : angularOK (ycell 8) (read a8) (read b8) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr8_0 yr8_34 rfl rfl) yr8_68 rfl rfl) yr8_102 rfl rfl) yr8_136 rfl rfl) yr8_170 rfl rfl) yr8_204 rfl rfl) yr8_238 rfl rfl) (by decide +kernel)

def yv8 : PackedRows := yPacked 8
theorem yt8_0 : block (taylorOK (read b8) yv8) 0 65 = true := by decide +kernel
theorem yt8_65 : block (taylorOK (read b8) yv8) 65 65 = true := by decide +kernel
theorem yt8_130 : block (taylorOK (read b8) yv8) 130 65 = true := by decide +kernel
theorem yt8_195 : block (taylorOK (read b8) yv8) 195 63 = true := by decide +kernel
theorem yt8 : every (taylorOK (read b8) yv8) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt8_0 yt8_65 rfl rfl) yt8_130 rfl rfl) yt8_195 rfl rfl)
theorem yc8_0 : block (columnOK true (flip 8) yv8 ws angular8) 0 12 = true := by decide +kernel
theorem yc8_12 : block (columnOK true (flip 8) yv8 ws angular8) 12 12 = true := by decide +kernel
theorem yc8_24 : block (columnOK true (flip 8) yv8 ws angular8) 24 12 = true := by decide +kernel
theorem yc8_36 : block (columnOK true (flip 8) yv8 ws angular8) 36 12 = true := by decide +kernel
theorem yc8_48 : block (columnOK true (flip 8) yv8 ws angular8) 48 12 = true := by decide +kernel
theorem yc8_60 : block (columnOK true (flip 8) yv8 ws angular8) 60 1 = true := by decide +kernel
theorem yc8 : every (columnOK true (flip 8) yv8 ws angular8) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc8_0 yc8_12 rfl rfl) yc8_24 rfl rfl) yc8_36 rfl rfl) yc8_48 rfl rfl) yc8_60 rfl rfl)
theorem yl8 : link 258 true (flip 8) (read b8) yv8 ws angular8 = true :=
  linkFull yt8 yc8 (by decide +kernel)
theorem mid8 : intermediateOK angular8 = true := by decide +kernel
theorem yc33_0 : block (columnOK true (flip 33) yv8 ws angular33) 0 12 = true := by decide +kernel
theorem yc33_12 : block (columnOK true (flip 33) yv8 ws angular33) 12 12 = true := by decide +kernel
theorem yc33_24 : block (columnOK true (flip 33) yv8 ws angular33) 24 12 = true := by decide +kernel
theorem yc33_36 : block (columnOK true (flip 33) yv8 ws angular33) 36 12 = true := by decide +kernel
theorem yc33_48 : block (columnOK true (flip 33) yv8 ws angular33) 48 12 = true := by decide +kernel
theorem yc33_60 : block (columnOK true (flip 33) yv8 ws angular33) 60 1 = true := by decide +kernel
theorem yc33 : every (columnOK true (flip 33) yv8 ws angular33) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc33_0 yc33_12 rfl rfl) yc33_24 rfl rfl) yc33_36 rfl rfl) yc33_48 rfl rfl) yc33_60 rfl rfl)
theorem yl33 : link 258 true (flip 33) (read b8) yv8 ws angular33 = true :=
  linkFull yt8 yc33 (by decide +kernel)
theorem mid33 : intermediateOK angular33 = true := by decide +kernel
