import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a11 : Data := yReal 11
def b11 : Data := yImag 11
theorem yr11_0 : block (angChecks 11 a11 b11) 0 34 = true := by decide +kernel
theorem yr11_34 : block (angChecks 11 a11 b11) 34 34 = true := by decide +kernel
theorem yr11_68 : block (angChecks 11 a11 b11) 68 34 = true := by decide +kernel
theorem yr11_102 : block (angChecks 11 a11 b11) 102 34 = true := by decide +kernel
theorem yr11_136 : block (angChecks 11 a11 b11) 136 34 = true := by decide +kernel
theorem yr11_170 : block (angChecks 11 a11 b11) 170 34 = true := by decide +kernel
theorem yr11_204 : block (angChecks 11 a11 b11) 204 34 = true := by decide +kernel
theorem yr11_238 : block (angChecks 11 a11 b11) 238 20 = true := by decide +kernel
theorem yr11 : angularOK (ycell 11) (read a11) (read b11) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr11_0 yr11_34 rfl rfl) yr11_68 rfl rfl) yr11_102 rfl rfl) yr11_136 rfl rfl) yr11_170 rfl rfl) yr11_204 rfl rfl) yr11_238 rfl rfl) (by decide +kernel)

def yv11 : PackedRows := yPacked 11
theorem yt11_0 : block (taylorOK (read b11) yv11) 0 65 = true := by decide +kernel
theorem yt11_65 : block (taylorOK (read b11) yv11) 65 65 = true := by decide +kernel
theorem yt11_130 : block (taylorOK (read b11) yv11) 130 65 = true := by decide +kernel
theorem yt11_195 : block (taylorOK (read b11) yv11) 195 63 = true := by decide +kernel
theorem yt11 : every (taylorOK (read b11) yv11) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt11_0 yt11_65 rfl rfl) yt11_130 rfl rfl) yt11_195 rfl rfl)
theorem yc11_0 : block (columnOK true (flip 11) yv11 ws angular11) 0 12 = true := by decide +kernel
theorem yc11_12 : block (columnOK true (flip 11) yv11 ws angular11) 12 12 = true := by decide +kernel
theorem yc11_24 : block (columnOK true (flip 11) yv11 ws angular11) 24 12 = true := by decide +kernel
theorem yc11_36 : block (columnOK true (flip 11) yv11 ws angular11) 36 12 = true := by decide +kernel
theorem yc11_48 : block (columnOK true (flip 11) yv11 ws angular11) 48 12 = true := by decide +kernel
theorem yc11_60 : block (columnOK true (flip 11) yv11 ws angular11) 60 1 = true := by decide +kernel
theorem yc11 : every (columnOK true (flip 11) yv11 ws angular11) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc11_0 yc11_12 rfl rfl) yc11_24 rfl rfl) yc11_36 rfl rfl) yc11_48 rfl rfl) yc11_60 rfl rfl)
theorem yl11 : link 258 true (flip 11) (read b11) yv11 ws angular11 = true :=
  linkFull yt11 yc11 (by decide +kernel)
theorem mid11 : intermediateOK angular11 = true := by decide +kernel
theorem yc36_0 : block (columnOK true (flip 36) yv11 ws angular36) 0 12 = true := by decide +kernel
theorem yc36_12 : block (columnOK true (flip 36) yv11 ws angular36) 12 12 = true := by decide +kernel
theorem yc36_24 : block (columnOK true (flip 36) yv11 ws angular36) 24 12 = true := by decide +kernel
theorem yc36_36 : block (columnOK true (flip 36) yv11 ws angular36) 36 12 = true := by decide +kernel
theorem yc36_48 : block (columnOK true (flip 36) yv11 ws angular36) 48 12 = true := by decide +kernel
theorem yc36_60 : block (columnOK true (flip 36) yv11 ws angular36) 60 1 = true := by decide +kernel
theorem yc36 : every (columnOK true (flip 36) yv11 ws angular36) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc36_0 yc36_12 rfl rfl) yc36_24 rfl rfl) yc36_36 rfl rfl) yc36_48 rfl rfl) yc36_60 rfl rfl)
theorem yl36 : link 258 true (flip 36) (read b11) yv11 ws angular36 = true :=
  linkFull yt11 yc36 (by decide +kernel)
theorem mid36 : intermediateOK angular36 = true := by decide +kernel
