import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a21 : Data := yReal 21
def b21 : Data := yImag 21
theorem yr21_0 : block (angChecks 21 a21 b21) 0 34 = true := by decide +kernel
theorem yr21_34 : block (angChecks 21 a21 b21) 34 34 = true := by decide +kernel
theorem yr21_68 : block (angChecks 21 a21 b21) 68 34 = true := by decide +kernel
theorem yr21_102 : block (angChecks 21 a21 b21) 102 34 = true := by decide +kernel
theorem yr21_136 : block (angChecks 21 a21 b21) 136 34 = true := by decide +kernel
theorem yr21_170 : block (angChecks 21 a21 b21) 170 34 = true := by decide +kernel
theorem yr21_204 : block (angChecks 21 a21 b21) 204 34 = true := by decide +kernel
theorem yr21_238 : block (angChecks 21 a21 b21) 238 20 = true := by decide +kernel
theorem yr21 : angularOK (ycell 21) (read a21) (read b21) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr21_0 yr21_34 rfl rfl) yr21_68 rfl rfl) yr21_102 rfl rfl) yr21_136 rfl rfl) yr21_170 rfl rfl) yr21_204 rfl rfl) yr21_238 rfl rfl) (by decide +kernel)

def yv21 : PackedRows := yPacked 21
theorem yt21_0 : block (taylorOK (read b21) yv21) 0 65 = true := by decide +kernel
theorem yt21_65 : block (taylorOK (read b21) yv21) 65 65 = true := by decide +kernel
theorem yt21_130 : block (taylorOK (read b21) yv21) 130 65 = true := by decide +kernel
theorem yt21_195 : block (taylorOK (read b21) yv21) 195 63 = true := by decide +kernel
theorem yt21 : every (taylorOK (read b21) yv21) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt21_0 yt21_65 rfl rfl) yt21_130 rfl rfl) yt21_195 rfl rfl)
theorem yc21_0 : block (columnOK true (flip 21) yv21 ws angular21) 0 12 = true := by decide +kernel
theorem yc21_12 : block (columnOK true (flip 21) yv21 ws angular21) 12 12 = true := by decide +kernel
theorem yc21_24 : block (columnOK true (flip 21) yv21 ws angular21) 24 12 = true := by decide +kernel
theorem yc21_36 : block (columnOK true (flip 21) yv21 ws angular21) 36 12 = true := by decide +kernel
theorem yc21_48 : block (columnOK true (flip 21) yv21 ws angular21) 48 12 = true := by decide +kernel
theorem yc21_60 : block (columnOK true (flip 21) yv21 ws angular21) 60 1 = true := by decide +kernel
theorem yc21 : every (columnOK true (flip 21) yv21 ws angular21) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc21_0 yc21_12 rfl rfl) yc21_24 rfl rfl) yc21_36 rfl rfl) yc21_48 rfl rfl) yc21_60 rfl rfl)
theorem yl21 : link 258 true (flip 21) (read b21) yv21 ws angular21 = true :=
  linkFull yt21 yc21 (by decide +kernel)
theorem mid21 : intermediateOK angular21 = true := by decide +kernel
theorem yc46_0 : block (columnOK true (flip 46) yv21 ws angular46) 0 12 = true := by decide +kernel
theorem yc46_12 : block (columnOK true (flip 46) yv21 ws angular46) 12 12 = true := by decide +kernel
theorem yc46_24 : block (columnOK true (flip 46) yv21 ws angular46) 24 12 = true := by decide +kernel
theorem yc46_36 : block (columnOK true (flip 46) yv21 ws angular46) 36 12 = true := by decide +kernel
theorem yc46_48 : block (columnOK true (flip 46) yv21 ws angular46) 48 12 = true := by decide +kernel
theorem yc46_60 : block (columnOK true (flip 46) yv21 ws angular46) 60 1 = true := by decide +kernel
theorem yc46 : every (columnOK true (flip 46) yv21 ws angular46) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc46_0 yc46_12 rfl rfl) yc46_24 rfl rfl) yc46_36 rfl rfl) yc46_48 rfl rfl) yc46_60 rfl rfl)
theorem yl46 : link 258 true (flip 46) (read b21) yv21 ws angular46 = true :=
  linkFull yt21 yc46 (by decide +kernel)
theorem mid46 : intermediateOK angular46 = true := by decide +kernel
