import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a22 : Data := yReal 22
def b22 : Data := yImag 22
theorem yr22_0 : block (angChecks 22 a22 b22) 0 34 = true := by decide +kernel
theorem yr22_34 : block (angChecks 22 a22 b22) 34 34 = true := by decide +kernel
theorem yr22_68 : block (angChecks 22 a22 b22) 68 34 = true := by decide +kernel
theorem yr22_102 : block (angChecks 22 a22 b22) 102 34 = true := by decide +kernel
theorem yr22_136 : block (angChecks 22 a22 b22) 136 34 = true := by decide +kernel
theorem yr22_170 : block (angChecks 22 a22 b22) 170 34 = true := by decide +kernel
theorem yr22_204 : block (angChecks 22 a22 b22) 204 34 = true := by decide +kernel
theorem yr22_238 : block (angChecks 22 a22 b22) 238 20 = true := by decide +kernel
theorem yr22 : angularOK (ycell 22) (read a22) (read b22) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr22_0 yr22_34 rfl rfl) yr22_68 rfl rfl) yr22_102 rfl rfl) yr22_136 rfl rfl) yr22_170 rfl rfl) yr22_204 rfl rfl) yr22_238 rfl rfl) (by decide +kernel)

def yv22 : PackedRows := yPacked 22
theorem yt22_0 : block (taylorOK (read b22) yv22) 0 65 = true := by decide +kernel
theorem yt22_65 : block (taylorOK (read b22) yv22) 65 65 = true := by decide +kernel
theorem yt22_130 : block (taylorOK (read b22) yv22) 130 65 = true := by decide +kernel
theorem yt22_195 : block (taylorOK (read b22) yv22) 195 63 = true := by decide +kernel
theorem yt22 : every (taylorOK (read b22) yv22) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt22_0 yt22_65 rfl rfl) yt22_130 rfl rfl) yt22_195 rfl rfl)
theorem yc22_0 : block (columnOK true (flip 22) yv22 ws angular22) 0 12 = true := by decide +kernel
theorem yc22_12 : block (columnOK true (flip 22) yv22 ws angular22) 12 12 = true := by decide +kernel
theorem yc22_24 : block (columnOK true (flip 22) yv22 ws angular22) 24 12 = true := by decide +kernel
theorem yc22_36 : block (columnOK true (flip 22) yv22 ws angular22) 36 12 = true := by decide +kernel
theorem yc22_48 : block (columnOK true (flip 22) yv22 ws angular22) 48 12 = true := by decide +kernel
theorem yc22_60 : block (columnOK true (flip 22) yv22 ws angular22) 60 1 = true := by decide +kernel
theorem yc22 : every (columnOK true (flip 22) yv22 ws angular22) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc22_0 yc22_12 rfl rfl) yc22_24 rfl rfl) yc22_36 rfl rfl) yc22_48 rfl rfl) yc22_60 rfl rfl)
theorem yl22 : link 258 true (flip 22) (read b22) yv22 ws angular22 = true :=
  linkFull yt22 yc22 (by decide +kernel)
theorem mid22 : intermediateOK angular22 = true := by decide +kernel
theorem yc47_0 : block (columnOK true (flip 47) yv22 ws angular47) 0 12 = true := by decide +kernel
theorem yc47_12 : block (columnOK true (flip 47) yv22 ws angular47) 12 12 = true := by decide +kernel
theorem yc47_24 : block (columnOK true (flip 47) yv22 ws angular47) 24 12 = true := by decide +kernel
theorem yc47_36 : block (columnOK true (flip 47) yv22 ws angular47) 36 12 = true := by decide +kernel
theorem yc47_48 : block (columnOK true (flip 47) yv22 ws angular47) 48 12 = true := by decide +kernel
theorem yc47_60 : block (columnOK true (flip 47) yv22 ws angular47) 60 1 = true := by decide +kernel
theorem yc47 : every (columnOK true (flip 47) yv22 ws angular47) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc47_0 yc47_12 rfl rfl) yc47_24 rfl rfl) yc47_36 rfl rfl) yc47_48 rfl rfl) yc47_60 rfl rfl)
theorem yl47 : link 258 true (flip 47) (read b22) yv22 ws angular47 = true :=
  linkFull yt22 yc47 (by decide +kernel)
theorem mid47 : intermediateOK angular47 = true := by decide +kernel
