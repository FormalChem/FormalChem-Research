import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a1 : Data := yReal 1
def b1 : Data := yImag 1
theorem yr1_0 : block (angChecks 1 a1 b1) 0 34 = true := by decide +kernel
theorem yr1_34 : block (angChecks 1 a1 b1) 34 34 = true := by decide +kernel
theorem yr1_68 : block (angChecks 1 a1 b1) 68 34 = true := by decide +kernel
theorem yr1_102 : block (angChecks 1 a1 b1) 102 34 = true := by decide +kernel
theorem yr1_136 : block (angChecks 1 a1 b1) 136 34 = true := by decide +kernel
theorem yr1_170 : block (angChecks 1 a1 b1) 170 34 = true := by decide +kernel
theorem yr1_204 : block (angChecks 1 a1 b1) 204 34 = true := by decide +kernel
theorem yr1_238 : block (angChecks 1 a1 b1) 238 20 = true := by decide +kernel
theorem yr1 : angularOK (ycell 1) (read a1) (read b1) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr1_0 yr1_34 rfl rfl) yr1_68 rfl rfl) yr1_102 rfl rfl) yr1_136 rfl rfl) yr1_170 rfl rfl) yr1_204 rfl rfl) yr1_238 rfl rfl) (by decide +kernel)

def yv1 : PackedRows := yPacked 1
theorem yt1_0 : block (taylorOK (read b1) yv1) 0 65 = true := by decide +kernel
theorem yt1_65 : block (taylorOK (read b1) yv1) 65 65 = true := by decide +kernel
theorem yt1_130 : block (taylorOK (read b1) yv1) 130 65 = true := by decide +kernel
theorem yt1_195 : block (taylorOK (read b1) yv1) 195 63 = true := by decide +kernel
theorem yt1 : every (taylorOK (read b1) yv1) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt1_0 yt1_65 rfl rfl) yt1_130 rfl rfl) yt1_195 rfl rfl)
theorem yc1_0 : block (columnOK true (flip 1) yv1 ws angular1) 0 12 = true := by decide +kernel
theorem yc1_12 : block (columnOK true (flip 1) yv1 ws angular1) 12 12 = true := by decide +kernel
theorem yc1_24 : block (columnOK true (flip 1) yv1 ws angular1) 24 12 = true := by decide +kernel
theorem yc1_36 : block (columnOK true (flip 1) yv1 ws angular1) 36 12 = true := by decide +kernel
theorem yc1_48 : block (columnOK true (flip 1) yv1 ws angular1) 48 12 = true := by decide +kernel
theorem yc1_60 : block (columnOK true (flip 1) yv1 ws angular1) 60 1 = true := by decide +kernel
theorem yc1 : every (columnOK true (flip 1) yv1 ws angular1) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc1_0 yc1_12 rfl rfl) yc1_24 rfl rfl) yc1_36 rfl rfl) yc1_48 rfl rfl) yc1_60 rfl rfl)
theorem yl1 : link 258 true (flip 1) (read b1) yv1 ws angular1 = true :=
  linkFull yt1 yc1 (by decide +kernel)
theorem mid1 : intermediateOK angular1 = true := by decide +kernel
theorem yc26_0 : block (columnOK true (flip 26) yv1 ws angular26) 0 12 = true := by decide +kernel
theorem yc26_12 : block (columnOK true (flip 26) yv1 ws angular26) 12 12 = true := by decide +kernel
theorem yc26_24 : block (columnOK true (flip 26) yv1 ws angular26) 24 12 = true := by decide +kernel
theorem yc26_36 : block (columnOK true (flip 26) yv1 ws angular26) 36 12 = true := by decide +kernel
theorem yc26_48 : block (columnOK true (flip 26) yv1 ws angular26) 48 12 = true := by decide +kernel
theorem yc26_60 : block (columnOK true (flip 26) yv1 ws angular26) 60 1 = true := by decide +kernel
theorem yc26 : every (columnOK true (flip 26) yv1 ws angular26) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc26_0 yc26_12 rfl rfl) yc26_24 rfl rfl) yc26_36 rfl rfl) yc26_48 rfl rfl) yc26_60 rfl rfl)
theorem yl26 : link 258 true (flip 26) (read b1) yv1 ws angular26 = true :=
  linkFull yt1 yc26 (by decide +kernel)
theorem mid26 : intermediateOK angular26 = true := by decide +kernel
