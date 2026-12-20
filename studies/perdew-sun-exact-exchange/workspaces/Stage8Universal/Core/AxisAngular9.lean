import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a9 : Data := yReal 9
def b9 : Data := yImag 9
theorem yr9_0 : block (angChecks 9 a9 b9) 0 34 = true := by decide +kernel
theorem yr9_34 : block (angChecks 9 a9 b9) 34 34 = true := by decide +kernel
theorem yr9_68 : block (angChecks 9 a9 b9) 68 34 = true := by decide +kernel
theorem yr9_102 : block (angChecks 9 a9 b9) 102 34 = true := by decide +kernel
theorem yr9_136 : block (angChecks 9 a9 b9) 136 34 = true := by decide +kernel
theorem yr9_170 : block (angChecks 9 a9 b9) 170 34 = true := by decide +kernel
theorem yr9_204 : block (angChecks 9 a9 b9) 204 34 = true := by decide +kernel
theorem yr9_238 : block (angChecks 9 a9 b9) 238 20 = true := by decide +kernel
theorem yr9 : angularOK (ycell 9) (read a9) (read b9) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr9_0 yr9_34 rfl rfl) yr9_68 rfl rfl) yr9_102 rfl rfl) yr9_136 rfl rfl) yr9_170 rfl rfl) yr9_204 rfl rfl) yr9_238 rfl rfl) (by decide +kernel)

def yv9 : PackedRows := yPacked 9
theorem yt9_0 : block (taylorOK (read b9) yv9) 0 65 = true := by decide +kernel
theorem yt9_65 : block (taylorOK (read b9) yv9) 65 65 = true := by decide +kernel
theorem yt9_130 : block (taylorOK (read b9) yv9) 130 65 = true := by decide +kernel
theorem yt9_195 : block (taylorOK (read b9) yv9) 195 63 = true := by decide +kernel
theorem yt9 : every (taylorOK (read b9) yv9) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt9_0 yt9_65 rfl rfl) yt9_130 rfl rfl) yt9_195 rfl rfl)
theorem yc9_0 : block (columnOK true (flip 9) yv9 ws angular9) 0 12 = true := by decide +kernel
theorem yc9_12 : block (columnOK true (flip 9) yv9 ws angular9) 12 12 = true := by decide +kernel
theorem yc9_24 : block (columnOK true (flip 9) yv9 ws angular9) 24 12 = true := by decide +kernel
theorem yc9_36 : block (columnOK true (flip 9) yv9 ws angular9) 36 12 = true := by decide +kernel
theorem yc9_48 : block (columnOK true (flip 9) yv9 ws angular9) 48 12 = true := by decide +kernel
theorem yc9_60 : block (columnOK true (flip 9) yv9 ws angular9) 60 1 = true := by decide +kernel
theorem yc9 : every (columnOK true (flip 9) yv9 ws angular9) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc9_0 yc9_12 rfl rfl) yc9_24 rfl rfl) yc9_36 rfl rfl) yc9_48 rfl rfl) yc9_60 rfl rfl)
theorem yl9 : link 258 true (flip 9) (read b9) yv9 ws angular9 = true :=
  linkFull yt9 yc9 (by decide +kernel)
theorem mid9 : intermediateOK angular9 = true := by decide +kernel
theorem yc34_0 : block (columnOK true (flip 34) yv9 ws angular34) 0 12 = true := by decide +kernel
theorem yc34_12 : block (columnOK true (flip 34) yv9 ws angular34) 12 12 = true := by decide +kernel
theorem yc34_24 : block (columnOK true (flip 34) yv9 ws angular34) 24 12 = true := by decide +kernel
theorem yc34_36 : block (columnOK true (flip 34) yv9 ws angular34) 36 12 = true := by decide +kernel
theorem yc34_48 : block (columnOK true (flip 34) yv9 ws angular34) 48 12 = true := by decide +kernel
theorem yc34_60 : block (columnOK true (flip 34) yv9 ws angular34) 60 1 = true := by decide +kernel
theorem yc34 : every (columnOK true (flip 34) yv9 ws angular34) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc34_0 yc34_12 rfl rfl) yc34_24 rfl rfl) yc34_36 rfl rfl) yc34_48 rfl rfl) yc34_60 rfl rfl)
theorem yl34 : link 258 true (flip 34) (read b9) yv9 ws angular34 = true :=
  linkFull yt9 yc34 (by decide +kernel)
theorem mid34 : intermediateOK angular34 = true := by decide +kernel
