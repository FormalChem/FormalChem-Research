import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a3 : Data := yReal 3
def b3 : Data := yImag 3
theorem yr3_0 : block (angChecks 3 a3 b3) 0 34 = true := by decide +kernel
theorem yr3_34 : block (angChecks 3 a3 b3) 34 34 = true := by decide +kernel
theorem yr3_68 : block (angChecks 3 a3 b3) 68 34 = true := by decide +kernel
theorem yr3_102 : block (angChecks 3 a3 b3) 102 34 = true := by decide +kernel
theorem yr3_136 : block (angChecks 3 a3 b3) 136 34 = true := by decide +kernel
theorem yr3_170 : block (angChecks 3 a3 b3) 170 34 = true := by decide +kernel
theorem yr3_204 : block (angChecks 3 a3 b3) 204 34 = true := by decide +kernel
theorem yr3_238 : block (angChecks 3 a3 b3) 238 20 = true := by decide +kernel
theorem yr3 : angularOK (ycell 3) (read a3) (read b3) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr3_0 yr3_34 rfl rfl) yr3_68 rfl rfl) yr3_102 rfl rfl) yr3_136 rfl rfl) yr3_170 rfl rfl) yr3_204 rfl rfl) yr3_238 rfl rfl) (by decide +kernel)

def yv3 : PackedRows := yPacked 3
theorem yt3_0 : block (taylorOK (read b3) yv3) 0 65 = true := by decide +kernel
theorem yt3_65 : block (taylorOK (read b3) yv3) 65 65 = true := by decide +kernel
theorem yt3_130 : block (taylorOK (read b3) yv3) 130 65 = true := by decide +kernel
theorem yt3_195 : block (taylorOK (read b3) yv3) 195 63 = true := by decide +kernel
theorem yt3 : every (taylorOK (read b3) yv3) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt3_0 yt3_65 rfl rfl) yt3_130 rfl rfl) yt3_195 rfl rfl)
theorem yc3_0 : block (columnOK true (flip 3) yv3 ws angular3) 0 12 = true := by decide +kernel
theorem yc3_12 : block (columnOK true (flip 3) yv3 ws angular3) 12 12 = true := by decide +kernel
theorem yc3_24 : block (columnOK true (flip 3) yv3 ws angular3) 24 12 = true := by decide +kernel
theorem yc3_36 : block (columnOK true (flip 3) yv3 ws angular3) 36 12 = true := by decide +kernel
theorem yc3_48 : block (columnOK true (flip 3) yv3 ws angular3) 48 12 = true := by decide +kernel
theorem yc3_60 : block (columnOK true (flip 3) yv3 ws angular3) 60 1 = true := by decide +kernel
theorem yc3 : every (columnOK true (flip 3) yv3 ws angular3) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc3_0 yc3_12 rfl rfl) yc3_24 rfl rfl) yc3_36 rfl rfl) yc3_48 rfl rfl) yc3_60 rfl rfl)
theorem yl3 : link 258 true (flip 3) (read b3) yv3 ws angular3 = true :=
  linkFull yt3 yc3 (by decide +kernel)
theorem mid3 : intermediateOK angular3 = true := by decide +kernel
theorem yc28_0 : block (columnOK true (flip 28) yv3 ws angular28) 0 12 = true := by decide +kernel
theorem yc28_12 : block (columnOK true (flip 28) yv3 ws angular28) 12 12 = true := by decide +kernel
theorem yc28_24 : block (columnOK true (flip 28) yv3 ws angular28) 24 12 = true := by decide +kernel
theorem yc28_36 : block (columnOK true (flip 28) yv3 ws angular28) 36 12 = true := by decide +kernel
theorem yc28_48 : block (columnOK true (flip 28) yv3 ws angular28) 48 12 = true := by decide +kernel
theorem yc28_60 : block (columnOK true (flip 28) yv3 ws angular28) 60 1 = true := by decide +kernel
theorem yc28 : every (columnOK true (flip 28) yv3 ws angular28) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc28_0 yc28_12 rfl rfl) yc28_24 rfl rfl) yc28_36 rfl rfl) yc28_48 rfl rfl) yc28_60 rfl rfl)
theorem yl28 : link 258 true (flip 28) (read b3) yv3 ws angular28 = true :=
  linkFull yt3 yc28 (by decide +kernel)
theorem mid28 : intermediateOK angular28 = true := by decide +kernel
