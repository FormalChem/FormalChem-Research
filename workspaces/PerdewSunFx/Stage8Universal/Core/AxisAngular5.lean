import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a5 : Data := yReal 5
def b5 : Data := yImag 5
theorem yr5_0 : block (angChecks 5 a5 b5) 0 34 = true := by decide +kernel
theorem yr5_34 : block (angChecks 5 a5 b5) 34 34 = true := by decide +kernel
theorem yr5_68 : block (angChecks 5 a5 b5) 68 34 = true := by decide +kernel
theorem yr5_102 : block (angChecks 5 a5 b5) 102 34 = true := by decide +kernel
theorem yr5_136 : block (angChecks 5 a5 b5) 136 34 = true := by decide +kernel
theorem yr5_170 : block (angChecks 5 a5 b5) 170 34 = true := by decide +kernel
theorem yr5_204 : block (angChecks 5 a5 b5) 204 34 = true := by decide +kernel
theorem yr5_238 : block (angChecks 5 a5 b5) 238 20 = true := by decide +kernel
theorem yr5 : angularOK (ycell 5) (read a5) (read b5) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr5_0 yr5_34 rfl rfl) yr5_68 rfl rfl) yr5_102 rfl rfl) yr5_136 rfl rfl) yr5_170 rfl rfl) yr5_204 rfl rfl) yr5_238 rfl rfl) (by decide +kernel)

def yv5 : PackedRows := yPacked 5
theorem yt5_0 : block (taylorOK (read b5) yv5) 0 65 = true := by decide +kernel
theorem yt5_65 : block (taylorOK (read b5) yv5) 65 65 = true := by decide +kernel
theorem yt5_130 : block (taylorOK (read b5) yv5) 130 65 = true := by decide +kernel
theorem yt5_195 : block (taylorOK (read b5) yv5) 195 63 = true := by decide +kernel
theorem yt5 : every (taylorOK (read b5) yv5) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt5_0 yt5_65 rfl rfl) yt5_130 rfl rfl) yt5_195 rfl rfl)
theorem yc5_0 : block (columnOK true (flip 5) yv5 ws angular5) 0 12 = true := by decide +kernel
theorem yc5_12 : block (columnOK true (flip 5) yv5 ws angular5) 12 12 = true := by decide +kernel
theorem yc5_24 : block (columnOK true (flip 5) yv5 ws angular5) 24 12 = true := by decide +kernel
theorem yc5_36 : block (columnOK true (flip 5) yv5 ws angular5) 36 12 = true := by decide +kernel
theorem yc5_48 : block (columnOK true (flip 5) yv5 ws angular5) 48 12 = true := by decide +kernel
theorem yc5_60 : block (columnOK true (flip 5) yv5 ws angular5) 60 1 = true := by decide +kernel
theorem yc5 : every (columnOK true (flip 5) yv5 ws angular5) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc5_0 yc5_12 rfl rfl) yc5_24 rfl rfl) yc5_36 rfl rfl) yc5_48 rfl rfl) yc5_60 rfl rfl)
theorem yl5 : link 258 true (flip 5) (read b5) yv5 ws angular5 = true :=
  linkFull yt5 yc5 (by decide +kernel)
theorem mid5 : intermediateOK angular5 = true := by decide +kernel
theorem yc30_0 : block (columnOK true (flip 30) yv5 ws angular30) 0 12 = true := by decide +kernel
theorem yc30_12 : block (columnOK true (flip 30) yv5 ws angular30) 12 12 = true := by decide +kernel
theorem yc30_24 : block (columnOK true (flip 30) yv5 ws angular30) 24 12 = true := by decide +kernel
theorem yc30_36 : block (columnOK true (flip 30) yv5 ws angular30) 36 12 = true := by decide +kernel
theorem yc30_48 : block (columnOK true (flip 30) yv5 ws angular30) 48 12 = true := by decide +kernel
theorem yc30_60 : block (columnOK true (flip 30) yv5 ws angular30) 60 1 = true := by decide +kernel
theorem yc30 : every (columnOK true (flip 30) yv5 ws angular30) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc30_0 yc30_12 rfl rfl) yc30_24 rfl rfl) yc30_36 rfl rfl) yc30_48 rfl rfl) yc30_60 rfl rfl)
theorem yl30 : link 258 true (flip 30) (read b5) yv5 ws angular30 = true :=
  linkFull yt5 yc30 (by decide +kernel)
theorem mid30 : intermediateOK angular30 = true := by decide +kernel
