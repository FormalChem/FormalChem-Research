import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a15 : Data := yReal 15
def b15 : Data := yImag 15
theorem yr15_0 : block (angChecks 15 a15 b15) 0 34 = true := by decide +kernel
theorem yr15_34 : block (angChecks 15 a15 b15) 34 34 = true := by decide +kernel
theorem yr15_68 : block (angChecks 15 a15 b15) 68 34 = true := by decide +kernel
theorem yr15_102 : block (angChecks 15 a15 b15) 102 34 = true := by decide +kernel
theorem yr15_136 : block (angChecks 15 a15 b15) 136 34 = true := by decide +kernel
theorem yr15_170 : block (angChecks 15 a15 b15) 170 34 = true := by decide +kernel
theorem yr15_204 : block (angChecks 15 a15 b15) 204 34 = true := by decide +kernel
theorem yr15_238 : block (angChecks 15 a15 b15) 238 20 = true := by decide +kernel
theorem yr15 : angularOK (ycell 15) (read a15) (read b15) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr15_0 yr15_34 rfl rfl) yr15_68 rfl rfl) yr15_102 rfl rfl) yr15_136 rfl rfl) yr15_170 rfl rfl) yr15_204 rfl rfl) yr15_238 rfl rfl) (by decide +kernel)

def yv15 : PackedRows := yPacked 15
theorem yt15_0 : block (taylorOK (read b15) yv15) 0 65 = true := by decide +kernel
theorem yt15_65 : block (taylorOK (read b15) yv15) 65 65 = true := by decide +kernel
theorem yt15_130 : block (taylorOK (read b15) yv15) 130 65 = true := by decide +kernel
theorem yt15_195 : block (taylorOK (read b15) yv15) 195 63 = true := by decide +kernel
theorem yt15 : every (taylorOK (read b15) yv15) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt15_0 yt15_65 rfl rfl) yt15_130 rfl rfl) yt15_195 rfl rfl)
theorem yc15_0 : block (columnOK true (flip 15) yv15 ws angular15) 0 12 = true := by decide +kernel
theorem yc15_12 : block (columnOK true (flip 15) yv15 ws angular15) 12 12 = true := by decide +kernel
theorem yc15_24 : block (columnOK true (flip 15) yv15 ws angular15) 24 12 = true := by decide +kernel
theorem yc15_36 : block (columnOK true (flip 15) yv15 ws angular15) 36 12 = true := by decide +kernel
theorem yc15_48 : block (columnOK true (flip 15) yv15 ws angular15) 48 12 = true := by decide +kernel
theorem yc15_60 : block (columnOK true (flip 15) yv15 ws angular15) 60 1 = true := by decide +kernel
theorem yc15 : every (columnOK true (flip 15) yv15 ws angular15) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc15_0 yc15_12 rfl rfl) yc15_24 rfl rfl) yc15_36 rfl rfl) yc15_48 rfl rfl) yc15_60 rfl rfl)
theorem yl15 : link 258 true (flip 15) (read b15) yv15 ws angular15 = true :=
  linkFull yt15 yc15 (by decide +kernel)
theorem mid15 : intermediateOK angular15 = true := by decide +kernel
theorem yc40_0 : block (columnOK true (flip 40) yv15 ws angular40) 0 12 = true := by decide +kernel
theorem yc40_12 : block (columnOK true (flip 40) yv15 ws angular40) 12 12 = true := by decide +kernel
theorem yc40_24 : block (columnOK true (flip 40) yv15 ws angular40) 24 12 = true := by decide +kernel
theorem yc40_36 : block (columnOK true (flip 40) yv15 ws angular40) 36 12 = true := by decide +kernel
theorem yc40_48 : block (columnOK true (flip 40) yv15 ws angular40) 48 12 = true := by decide +kernel
theorem yc40_60 : block (columnOK true (flip 40) yv15 ws angular40) 60 1 = true := by decide +kernel
theorem yc40 : every (columnOK true (flip 40) yv15 ws angular40) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc40_0 yc40_12 rfl rfl) yc40_24 rfl rfl) yc40_36 rfl rfl) yc40_48 rfl rfl) yc40_60 rfl rfl)
theorem yl40 : link 258 true (flip 40) (read b15) yv15 ws angular40 = true :=
  linkFull yt15 yc40 (by decide +kernel)
theorem mid40 : intermediateOK angular40 = true := by decide +kernel
