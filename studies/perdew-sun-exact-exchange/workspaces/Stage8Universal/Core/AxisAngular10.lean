import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a10 : Data := yReal 10
def b10 : Data := yImag 10
theorem yr10_0 : block (angChecks 10 a10 b10) 0 34 = true := by decide +kernel
theorem yr10_34 : block (angChecks 10 a10 b10) 34 34 = true := by decide +kernel
theorem yr10_68 : block (angChecks 10 a10 b10) 68 34 = true := by decide +kernel
theorem yr10_102 : block (angChecks 10 a10 b10) 102 34 = true := by decide +kernel
theorem yr10_136 : block (angChecks 10 a10 b10) 136 34 = true := by decide +kernel
theorem yr10_170 : block (angChecks 10 a10 b10) 170 34 = true := by decide +kernel
theorem yr10_204 : block (angChecks 10 a10 b10) 204 34 = true := by decide +kernel
theorem yr10_238 : block (angChecks 10 a10 b10) 238 20 = true := by decide +kernel
theorem yr10 : angularOK (ycell 10) (read a10) (read b10) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr10_0 yr10_34 rfl rfl) yr10_68 rfl rfl) yr10_102 rfl rfl) yr10_136 rfl rfl) yr10_170 rfl rfl) yr10_204 rfl rfl) yr10_238 rfl rfl) (by decide +kernel)

def yv10 : PackedRows := yPacked 10
theorem yt10_0 : block (taylorOK (read b10) yv10) 0 65 = true := by decide +kernel
theorem yt10_65 : block (taylorOK (read b10) yv10) 65 65 = true := by decide +kernel
theorem yt10_130 : block (taylorOK (read b10) yv10) 130 65 = true := by decide +kernel
theorem yt10_195 : block (taylorOK (read b10) yv10) 195 63 = true := by decide +kernel
theorem yt10 : every (taylorOK (read b10) yv10) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt10_0 yt10_65 rfl rfl) yt10_130 rfl rfl) yt10_195 rfl rfl)
theorem yc10_0 : block (columnOK true (flip 10) yv10 ws angular10) 0 12 = true := by decide +kernel
theorem yc10_12 : block (columnOK true (flip 10) yv10 ws angular10) 12 12 = true := by decide +kernel
theorem yc10_24 : block (columnOK true (flip 10) yv10 ws angular10) 24 12 = true := by decide +kernel
theorem yc10_36 : block (columnOK true (flip 10) yv10 ws angular10) 36 12 = true := by decide +kernel
theorem yc10_48 : block (columnOK true (flip 10) yv10 ws angular10) 48 12 = true := by decide +kernel
theorem yc10_60 : block (columnOK true (flip 10) yv10 ws angular10) 60 1 = true := by decide +kernel
theorem yc10 : every (columnOK true (flip 10) yv10 ws angular10) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc10_0 yc10_12 rfl rfl) yc10_24 rfl rfl) yc10_36 rfl rfl) yc10_48 rfl rfl) yc10_60 rfl rfl)
theorem yl10 : link 258 true (flip 10) (read b10) yv10 ws angular10 = true :=
  linkFull yt10 yc10 (by decide +kernel)
theorem mid10 : intermediateOK angular10 = true := by decide +kernel
theorem yc35_0 : block (columnOK true (flip 35) yv10 ws angular35) 0 12 = true := by decide +kernel
theorem yc35_12 : block (columnOK true (flip 35) yv10 ws angular35) 12 12 = true := by decide +kernel
theorem yc35_24 : block (columnOK true (flip 35) yv10 ws angular35) 24 12 = true := by decide +kernel
theorem yc35_36 : block (columnOK true (flip 35) yv10 ws angular35) 36 12 = true := by decide +kernel
theorem yc35_48 : block (columnOK true (flip 35) yv10 ws angular35) 48 12 = true := by decide +kernel
theorem yc35_60 : block (columnOK true (flip 35) yv10 ws angular35) 60 1 = true := by decide +kernel
theorem yc35 : every (columnOK true (flip 35) yv10 ws angular35) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc35_0 yc35_12 rfl rfl) yc35_24 rfl rfl) yc35_36 rfl rfl) yc35_48 rfl rfl) yc35_60 rfl rfl)
theorem yl35 : link 258 true (flip 35) (read b10) yv10 ws angular35 = true :=
  linkFull yt10 yc35 (by decide +kernel)
theorem mid35 : intermediateOK angular35 = true := by decide +kernel
