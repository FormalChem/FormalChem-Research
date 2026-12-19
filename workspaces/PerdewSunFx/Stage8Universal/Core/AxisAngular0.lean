import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a0 : Data := yReal 0
def b0 : Data := yImag 0
theorem yr0_0 : block (angChecks 0 a0 b0) 0 34 = true := by decide +kernel
theorem yr0_34 : block (angChecks 0 a0 b0) 34 34 = true := by decide +kernel
theorem yr0_68 : block (angChecks 0 a0 b0) 68 34 = true := by decide +kernel
theorem yr0_102 : block (angChecks 0 a0 b0) 102 34 = true := by decide +kernel
theorem yr0_136 : block (angChecks 0 a0 b0) 136 34 = true := by decide +kernel
theorem yr0_170 : block (angChecks 0 a0 b0) 170 34 = true := by decide +kernel
theorem yr0_204 : block (angChecks 0 a0 b0) 204 34 = true := by decide +kernel
theorem yr0_238 : block (angChecks 0 a0 b0) 238 20 = true := by decide +kernel
theorem yr0 : angularOK (ycell 0) (read a0) (read b0) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr0_0 yr0_34 rfl rfl) yr0_68 rfl rfl) yr0_102 rfl rfl) yr0_136 rfl rfl) yr0_170 rfl rfl) yr0_204 rfl rfl) yr0_238 rfl rfl) (by decide +kernel)

def yv0 : PackedRows := yPacked 0
theorem yt0_0 : block (taylorOK (read b0) yv0) 0 65 = true := by decide +kernel
theorem yt0_65 : block (taylorOK (read b0) yv0) 65 65 = true := by decide +kernel
theorem yt0_130 : block (taylorOK (read b0) yv0) 130 65 = true := by decide +kernel
theorem yt0_195 : block (taylorOK (read b0) yv0) 195 63 = true := by decide +kernel
theorem yt0 : every (taylorOK (read b0) yv0) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt0_0 yt0_65 rfl rfl) yt0_130 rfl rfl) yt0_195 rfl rfl)
theorem yc0_0 : block (columnOK true (flip 0) yv0 ws angular0) 0 12 = true := by decide +kernel
theorem yc0_12 : block (columnOK true (flip 0) yv0 ws angular0) 12 12 = true := by decide +kernel
theorem yc0_24 : block (columnOK true (flip 0) yv0 ws angular0) 24 12 = true := by decide +kernel
theorem yc0_36 : block (columnOK true (flip 0) yv0 ws angular0) 36 12 = true := by decide +kernel
theorem yc0_48 : block (columnOK true (flip 0) yv0 ws angular0) 48 12 = true := by decide +kernel
theorem yc0_60 : block (columnOK true (flip 0) yv0 ws angular0) 60 1 = true := by decide +kernel
theorem yc0 : every (columnOK true (flip 0) yv0 ws angular0) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc0_0 yc0_12 rfl rfl) yc0_24 rfl rfl) yc0_36 rfl rfl) yc0_48 rfl rfl) yc0_60 rfl rfl)
theorem yl0 : link 258 true (flip 0) (read b0) yv0 ws angular0 = true :=
  linkFull yt0 yc0 (by decide +kernel)
theorem mid0 : intermediateOK angular0 = true := by decide +kernel
theorem yc25_0 : block (columnOK true (flip 25) yv0 ws angular25) 0 12 = true := by decide +kernel
theorem yc25_12 : block (columnOK true (flip 25) yv0 ws angular25) 12 12 = true := by decide +kernel
theorem yc25_24 : block (columnOK true (flip 25) yv0 ws angular25) 24 12 = true := by decide +kernel
theorem yc25_36 : block (columnOK true (flip 25) yv0 ws angular25) 36 12 = true := by decide +kernel
theorem yc25_48 : block (columnOK true (flip 25) yv0 ws angular25) 48 12 = true := by decide +kernel
theorem yc25_60 : block (columnOK true (flip 25) yv0 ws angular25) 60 1 = true := by decide +kernel
theorem yc25 : every (columnOK true (flip 25) yv0 ws angular25) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc25_0 yc25_12 rfl rfl) yc25_24 rfl rfl) yc25_36 rfl rfl) yc25_48 rfl rfl) yc25_60 rfl rfl)
theorem yl25 : link 258 true (flip 25) (read b0) yv0 ws angular25 = true :=
  linkFull yt0 yc25 (by decide +kernel)
theorem mid25 : intermediateOK angular25 = true := by decide +kernel
