import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a6 : Data := yReal 6
def b6 : Data := yImag 6
theorem yr6_0 : block (angChecks 6 a6 b6) 0 34 = true := by decide +kernel
theorem yr6_34 : block (angChecks 6 a6 b6) 34 34 = true := by decide +kernel
theorem yr6_68 : block (angChecks 6 a6 b6) 68 34 = true := by decide +kernel
theorem yr6_102 : block (angChecks 6 a6 b6) 102 34 = true := by decide +kernel
theorem yr6_136 : block (angChecks 6 a6 b6) 136 34 = true := by decide +kernel
theorem yr6_170 : block (angChecks 6 a6 b6) 170 34 = true := by decide +kernel
theorem yr6_204 : block (angChecks 6 a6 b6) 204 34 = true := by decide +kernel
theorem yr6_238 : block (angChecks 6 a6 b6) 238 20 = true := by decide +kernel
theorem yr6 : angularOK (ycell 6) (read a6) (read b6) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr6_0 yr6_34 rfl rfl) yr6_68 rfl rfl) yr6_102 rfl rfl) yr6_136 rfl rfl) yr6_170 rfl rfl) yr6_204 rfl rfl) yr6_238 rfl rfl) (by decide +kernel)

def yv6 : PackedRows := yPacked 6
theorem yt6_0 : block (taylorOK (read b6) yv6) 0 65 = true := by decide +kernel
theorem yt6_65 : block (taylorOK (read b6) yv6) 65 65 = true := by decide +kernel
theorem yt6_130 : block (taylorOK (read b6) yv6) 130 65 = true := by decide +kernel
theorem yt6_195 : block (taylorOK (read b6) yv6) 195 63 = true := by decide +kernel
theorem yt6 : every (taylorOK (read b6) yv6) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt6_0 yt6_65 rfl rfl) yt6_130 rfl rfl) yt6_195 rfl rfl)
theorem yc6_0 : block (columnOK true (flip 6) yv6 ws angular6) 0 12 = true := by decide +kernel
theorem yc6_12 : block (columnOK true (flip 6) yv6 ws angular6) 12 12 = true := by decide +kernel
theorem yc6_24 : block (columnOK true (flip 6) yv6 ws angular6) 24 12 = true := by decide +kernel
theorem yc6_36 : block (columnOK true (flip 6) yv6 ws angular6) 36 12 = true := by decide +kernel
theorem yc6_48 : block (columnOK true (flip 6) yv6 ws angular6) 48 12 = true := by decide +kernel
theorem yc6_60 : block (columnOK true (flip 6) yv6 ws angular6) 60 1 = true := by decide +kernel
theorem yc6 : every (columnOK true (flip 6) yv6 ws angular6) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc6_0 yc6_12 rfl rfl) yc6_24 rfl rfl) yc6_36 rfl rfl) yc6_48 rfl rfl) yc6_60 rfl rfl)
theorem yl6 : link 258 true (flip 6) (read b6) yv6 ws angular6 = true :=
  linkFull yt6 yc6 (by decide +kernel)
theorem mid6 : intermediateOK angular6 = true := by decide +kernel
theorem yc31_0 : block (columnOK true (flip 31) yv6 ws angular31) 0 12 = true := by decide +kernel
theorem yc31_12 : block (columnOK true (flip 31) yv6 ws angular31) 12 12 = true := by decide +kernel
theorem yc31_24 : block (columnOK true (flip 31) yv6 ws angular31) 24 12 = true := by decide +kernel
theorem yc31_36 : block (columnOK true (flip 31) yv6 ws angular31) 36 12 = true := by decide +kernel
theorem yc31_48 : block (columnOK true (flip 31) yv6 ws angular31) 48 12 = true := by decide +kernel
theorem yc31_60 : block (columnOK true (flip 31) yv6 ws angular31) 60 1 = true := by decide +kernel
theorem yc31 : every (columnOK true (flip 31) yv6 ws angular31) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc31_0 yc31_12 rfl rfl) yc31_24 rfl rfl) yc31_36 rfl rfl) yc31_48 rfl rfl) yc31_60 rfl rfl)
theorem yl31 : link 258 true (flip 31) (read b6) yv6 ws angular31 = true :=
  linkFull yt6 yc31 (by decide +kernel)
theorem mid31 : intermediateOK angular31 = true := by decide +kernel
