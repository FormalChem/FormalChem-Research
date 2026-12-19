import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a16 : Data := yReal 16
def b16 : Data := yImag 16
theorem yr16_0 : block (angChecks 16 a16 b16) 0 34 = true := by decide +kernel
theorem yr16_34 : block (angChecks 16 a16 b16) 34 34 = true := by decide +kernel
theorem yr16_68 : block (angChecks 16 a16 b16) 68 34 = true := by decide +kernel
theorem yr16_102 : block (angChecks 16 a16 b16) 102 34 = true := by decide +kernel
theorem yr16_136 : block (angChecks 16 a16 b16) 136 34 = true := by decide +kernel
theorem yr16_170 : block (angChecks 16 a16 b16) 170 34 = true := by decide +kernel
theorem yr16_204 : block (angChecks 16 a16 b16) 204 34 = true := by decide +kernel
theorem yr16_238 : block (angChecks 16 a16 b16) 238 20 = true := by decide +kernel
theorem yr16 : angularOK (ycell 16) (read a16) (read b16) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr16_0 yr16_34 rfl rfl) yr16_68 rfl rfl) yr16_102 rfl rfl) yr16_136 rfl rfl) yr16_170 rfl rfl) yr16_204 rfl rfl) yr16_238 rfl rfl) (by decide +kernel)

def yv16 : PackedRows := yPacked 16
theorem yt16_0 : block (taylorOK (read b16) yv16) 0 65 = true := by decide +kernel
theorem yt16_65 : block (taylorOK (read b16) yv16) 65 65 = true := by decide +kernel
theorem yt16_130 : block (taylorOK (read b16) yv16) 130 65 = true := by decide +kernel
theorem yt16_195 : block (taylorOK (read b16) yv16) 195 63 = true := by decide +kernel
theorem yt16 : every (taylorOK (read b16) yv16) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt16_0 yt16_65 rfl rfl) yt16_130 rfl rfl) yt16_195 rfl rfl)
theorem yc16_0 : block (columnOK true (flip 16) yv16 ws angular16) 0 12 = true := by decide +kernel
theorem yc16_12 : block (columnOK true (flip 16) yv16 ws angular16) 12 12 = true := by decide +kernel
theorem yc16_24 : block (columnOK true (flip 16) yv16 ws angular16) 24 12 = true := by decide +kernel
theorem yc16_36 : block (columnOK true (flip 16) yv16 ws angular16) 36 12 = true := by decide +kernel
theorem yc16_48 : block (columnOK true (flip 16) yv16 ws angular16) 48 12 = true := by decide +kernel
theorem yc16_60 : block (columnOK true (flip 16) yv16 ws angular16) 60 1 = true := by decide +kernel
theorem yc16 : every (columnOK true (flip 16) yv16 ws angular16) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc16_0 yc16_12 rfl rfl) yc16_24 rfl rfl) yc16_36 rfl rfl) yc16_48 rfl rfl) yc16_60 rfl rfl)
theorem yl16 : link 258 true (flip 16) (read b16) yv16 ws angular16 = true :=
  linkFull yt16 yc16 (by decide +kernel)
theorem mid16 : intermediateOK angular16 = true := by decide +kernel
theorem yc41_0 : block (columnOK true (flip 41) yv16 ws angular41) 0 12 = true := by decide +kernel
theorem yc41_12 : block (columnOK true (flip 41) yv16 ws angular41) 12 12 = true := by decide +kernel
theorem yc41_24 : block (columnOK true (flip 41) yv16 ws angular41) 24 12 = true := by decide +kernel
theorem yc41_36 : block (columnOK true (flip 41) yv16 ws angular41) 36 12 = true := by decide +kernel
theorem yc41_48 : block (columnOK true (flip 41) yv16 ws angular41) 48 12 = true := by decide +kernel
theorem yc41_60 : block (columnOK true (flip 41) yv16 ws angular41) 60 1 = true := by decide +kernel
theorem yc41 : every (columnOK true (flip 41) yv16 ws angular41) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc41_0 yc41_12 rfl rfl) yc41_24 rfl rfl) yc41_36 rfl rfl) yc41_48 rfl rfl) yc41_60 rfl rfl)
theorem yl41 : link 258 true (flip 41) (read b16) yv16 ws angular41 = true :=
  linkFull yt16 yc41 (by decide +kernel)
theorem mid41 : intermediateOK angular41 = true := by decide +kernel
