import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a20 : Data := yReal 20
def b20 : Data := yImag 20
theorem yr20_0 : block (angChecks 20 a20 b20) 0 34 = true := by decide +kernel
theorem yr20_34 : block (angChecks 20 a20 b20) 34 34 = true := by decide +kernel
theorem yr20_68 : block (angChecks 20 a20 b20) 68 34 = true := by decide +kernel
theorem yr20_102 : block (angChecks 20 a20 b20) 102 34 = true := by decide +kernel
theorem yr20_136 : block (angChecks 20 a20 b20) 136 34 = true := by decide +kernel
theorem yr20_170 : block (angChecks 20 a20 b20) 170 34 = true := by decide +kernel
theorem yr20_204 : block (angChecks 20 a20 b20) 204 34 = true := by decide +kernel
theorem yr20_238 : block (angChecks 20 a20 b20) 238 20 = true := by decide +kernel
theorem yr20 : angularOK (ycell 20) (read a20) (read b20) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr20_0 yr20_34 rfl rfl) yr20_68 rfl rfl) yr20_102 rfl rfl) yr20_136 rfl rfl) yr20_170 rfl rfl) yr20_204 rfl rfl) yr20_238 rfl rfl) (by decide +kernel)

def yv20 : PackedRows := yPacked 20
theorem yt20_0 : block (taylorOK (read b20) yv20) 0 65 = true := by decide +kernel
theorem yt20_65 : block (taylorOK (read b20) yv20) 65 65 = true := by decide +kernel
theorem yt20_130 : block (taylorOK (read b20) yv20) 130 65 = true := by decide +kernel
theorem yt20_195 : block (taylorOK (read b20) yv20) 195 63 = true := by decide +kernel
theorem yt20 : every (taylorOK (read b20) yv20) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt20_0 yt20_65 rfl rfl) yt20_130 rfl rfl) yt20_195 rfl rfl)
theorem yc20_0 : block (columnOK true (flip 20) yv20 ws angular20) 0 12 = true := by decide +kernel
theorem yc20_12 : block (columnOK true (flip 20) yv20 ws angular20) 12 12 = true := by decide +kernel
theorem yc20_24 : block (columnOK true (flip 20) yv20 ws angular20) 24 12 = true := by decide +kernel
theorem yc20_36 : block (columnOK true (flip 20) yv20 ws angular20) 36 12 = true := by decide +kernel
theorem yc20_48 : block (columnOK true (flip 20) yv20 ws angular20) 48 12 = true := by decide +kernel
theorem yc20_60 : block (columnOK true (flip 20) yv20 ws angular20) 60 1 = true := by decide +kernel
theorem yc20 : every (columnOK true (flip 20) yv20 ws angular20) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc20_0 yc20_12 rfl rfl) yc20_24 rfl rfl) yc20_36 rfl rfl) yc20_48 rfl rfl) yc20_60 rfl rfl)
theorem yl20 : link 258 true (flip 20) (read b20) yv20 ws angular20 = true :=
  linkFull yt20 yc20 (by decide +kernel)
theorem mid20 : intermediateOK angular20 = true := by decide +kernel
theorem yc45_0 : block (columnOK true (flip 45) yv20 ws angular45) 0 12 = true := by decide +kernel
theorem yc45_12 : block (columnOK true (flip 45) yv20 ws angular45) 12 12 = true := by decide +kernel
theorem yc45_24 : block (columnOK true (flip 45) yv20 ws angular45) 24 12 = true := by decide +kernel
theorem yc45_36 : block (columnOK true (flip 45) yv20 ws angular45) 36 12 = true := by decide +kernel
theorem yc45_48 : block (columnOK true (flip 45) yv20 ws angular45) 48 12 = true := by decide +kernel
theorem yc45_60 : block (columnOK true (flip 45) yv20 ws angular45) 60 1 = true := by decide +kernel
theorem yc45 : every (columnOK true (flip 45) yv20 ws angular45) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc45_0 yc45_12 rfl rfl) yc45_24 rfl rfl) yc45_36 rfl rfl) yc45_48 rfl rfl) yc45_60 rfl rfl)
theorem yl45 : link 258 true (flip 45) (read b20) yv20 ws angular45 = true :=
  linkFull yt20 yc45 (by decide +kernel)
theorem mid45 : intermediateOK angular45 = true := by decide +kernel
