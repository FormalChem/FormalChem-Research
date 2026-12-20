import Stage8Universal.Core.AxesD128_5
import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a13 : Data := yReal 13
def b13 : Data := yImag 13
theorem yr13_0 : block (angChecks 13 a13 b13) 0 34 = true := by decide +kernel
theorem yr13_34 : block (angChecks 13 a13 b13) 34 34 = true := by decide +kernel
theorem yr13_68 : block (angChecks 13 a13 b13) 68 34 = true := by decide +kernel
theorem yr13_102 : block (angChecks 13 a13 b13) 102 34 = true := by decide +kernel
theorem yr13_136 : block (angChecks 13 a13 b13) 136 34 = true := by decide +kernel
theorem yr13_170 : block (angChecks 13 a13 b13) 170 34 = true := by decide +kernel
theorem yr13_204 : block (angChecks 13 a13 b13) 204 34 = true := by decide +kernel
theorem yr13_238 : block (angChecks 13 a13 b13) 238 20 = true := by decide +kernel
theorem yr13 : angularOK (ycell 13) (read a13) (read b13) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr13_0 yr13_34 rfl rfl) yr13_68 rfl rfl) yr13_102 rfl rfl) yr13_136 rfl rfl) yr13_170 rfl rfl) yr13_204 rfl rfl) yr13_238 rfl rfl) (by decide +kernel)

def yv13 : PackedRows := yPacked 13
theorem yt13_0 : block (taylorOK (read b13) yv13) 0 65 = true := by decide +kernel
theorem yt13_65 : block (taylorOK (read b13) yv13) 65 65 = true := by decide +kernel
theorem yt13_130 : block (taylorOK (read b13) yv13) 130 65 = true := by decide +kernel
theorem yt13_195 : block (taylorOK (read b13) yv13) 195 63 = true := by decide +kernel
theorem yt13 : every (taylorOK (read b13) yv13) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt13_0 yt13_65 rfl rfl) yt13_130 rfl rfl) yt13_195 rfl rfl)
theorem yc13_0 : block (columnOK true (flip 13) yv13 ws angular13) 0 12 = true := by decide +kernel
theorem yc13_12 : block (columnOK true (flip 13) yv13 ws angular13) 12 12 = true := by decide +kernel
theorem yc13_24 : block (columnOK true (flip 13) yv13 ws angular13) 24 12 = true := by decide +kernel
theorem yc13_36 : block (columnOK true (flip 13) yv13 ws angular13) 36 12 = true := by decide +kernel
theorem yc13_48 : block (columnOK true (flip 13) yv13 ws angular13) 48 12 = true := by decide +kernel
theorem yc13_60 : block (columnOK true (flip 13) yv13 ws angular13) 60 1 = true := by decide +kernel
theorem yc13 : every (columnOK true (flip 13) yv13 ws angular13) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc13_0 yc13_12 rfl rfl) yc13_24 rfl rfl) yc13_36 rfl rfl) yc13_48 rfl rfl) yc13_60 rfl rfl)
theorem yl13 : link 258 true (flip 13) (read b13) yv13 ws angular13 = true :=
  linkFull yt13 yc13 (by decide +kernel)
theorem mid13 : intermediateOK angular13 = true := by decide +kernel
theorem yc38_0 : block (columnOK true (flip 38) yv13 ws angular38) 0 12 = true := by decide +kernel
theorem yc38_12 : block (columnOK true (flip 38) yv13 ws angular38) 12 12 = true := by decide +kernel
theorem yc38_24 : block (columnOK true (flip 38) yv13 ws angular38) 24 12 = true := by decide +kernel
theorem yc38_36 : block (columnOK true (flip 38) yv13 ws angular38) 36 12 = true := by decide +kernel
theorem yc38_48 : block (columnOK true (flip 38) yv13 ws angular38) 48 12 = true := by decide +kernel
theorem yc38_60 : block (columnOK true (flip 38) yv13 ws angular38) 60 1 = true := by decide +kernel
theorem yc38 : every (columnOK true (flip 38) yv13 ws angular38) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc38_0 yc38_12 rfl rfl) yc38_24 rfl rfl) yc38_36 rfl rfl) yc38_48 rfl rfl) yc38_60 rfl rfl)
theorem yl38 : link 258 true (flip 38) (read b13) yv13 ws angular38 = true :=
  linkFull yt13 yc38 (by decide +kernel)
theorem mid38 : intermediateOK angular38 = true := by decide +kernel
