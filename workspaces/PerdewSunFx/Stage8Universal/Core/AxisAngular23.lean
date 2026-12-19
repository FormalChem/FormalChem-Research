import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxesD128_0
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a23 : Data := yReal 23
def b23 : Data := yImag 23
theorem yr23_0 : block (angChecks 23 a23 b23) 0 34 = true := by decide +kernel
theorem yr23_34 : block (angChecks 23 a23 b23) 34 34 = true := by decide +kernel
theorem yr23_68 : block (angChecks 23 a23 b23) 68 34 = true := by decide +kernel
theorem yr23_102 : block (angChecks 23 a23 b23) 102 34 = true := by decide +kernel
theorem yr23_136 : block (angChecks 23 a23 b23) 136 34 = true := by decide +kernel
theorem yr23_170 : block (angChecks 23 a23 b23) 170 34 = true := by decide +kernel
theorem yr23_204 : block (angChecks 23 a23 b23) 204 34 = true := by decide +kernel
theorem yr23_238 : block (angChecks 23 a23 b23) 238 20 = true := by decide +kernel
theorem yr23 : angularOK (ycell 23) (read a23) (read b23) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr23_0 yr23_34 rfl rfl) yr23_68 rfl rfl) yr23_102 rfl rfl) yr23_136 rfl rfl) yr23_170 rfl rfl) yr23_204 rfl rfl) yr23_238 rfl rfl) (by decide +kernel)

def yv23 : PackedRows := yPacked 23
theorem yt23_0 : block (taylorOK (read b23) yv23) 0 65 = true := by decide +kernel
theorem yt23_65 : block (taylorOK (read b23) yv23) 65 65 = true := by decide +kernel
theorem yt23_130 : block (taylorOK (read b23) yv23) 130 65 = true := by decide +kernel
theorem yt23_195 : block (taylorOK (read b23) yv23) 195 63 = true := by decide +kernel
theorem yt23 : every (taylorOK (read b23) yv23) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt23_0 yt23_65 rfl rfl) yt23_130 rfl rfl) yt23_195 rfl rfl)
theorem yc23_0 : block (columnOK true (flip 23) yv23 ws angular23) 0 12 = true := by decide +kernel
theorem yc23_12 : block (columnOK true (flip 23) yv23 ws angular23) 12 12 = true := by decide +kernel
theorem yc23_24 : block (columnOK true (flip 23) yv23 ws angular23) 24 12 = true := by decide +kernel
theorem yc23_36 : block (columnOK true (flip 23) yv23 ws angular23) 36 12 = true := by decide +kernel
theorem yc23_48 : block (columnOK true (flip 23) yv23 ws angular23) 48 12 = true := by decide +kernel
theorem yc23_60 : block (columnOK true (flip 23) yv23 ws angular23) 60 1 = true := by decide +kernel
theorem yc23 : every (columnOK true (flip 23) yv23 ws angular23) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc23_0 yc23_12 rfl rfl) yc23_24 rfl rfl) yc23_36 rfl rfl) yc23_48 rfl rfl) yc23_60 rfl rfl)
theorem yl23 : link 258 true (flip 23) (read b23) yv23 ws angular23 = true :=
  linkFull yt23 yc23 (by decide +kernel)
theorem mid23 : intermediateOK angular23 = true := by decide +kernel
theorem yc48_0 : block (columnOK true (flip 48) yv23 ws angular48) 0 12 = true := by decide +kernel
theorem yc48_12 : block (columnOK true (flip 48) yv23 ws angular48) 12 12 = true := by decide +kernel
theorem yc48_24 : block (columnOK true (flip 48) yv23 ws angular48) 24 12 = true := by decide +kernel
theorem yc48_36 : block (columnOK true (flip 48) yv23 ws angular48) 36 12 = true := by decide +kernel
theorem yc48_48 : block (columnOK true (flip 48) yv23 ws angular48) 48 12 = true := by decide +kernel
theorem yc48_60 : block (columnOK true (flip 48) yv23 ws angular48) 60 1 = true := by decide +kernel
theorem yc48 : every (columnOK true (flip 48) yv23 ws angular48) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc48_0 yc48_12 rfl rfl) yc48_24 rfl rfl) yc48_36 rfl rfl) yc48_48 rfl rfl) yc48_60 rfl rfl)
theorem yl48 : link 258 true (flip 48) (read b23) yv23 ws angular48 = true :=
  linkFull yt23 yc48 (by decide +kernel)
theorem mid48 : intermediateOK angular48 = true := by decide +kernel
