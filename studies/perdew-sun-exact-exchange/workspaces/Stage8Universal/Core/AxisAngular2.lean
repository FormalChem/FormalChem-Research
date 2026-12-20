import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a2 : Data := yReal 2
def b2 : Data := yImag 2
theorem yr2_0 : block (angChecks 2 a2 b2) 0 34 = true := by decide +kernel
theorem yr2_34 : block (angChecks 2 a2 b2) 34 34 = true := by decide +kernel
theorem yr2_68 : block (angChecks 2 a2 b2) 68 34 = true := by decide +kernel
theorem yr2_102 : block (angChecks 2 a2 b2) 102 34 = true := by decide +kernel
theorem yr2_136 : block (angChecks 2 a2 b2) 136 34 = true := by decide +kernel
theorem yr2_170 : block (angChecks 2 a2 b2) 170 34 = true := by decide +kernel
theorem yr2_204 : block (angChecks 2 a2 b2) 204 34 = true := by decide +kernel
theorem yr2_238 : block (angChecks 2 a2 b2) 238 20 = true := by decide +kernel
theorem yr2 : angularOK (ycell 2) (read a2) (read b2) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr2_0 yr2_34 rfl rfl) yr2_68 rfl rfl) yr2_102 rfl rfl) yr2_136 rfl rfl) yr2_170 rfl rfl) yr2_204 rfl rfl) yr2_238 rfl rfl) (by decide +kernel)

def yv2 : PackedRows := yPacked 2
theorem yt2_0 : block (taylorOK (read b2) yv2) 0 65 = true := by decide +kernel
theorem yt2_65 : block (taylorOK (read b2) yv2) 65 65 = true := by decide +kernel
theorem yt2_130 : block (taylorOK (read b2) yv2) 130 65 = true := by decide +kernel
theorem yt2_195 : block (taylorOK (read b2) yv2) 195 63 = true := by decide +kernel
theorem yt2 : every (taylorOK (read b2) yv2) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt2_0 yt2_65 rfl rfl) yt2_130 rfl rfl) yt2_195 rfl rfl)
theorem yc2_0 : block (columnOK true (flip 2) yv2 ws angular2) 0 12 = true := by decide +kernel
theorem yc2_12 : block (columnOK true (flip 2) yv2 ws angular2) 12 12 = true := by decide +kernel
theorem yc2_24 : block (columnOK true (flip 2) yv2 ws angular2) 24 12 = true := by decide +kernel
theorem yc2_36 : block (columnOK true (flip 2) yv2 ws angular2) 36 12 = true := by decide +kernel
theorem yc2_48 : block (columnOK true (flip 2) yv2 ws angular2) 48 12 = true := by decide +kernel
theorem yc2_60 : block (columnOK true (flip 2) yv2 ws angular2) 60 1 = true := by decide +kernel
theorem yc2 : every (columnOK true (flip 2) yv2 ws angular2) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc2_0 yc2_12 rfl rfl) yc2_24 rfl rfl) yc2_36 rfl rfl) yc2_48 rfl rfl) yc2_60 rfl rfl)
theorem yl2 : link 258 true (flip 2) (read b2) yv2 ws angular2 = true :=
  linkFull yt2 yc2 (by decide +kernel)
theorem mid2 : intermediateOK angular2 = true := by decide +kernel
theorem yc27_0 : block (columnOK true (flip 27) yv2 ws angular27) 0 12 = true := by decide +kernel
theorem yc27_12 : block (columnOK true (flip 27) yv2 ws angular27) 12 12 = true := by decide +kernel
theorem yc27_24 : block (columnOK true (flip 27) yv2 ws angular27) 24 12 = true := by decide +kernel
theorem yc27_36 : block (columnOK true (flip 27) yv2 ws angular27) 36 12 = true := by decide +kernel
theorem yc27_48 : block (columnOK true (flip 27) yv2 ws angular27) 48 12 = true := by decide +kernel
theorem yc27_60 : block (columnOK true (flip 27) yv2 ws angular27) 60 1 = true := by decide +kernel
theorem yc27 : every (columnOK true (flip 27) yv2 ws angular27) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc27_0 yc27_12 rfl rfl) yc27_24 rfl rfl) yc27_36 rfl rfl) yc27_48 rfl rfl) yc27_60 rfl rfl)
theorem yl27 : link 258 true (flip 27) (read b2) yv2 ws angular27 = true :=
  linkFull yt2 yc27 (by decide +kernel)
theorem mid27 : intermediateOK angular27 = true := by decide +kernel
