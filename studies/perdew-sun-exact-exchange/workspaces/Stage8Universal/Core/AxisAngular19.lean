import Stage8Universal.Core.AxesD128_3
import Stage8Universal.Core.AxesD128_4
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a19 : Data := yReal 19
def b19 : Data := yImag 19
theorem yr19_0 : block (angChecks 19 a19 b19) 0 34 = true := by decide +kernel
theorem yr19_34 : block (angChecks 19 a19 b19) 34 34 = true := by decide +kernel
theorem yr19_68 : block (angChecks 19 a19 b19) 68 34 = true := by decide +kernel
theorem yr19_102 : block (angChecks 19 a19 b19) 102 34 = true := by decide +kernel
theorem yr19_136 : block (angChecks 19 a19 b19) 136 34 = true := by decide +kernel
theorem yr19_170 : block (angChecks 19 a19 b19) 170 34 = true := by decide +kernel
theorem yr19_204 : block (angChecks 19 a19 b19) 204 34 = true := by decide +kernel
theorem yr19_238 : block (angChecks 19 a19 b19) 238 20 = true := by decide +kernel
theorem yr19 : angularOK (ycell 19) (read a19) (read b19) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr19_0 yr19_34 rfl rfl) yr19_68 rfl rfl) yr19_102 rfl rfl) yr19_136 rfl rfl) yr19_170 rfl rfl) yr19_204 rfl rfl) yr19_238 rfl rfl) (by decide +kernel)

def yv19 : PackedRows := yPacked 19
theorem yt19_0 : block (taylorOK (read b19) yv19) 0 65 = true := by decide +kernel
theorem yt19_65 : block (taylorOK (read b19) yv19) 65 65 = true := by decide +kernel
theorem yt19_130 : block (taylorOK (read b19) yv19) 130 65 = true := by decide +kernel
theorem yt19_195 : block (taylorOK (read b19) yv19) 195 63 = true := by decide +kernel
theorem yt19 : every (taylorOK (read b19) yv19) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt19_0 yt19_65 rfl rfl) yt19_130 rfl rfl) yt19_195 rfl rfl)
theorem yc19_0 : block (columnOK true (flip 19) yv19 ws angular19) 0 12 = true := by decide +kernel
theorem yc19_12 : block (columnOK true (flip 19) yv19 ws angular19) 12 12 = true := by decide +kernel
theorem yc19_24 : block (columnOK true (flip 19) yv19 ws angular19) 24 12 = true := by decide +kernel
theorem yc19_36 : block (columnOK true (flip 19) yv19 ws angular19) 36 12 = true := by decide +kernel
theorem yc19_48 : block (columnOK true (flip 19) yv19 ws angular19) 48 12 = true := by decide +kernel
theorem yc19_60 : block (columnOK true (flip 19) yv19 ws angular19) 60 1 = true := by decide +kernel
theorem yc19 : every (columnOK true (flip 19) yv19 ws angular19) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc19_0 yc19_12 rfl rfl) yc19_24 rfl rfl) yc19_36 rfl rfl) yc19_48 rfl rfl) yc19_60 rfl rfl)
theorem yl19 : link 258 true (flip 19) (read b19) yv19 ws angular19 = true :=
  linkFull yt19 yc19 (by decide +kernel)
theorem mid19 : intermediateOK angular19 = true := by decide +kernel
theorem yc44_0 : block (columnOK true (flip 44) yv19 ws angular44) 0 12 = true := by decide +kernel
theorem yc44_12 : block (columnOK true (flip 44) yv19 ws angular44) 12 12 = true := by decide +kernel
theorem yc44_24 : block (columnOK true (flip 44) yv19 ws angular44) 24 12 = true := by decide +kernel
theorem yc44_36 : block (columnOK true (flip 44) yv19 ws angular44) 36 12 = true := by decide +kernel
theorem yc44_48 : block (columnOK true (flip 44) yv19 ws angular44) 48 12 = true := by decide +kernel
theorem yc44_60 : block (columnOK true (flip 44) yv19 ws angular44) 60 1 = true := by decide +kernel
theorem yc44 : every (columnOK true (flip 44) yv19 ws angular44) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc44_0 yc44_12 rfl rfl) yc44_24 rfl rfl) yc44_36 rfl rfl) yc44_48 rfl rfl) yc44_60 rfl rfl)
theorem yl44 : link 258 true (flip 44) (read b19) yv19 ws angular44 = true :=
  linkFull yt19 yc44 (by decide +kernel)
theorem mid44 : intermediateOK angular44 = true := by decide +kernel
