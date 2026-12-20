import Stage8Universal.Core.AxesD128_6
import Stage8Universal.Core.AxesD128_7
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a14 : Data := yReal 14
def b14 : Data := yImag 14
theorem yr14_0 : block (angChecks 14 a14 b14) 0 34 = true := by decide +kernel
theorem yr14_34 : block (angChecks 14 a14 b14) 34 34 = true := by decide +kernel
theorem yr14_68 : block (angChecks 14 a14 b14) 68 34 = true := by decide +kernel
theorem yr14_102 : block (angChecks 14 a14 b14) 102 34 = true := by decide +kernel
theorem yr14_136 : block (angChecks 14 a14 b14) 136 34 = true := by decide +kernel
theorem yr14_170 : block (angChecks 14 a14 b14) 170 34 = true := by decide +kernel
theorem yr14_204 : block (angChecks 14 a14 b14) 204 34 = true := by decide +kernel
theorem yr14_238 : block (angChecks 14 a14 b14) 238 20 = true := by decide +kernel
theorem yr14 : angularOK (ycell 14) (read a14) (read b14) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr14_0 yr14_34 rfl rfl) yr14_68 rfl rfl) yr14_102 rfl rfl) yr14_136 rfl rfl) yr14_170 rfl rfl) yr14_204 rfl rfl) yr14_238 rfl rfl) (by decide +kernel)

def yv14 : PackedRows := yPacked 14
theorem yt14_0 : block (taylorOK (read b14) yv14) 0 65 = true := by decide +kernel
theorem yt14_65 : block (taylorOK (read b14) yv14) 65 65 = true := by decide +kernel
theorem yt14_130 : block (taylorOK (read b14) yv14) 130 65 = true := by decide +kernel
theorem yt14_195 : block (taylorOK (read b14) yv14) 195 63 = true := by decide +kernel
theorem yt14 : every (taylorOK (read b14) yv14) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt14_0 yt14_65 rfl rfl) yt14_130 rfl rfl) yt14_195 rfl rfl)
theorem yc14_0 : block (columnOK true (flip 14) yv14 ws angular14) 0 12 = true := by decide +kernel
theorem yc14_12 : block (columnOK true (flip 14) yv14 ws angular14) 12 12 = true := by decide +kernel
theorem yc14_24 : block (columnOK true (flip 14) yv14 ws angular14) 24 12 = true := by decide +kernel
theorem yc14_36 : block (columnOK true (flip 14) yv14 ws angular14) 36 12 = true := by decide +kernel
theorem yc14_48 : block (columnOK true (flip 14) yv14 ws angular14) 48 12 = true := by decide +kernel
theorem yc14_60 : block (columnOK true (flip 14) yv14 ws angular14) 60 1 = true := by decide +kernel
theorem yc14 : every (columnOK true (flip 14) yv14 ws angular14) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc14_0 yc14_12 rfl rfl) yc14_24 rfl rfl) yc14_36 rfl rfl) yc14_48 rfl rfl) yc14_60 rfl rfl)
theorem yl14 : link 258 true (flip 14) (read b14) yv14 ws angular14 = true :=
  linkFull yt14 yc14 (by decide +kernel)
theorem mid14 : intermediateOK angular14 = true := by decide +kernel
theorem yc39_0 : block (columnOK true (flip 39) yv14 ws angular39) 0 12 = true := by decide +kernel
theorem yc39_12 : block (columnOK true (flip 39) yv14 ws angular39) 12 12 = true := by decide +kernel
theorem yc39_24 : block (columnOK true (flip 39) yv14 ws angular39) 24 12 = true := by decide +kernel
theorem yc39_36 : block (columnOK true (flip 39) yv14 ws angular39) 36 12 = true := by decide +kernel
theorem yc39_48 : block (columnOK true (flip 39) yv14 ws angular39) 48 12 = true := by decide +kernel
theorem yc39_60 : block (columnOK true (flip 39) yv14 ws angular39) 60 1 = true := by decide +kernel
theorem yc39 : every (columnOK true (flip 39) yv14 ws angular39) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc39_0 yc39_12 rfl rfl) yc39_24 rfl rfl) yc39_36 rfl rfl) yc39_48 rfl rfl) yc39_60 rfl rfl)
theorem yl39 : link 258 true (flip 39) (read b14) yv14 ws angular39 = true :=
  linkFull yt14 yc39 (by decide +kernel)
theorem mid39 : intermediateOK angular39 = true := by decide +kernel
