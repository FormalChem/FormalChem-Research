import Stage8Universal.Core.AxesD128_1
import Stage8Universal.Core.AxesD128_2
import Stage8Universal.Core.AxisWeights
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000

def a17 : Data := yReal 17
def b17 : Data := yImag 17
theorem yr17_0 : block (angChecks 17 a17 b17) 0 34 = true := by decide +kernel
theorem yr17_34 : block (angChecks 17 a17 b17) 34 34 = true := by decide +kernel
theorem yr17_68 : block (angChecks 17 a17 b17) 68 34 = true := by decide +kernel
theorem yr17_102 : block (angChecks 17 a17 b17) 102 34 = true := by decide +kernel
theorem yr17_136 : block (angChecks 17 a17 b17) 136 34 = true := by decide +kernel
theorem yr17_170 : block (angChecks 17 a17 b17) 170 34 = true := by decide +kernel
theorem yr17_204 : block (angChecks 17 a17 b17) 204 34 = true := by decide +kernel
theorem yr17_238 : block (angChecks 17 a17 b17) 238 20 = true := by decide +kernel
theorem yr17 : angularOK (ycell 17) (read a17) (read b17) = true :=
  angFull (merge (n := 258) (merge (n := 238) (merge (n := 204) (merge (n := 170) (merge (n := 136) (merge (n := 102) (merge (n := 68) yr17_0 yr17_34 rfl rfl) yr17_68 rfl rfl) yr17_102 rfl rfl) yr17_136 rfl rfl) yr17_170 rfl rfl) yr17_204 rfl rfl) yr17_238 rfl rfl) (by decide +kernel)

def yv17 : PackedRows := yPacked 17
theorem yt17_0 : block (taylorOK (read b17) yv17) 0 65 = true := by decide +kernel
theorem yt17_65 : block (taylorOK (read b17) yv17) 65 65 = true := by decide +kernel
theorem yt17_130 : block (taylorOK (read b17) yv17) 130 65 = true := by decide +kernel
theorem yt17_195 : block (taylorOK (read b17) yv17) 195 63 = true := by decide +kernel
theorem yt17 : every (taylorOK (read b17) yv17) 258 = true := full (merge (n := 258) (merge (n := 195) (merge (n := 130) yt17_0 yt17_65 rfl rfl) yt17_130 rfl rfl) yt17_195 rfl rfl)
theorem yc17_0 : block (columnOK true (flip 17) yv17 ws angular17) 0 12 = true := by decide +kernel
theorem yc17_12 : block (columnOK true (flip 17) yv17 ws angular17) 12 12 = true := by decide +kernel
theorem yc17_24 : block (columnOK true (flip 17) yv17 ws angular17) 24 12 = true := by decide +kernel
theorem yc17_36 : block (columnOK true (flip 17) yv17 ws angular17) 36 12 = true := by decide +kernel
theorem yc17_48 : block (columnOK true (flip 17) yv17 ws angular17) 48 12 = true := by decide +kernel
theorem yc17_60 : block (columnOK true (flip 17) yv17 ws angular17) 60 1 = true := by decide +kernel
theorem yc17 : every (columnOK true (flip 17) yv17 ws angular17) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc17_0 yc17_12 rfl rfl) yc17_24 rfl rfl) yc17_36 rfl rfl) yc17_48 rfl rfl) yc17_60 rfl rfl)
theorem yl17 : link 258 true (flip 17) (read b17) yv17 ws angular17 = true :=
  linkFull yt17 yc17 (by decide +kernel)
theorem mid17 : intermediateOK angular17 = true := by decide +kernel
theorem yc42_0 : block (columnOK true (flip 42) yv17 ws angular42) 0 12 = true := by decide +kernel
theorem yc42_12 : block (columnOK true (flip 42) yv17 ws angular42) 12 12 = true := by decide +kernel
theorem yc42_24 : block (columnOK true (flip 42) yv17 ws angular42) 24 12 = true := by decide +kernel
theorem yc42_36 : block (columnOK true (flip 42) yv17 ws angular42) 36 12 = true := by decide +kernel
theorem yc42_48 : block (columnOK true (flip 42) yv17 ws angular42) 48 12 = true := by decide +kernel
theorem yc42_60 : block (columnOK true (flip 42) yv17 ws angular42) 60 1 = true := by decide +kernel
theorem yc42 : every (columnOK true (flip 42) yv17 ws angular42) 61 = true := full (merge (n := 61) (merge (n := 60) (merge (n := 48) (merge (n := 36) (merge (n := 24) yc42_0 yc42_12 rfl rfl) yc42_24 rfl rfl) yc42_36 rfl rfl) yc42_48 rfl rfl) yc42_60 rfl rfl)
theorem yl42 : link 258 true (flip 42) (read b17) yv17 ws angular42 = true :=
  linkFull yt17 yc42 (by decide +kernel)
theorem mid42 : intermediateOK angular42 = true := by decide +kernel
