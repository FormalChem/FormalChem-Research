import Stage7CClosure.Assembly
import Stage7CClosure.TailInputs
import Stage7CClosure.TailBounds

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

namespace Dyad

def Input.slab (w : Input) : TailSlabData :=
  ⟨w.cut, damping, if w.left = 0 then .zeroEndpoint (scale w.right) (w.charge / 2^100)
      else .posEndpoint (scale w.left) (scale w.right) (w.charge / 2^100)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem same_slabs : spec.tailSlabs = inputs.map Input.slab := by decide +kernel

theorem rights : inputs.all (fun w => decide (0 < w.right)) = true := by decide +kernel

set_option exponentiation.threshold 1024
theorem scale_val (n : ℕ) : (scale n : ℝ) = val (n * 2^321) := by
  norm_num [scale, val, D]
  ring

theorem scale_pos {n : ℕ} (h : 0 < n) : 0 < val (n * 2^321) := by
  rw [← scale_val]
  unfold scale
  positivity

theorem den_val (w : Input) : (((w.charge : ℚ) / 2^100 : ℚ) : ℝ) = val w.den := by
  norm_num [Input.den, val, D]
  ring

theorem slab_sound {w : Input} (hc : w.check = true) (hr : 0 < w.right) :
    slabBound w.slab := by
  simp only [Input.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hv,hc⟩ := hc
  by_cases hl : w.left = 0
  · rw [ite_eq_left hl] at hc
    simp only [slabBound, Input.slab, ite_eq_left hl, scale_val, den_val, Rat.cast_natCast]
    exact ((zero_cost w.b w.cut hv).weaken hc).2
  · rw [ite_eq_right hl] at hc
    simp only [slabBound, Input.slab, ite_eq_right hl, scale_val, den_val, Rat.cast_natCast]
    exact ((pos_cost w.a w.b w.cut (scale_pos (Nat.pos_of_ne_zero hl)) (scale_pos hr) hv).weaken hc).2

end Dyad

theorem tail_checks : TailChecks := by
  intro sl hs
  rw [Dyad.same_slabs] at hs
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact Dyad.slab_sound (List.all_eq_true.mp Dyad.all_checks w hw)
    (of_decide_eq_true (List.all_eq_true.mp Dyad.rights w hw))

theorem tail_unconditional : ∀ sl ∈ spec.tailSlabs, S7TailSlabSpecBoundOK certificate sl :=
  tail tail_checks

end Stage7C
