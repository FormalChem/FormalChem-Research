import GapScale
import Direct

namespace RefinedBMV.Phase7H

theorem aligned_sound {n : ℕ} {r : Weights → ℝ} {g : Payload → Form × Form × Form → Grid}
    (ev : ∀ f i W d s v u, quintic f i (g W d) s v u =
      r (orderedScale f i d .c102 (W.val f i) s v u))
    (h : AcceptAligned n g) : Checked n .c102 r := by
  obtain ⟨l,f,p,hl,h⟩ := h
  intro i hi a s v u hs hv hu
  have hL : 0 < (l : ℝ) := by exact_mod_cast hl
  have he := slot_sound f i hi _ _ h s (v/l) u hs (by positivity) hu
  rw [ev] at he
  have eq : ∀ z : Form, z.val f i = z.val a i := by
    intro z
    induction z <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, atOrder, aligned, Form.val, eq, mul_assoc,
    mul_div_cancel₀ _ hL.ne'] using he

end RefinedBMV.Phase7H
