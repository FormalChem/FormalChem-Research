import Coeffs122_210
import Direct

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem eval122_210 (f : Format) (i : Coord) (w : Payload)
    (d : Form × Form × Form) (s v u : ℝ) :
    quintic f i (grid122_210 w d) s v u =
      row122 (orderedScale f i d .c210 (w.val f i) s v u) := by
  simp [quintic, grid122_210, row122, orderedScale, atOrder, Payload.val, Weights.scale, Form.val]
  ring

theorem sound122_210 {n : ℕ} (h : Accept n .c210 grid122_210) :
    Checked n .c210 row122 := by
  obtain ⟨f,p,h⟩ := h
  intro i hi g s v w hs hv hw
  have he := slot_sound f i hi _ _ h s v w hs hv hw
  rw [eval122_210] at he
  have eq : ∀ a : Form, a.val f i = a.val g i := by
    intro a
    induction a <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, eq] using he

end RefinedBMV.Phase7H
