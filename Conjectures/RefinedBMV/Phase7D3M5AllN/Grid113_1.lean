import Coeffs113_1
import Direct

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem eval113_1 (f : Format) (i : Coord) (w : Payload)
    (d : Form × Form × Form) (s v u : ℝ) :
    quintic f i (grid113_1 w d) s v u =
      row113 (orderedScale f i d .second (w.val f i) s v u) := by
  simp [quintic, grid113_1, row113, orderedScale, atOrder, Payload.val, Weights.scale, Form.val]
  ring

theorem sound113_1 {n : ℕ} (h : Accept n .second grid113_1) :
    Checked n .second row113 := by
  obtain ⟨f,p,h⟩ := h
  intro i hi g s v w hs hv hw
  have he := slot_sound f i hi _ _ h s v w hs hv hw
  rw [eval113_1] at he
  have eq : ∀ a : Form, a.val f i = a.val g i := by
    intro a
    induction a <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, eq] using he

end RefinedBMV.Phase7H
