import Coeffs131_201
import Direct

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem eval131_201 (f : Format) (i : Coord) (w : Payload)
    (d : Form × Form × Form) (s v u : ℝ) :
    quintic f i (grid131_201 w d) s v u =
      row131 (orderedScale f i d .c201 (w.val f i) s v u) := by
  simp [quintic, grid131_201, row131, orderedScale, atOrder, Payload.val, Weights.scale, Form.val]
  ring

theorem sound131_201 {n : ℕ} (h : Accept n .c201 grid131_201) :
    Checked n .c201 row131 := by
  obtain ⟨f,p,h⟩ := h
  intro i hi g s v w hs hv hw
  have he := slot_sound f i hi _ _ h s v w hs hv hw
  rw [eval131_201] at he
  have eq : ∀ a : Form, a.val f i = a.val g i := by
    intro a
    induction a <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, eq] using he

end RefinedBMV.Phase7H
