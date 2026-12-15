import Coeffs221_021
import Direct

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem eval221_021 (f : Format) (i : Coord) (w : Payload)
    (d : Form × Form × Form) (s v u : ℝ) :
    quintic f i (grid221_021 w d) s v u =
      row221 (orderedScale f i d .c021 (w.val f i) s v u) := by
  simp [quintic, grid221_021, row221, orderedScale, atOrder, Payload.val, Weights.scale, Form.val]
  ring

theorem sound221_021 {n : ℕ} (h : Accept n .c021 grid221_021) :
    Checked n .c021 row221 := by
  obtain ⟨f,p,h⟩ := h
  intro i hi g s v w hs hv hw
  have he := slot_sound f i hi _ _ h s v w hs hv hw
  rw [eval221_021] at he
  have eq : ∀ a : Form, a.val f i = a.val g i := by
    intro a
    induction a <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, eq] using he

end RefinedBMV.Phase7H
