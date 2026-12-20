import Stage7CClosure.TailRow0
import Stage7CClosure.TailRow1
import Stage7CClosure.TailRow2
import Stage7CClosure.TailRow3
import Stage7CClosure.TailRow4
import Stage7CClosure.TailRow5
import Stage7CClosure.TailRow6
import Stage7CClosure.TailRow7
import Stage7CClosure.TailTranscendentals
import Stage7CClosure.SmallCommon

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6

theorem matrix_ok : each rowOK 8 = true := by
  simp only [each, row0, row1, row2, row3, row4, row5, row6, row7, Bool.and_true]

theorem Up.weaken {x : ℝ} {a b : ℕ} (h : Up x a) (hab : a ≤ b) : Up x b :=
  ⟨h.1,h.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) dpos.le)⟩

set_option exponentiation.threshold 1024
theorem mag_up {n : ℕ} {r : Row} {i : ℕ}
    (hr : each (fun j => decide (r.wt j * 2^600 ≤ (mag r j)^2)) n = true) (hi : i < n) :
    Up ‖r.coord i‖ (mag r i) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true (each_lt hr hi))
  refine ⟨norm_nonneg _, (sq_le_sq₀ (norm_nonneg _) (nn _)).mp ?_⟩
  rw [Row.coord_sq, val, div_pow, div_le_div_iff₀ (by positivity) (pow_pos dpos _)]
  norm_num [D] at h ⊢
  linarith only [h]

def slot {ι : Type} (ix : ι → ℕ) : Option ι → ℕ
  | none => 0
  | some i => ix i + 1

theorem gram_up {ι : Type} [Fintype ι] {bs : List Block} {n : ℕ} (ix : ι → ℕ)
    (h : rootsOK n bs = true) (i j : Option ι) (hi : slot ix i < n) (hj : slot ix j < n) :
    Up (∑ b : Fin bs.length, cBlockAbsWeight (decode ix (block bs b.val)) i j)
      (gram bs (slot ix i) (slot ix j)) := by
  unfold gram
  apply Up.sum
  intro b
  let B := block bs b.val
  have hb := List.all_eq_true.mp h B (block_in bs b)
  change Up (∑ l : Fin B.rows.length,
    ‖(decode ix B).coeff l i‖ * ‖(decode ix B).coeff l j‖) _
  apply Up.sum
  intro l
  let r := row B l.val
  have hr := List.all_eq_true.mp hb r (row_in B l)
  have hh (u : Option ι) (hu : slot ix u < n) :
      Up ‖(decode ix B).coeff l u‖ (mag r (slot ix u)) := by
    have he : (decode ix B).coeff l u = r.coord (slot ix u) := by cases u <;> rfl
    rw [he]
    exact mag_up hr hu
  exact (hh i hi).mul (hh j hj)

def E (i j : Option EI) := ∑ b, cBlockAbsWeight (certificate.E b) i j
def Y (i j : Option (Fin 14)) := ∑ b, cBlockAbsWeight (certificate.Y b) i j

theorem e_slot (i : Option EI) : slot eIndex i < 57 := by
  cases i <;> simp only [slot,eIndex] <;> omega

theorem y_slot (i : Option (Fin 14)) : slot Fin.val i < 15 := by
  cases i <;> simp only [slot] <;> omega

theorem e_up (i j : Option EI) : Up (E i j) (gram blocksE (slot eIndex i) (slot eIndex j)) :=
  gram_up eIndex rootsE i j (e_slot i) (e_slot j)

theorem y_weight_up (i j : Option (Fin 14)) : Up (Y i j) (gy (slot Fin.val i) (slot Fin.val j)) :=
  (gram_up Fin.val rootsY i j (y_slot i) (y_slot j)).weaken
    (of_decide_eq_true (each_lt (each_lt gy_ok (y_slot i)) (y_slot j)))

theorem e_symm (i j : Option EI) : E i j = E j i := by
  unfold E cBlockAbsWeight
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

def colW (i : Fin 8) := ∑ k : Fin 7, E (some (i,k)) none * s6PolyBound k.val
def matW (i j : Fin 8) := ∑ k : Fin 7, ∑ l : Fin 7,
  E (some (i,k)) (some (j,l)) * s6PolyBound (k.val+l.val)

theorem col_up (i : Fin 8) : Up (colW i) (ec i.val) := by
  apply Up.weaken _ (of_decide_eq_true (each_lt column_ok i.isLt))
  unfold colW column
  apply Up.sum
  intro k
  exact (e_up (some (i,k)) none).mul (poly_up (by omega : k.val ≤ 12))

theorem mat_up (i j : Fin 8) : Up (matW i j) (ep i.val j.val) := by
  have h := each_lt (each_lt matrix_ok i.isLt) j.isLt
  apply Up.weaken _ (of_decide_eq_true h)
  unfold matW matrix
  apply Up.sum
  intro k
  apply Up.sum
  intro l
  exact (e_up (some (i,k)) (some (j,l))).mul (poly_up (by omega : k.val + l.val ≤ 12))

end Stage7C.Dyad
