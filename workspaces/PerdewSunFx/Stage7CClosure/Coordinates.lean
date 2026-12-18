import Stage7CClosure.Factors
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Stage7C

theorem total_fin (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

theorem each_lt {f : ℕ → Bool} {n : ℕ} (h : each f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.2
    · exact ih h.1 hl

noncomputable section

def signed (bit v : ℕ) : ℝ := if bit = 0 then (v : ℝ) / 2^52 else -(v : ℝ) / 2^52

def Row.coord (r : Row) (i : ℕ) : ℂ :=
  ⟨signed (limb r.negRe 1 i) (r.x i), signed (limb r.negIm 1 i) (r.y i)⟩

theorem signed_sq (b x : ℕ) : signed b x * signed b x = (x : ℝ)^2 / 2^104 := by
  unfold signed
  split <;> ring

theorem Row.coord_sq (r : Row) (i : ℕ) :
    ‖r.coord i‖ ^ 2 = (r.wt i : ℝ) / 2^104 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coord, signed_sq, wt, Nat.cast_add, Nat.cast_pow, add_div]

theorem Row.coord_le {r : Row} {n i : ℕ} (h : r.norms n = true) (hi : i < n) :
    ‖r.coord i‖ ≤ (r.mag i : ℝ) / 2^52 := by
  have hw : (r.wt i : ℝ) ≤ (r.mag i : ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true (each_lt h hi) : r.wt i ≤ r.mag i ^ 2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [coord_sq, div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_right hw (by positivity)

theorem row_in (b : Block) (l : Fin b.rows.length) : row b l.val ∈ b.rows := by
  simp only [row, List.getElem?_eq_getElem l.isLt, Option.getD_some]
  exact List.getElem_mem _

theorem block_in (bs : List Block) (i : Fin bs.length) : block bs i.val ∈ bs := by
  simp only [block, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  exact List.getElem_mem _

def decodedMass (bs : List Block) : ℝ :=
  ∑ b : Fin bs.length, ∑ l : Fin (block bs b.val).rows.length,
    ‖(row (block bs b.val) l.val).coord 0‖ ^ 2

theorem decodedMass_eq (bs : List Block) : decodedMass bs = (mass bs : ℝ) / 2^104 := by
  simp only [decodedMass, Row.coord_sq, mass, total_fin, div_eq_mul_inv, Finset.sum_mul]

end
end Stage7C
