module

public import FormalChemResearch.RefinedBMV.MatrixReduction

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Complex
open scoped ComplexOrder ComplexConjugate
noncomputable section

def digit : Fin 3 → ℕ
  | 0 => 100
  | 1 => 10
  | 2 => 1

def walks (B : Mat 3) (w : Weight) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
    (w (digit i + digit j + digit k + digit l + digit m) : ℂ) *
      (B i j * B j k * B k l * B l m * B m i)

private theorem diagonal_real {B : Mat 3} (hb : B.PosSemidef) (i : Fin 3) :
    ((B i i).re : ℂ) = B i i :=
  Complex.ext rfl (Complex.nonneg_iff.mp hb.diag_nonneg).2

private theorem double_phase (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  apply Complex.ext <;> simp
  ring

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem walks_identity {B : Mat 3} (hb : B.PosSemidef) {w : Weight}
    (ha : w 500 = 0) (hc : w 050 = 0) (hd : w 005 = 0) :
    walks B w = ((5 * orbit w (B 0 0).re (B 1 1).re (B 2 2).re
      (normSq (B 1 2)) (normSq (B 0 2)) (normSq (B 0 1))
      (B 0 1 * B 1 2 * B 2 0).re : ℝ) : ℂ) := by
  unfold walks orbit
  simp only [Fin.sum_univ_three, digit, Nat.reduceAdd, ha, hc, hd, ofReal_zero, zero_mul]
  push_cast
  simp only [diagonal_real hb, double_phase, ← Complex.mul_conj, map_mul,
    ← Complex.star_def, hb.isHermitian.apply]
  ring

theorem walks_of_charts {B : Mat 3} (hb : B.PosSemidef) {w : Weight}
    (ha : w 500 = 0) (hc : w 050 = 0) (hd : w 005 = 0)
    (hw : ∀ i, 0 ≤ w i) {g : Gaps} (cert : ∀ q i, ChartBound g w q i) :
    0 ≤ (walks B w).re := by
  rw [walks_identity hb ha hc hd, ofReal_re]
  exact mul_nonneg (by norm_num) (psd_orbit_of_charts hw cert hb)

end
end FormalChemResearch.RefinedBMV
