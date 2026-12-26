module

public import FormalChemResearch.RefinedBMV.Certificates.IntervalCode

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Finite
open Radix
noncomputable section

def upperError (r : ℝ) (n k : ℕ) :=
  enclosure r (n*k) true - denominator*(r^n)^k

theorem error_bounds {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 25 ≤ n) (k : ℕ) :
    0 ≤ upperError r n k ∧ upperError r n k ≤
      enclosure r (n*k) true - enclosure r (n*k) false := by
  obtain ⟨hl,hu⟩ := enclosure_bound hr hn k
  exact ⟨sub_nonneg.mpr hu,sub_le_sub_left hl _⟩

def leftPart (f : ℕ → ℝ) : Weight := fun u => f (u/10%10+u%10)
def rightPart (f : ℕ → ℝ) : Weight := fun u => f (u%10)

set_option maxHeartbeats 2500000 in
theorem left_nonneg (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) {L M R : ℝ}
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hr : 0 ≤ R) (i : Fin 6) :
    0 ≤ row (scale (leftPart f) L M R) i := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  fin_cases i
  · have e : row (scale (leftPart f) L M R) 0 =
        f 5*((M^3)*R*(3*M + R)) +
        f 4*(L*(M^2)*((M - R)^2)) +
        f 3*((L^2)*M*((M - R)^2)) +
        f 2*((L^3)*((M - R)^2)) +
        f 1*((L^4)*(M + 3*R)) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (leftPart f) L M R) 1 =
        f 5*(3*(M^2)*(R^2)*(M + R)) +
        f 4*(2*L*M*R*((M - R)^2)) +
        f 3*((L^2)*((M - R)^2)*(M + R)) +
        f 2*(2*(L^3)*((M - R)^2)) +
        f 1*(3*(L^4)*(M + R)) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (leftPart f) L M R) 2 =
        f 5*(M*(R^3)*(M + 3*R)) +
        f 4*(L*(R^2)*((M - R)^2)) +
        f 3*((L^2)*R*((M - R)^2)) +
        f 2*((L^3)*((M - R)^2)) +
        f 1*((L^4)*(3*M + R)) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (leftPart f) L M R) 3 =
        f 5*((M^2)*R*(3*(M^2) + 2*M*R + (R^2))) +
        f 4*(L*M*((M - R)^2)*(3*M + 2*R)) +
        f 3*((L^2)*((M - R)^2)*(2*M + 3*R)) +
        f 2*((L^3)*((M^2) + 2*M*R + 3*(R^2))) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (leftPart f) L M R) 4 =
        f 5*(M*(R^2)*((M^2) + 2*M*R + 3*(R^2))) +
        f 4*(L*R*((M - R)^2)*(2*M + 3*R)) +
        f 3*((L^2)*((M - R)^2)*(3*M + 2*R)) +
        f 2*((L^3)*(3*(M^2) + 2*M*R + (R^2))) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (leftPart f) L M R) 5 =
        f 5*(M*R*(M + R)*((M^2) + (R^2))) +
        f 4*(L*((M - R)^2)*(3*(M^2) + 4*M*R + 3*(R^2))) +
        f 3*((L^2)*(M + R)*((M^2) + (R^2))) := by
      norm_num [row,scale,leftPart]
      ring
    refine le_trans ?_ e.ge
    positivity

set_option maxHeartbeats 2500000 in
theorem right_nonneg (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) {L M R : ℝ}
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hr : 0 ≤ R) (i : Fin 6) :
    0 ≤ row (scale (rightPart f) L M R) i := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  fin_cases i
  · have e : row (scale (rightPart f) L M R) 0 =
        f 0*(L*M*(L + M)*((L^2) + (M^2))) +
        f 1*(R*((L - M)^2)*(3*(L^2) + 4*L*M + 3*(M^2))) +
        f 2*((R^2)*(L + M)*((L^2) + (M^2))) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (rightPart f) L M R) 1 =
        f 0*((L^2)*M*(3*(L^2) + 2*L*M + (M^2))) +
        f 1*(L*R*((L - M)^2)*(3*L + 2*M)) +
        f 2*((R^2)*((L - M)^2)*(2*L + 3*M)) +
        f 3*((R^3)*((L^2) + 2*L*M + 3*(M^2))) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (rightPart f) L M R) 2 =
        f 0*((L^3)*M*(3*L + M)) +
        f 1*((L^2)*R*((L - M)^2)) +
        f 2*(L*(R^2)*((L - M)^2)) +
        f 3*((R^3)*((L - M)^2)) +
        f 4*((R^4)*(L + 3*M)) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (rightPart f) L M R) 3 =
        f 0*(L*(M^2)*((L^2) + 2*L*M + 3*(M^2))) +
        f 1*(M*R*((L - M)^2)*(2*L + 3*M)) +
        f 2*((R^2)*((L - M)^2)*(3*L + 2*M)) +
        f 3*((R^3)*(3*(L^2) + 2*L*M + (M^2))) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (rightPart f) L M R) 4 =
        f 0*(3*(L^2)*(M^2)*(L + M)) +
        f 1*(2*L*M*R*((L - M)^2)) +
        f 2*((R^2)*((L - M)^2)*(L + M)) +
        f 3*(2*(R^3)*((L - M)^2)) +
        f 4*(3*(R^4)*(L + M)) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity
  · have e : row (scale (rightPart f) L M R) 5 =
        f 0*(L*(M^3)*(L + 3*M)) +
        f 1*((M^2)*R*((L - M)^2)) +
        f 2*(M*(R^2)*((L - M)^2)) +
        f 3*((R^3)*((L - M)^2)) +
        f 4*((R^4)*(3*L + M)) := by
      norm_num [row,scale,rightPart]
      ring
    refine le_trans ?_ e.ge
    positivity

def corrected (n : ℕ) (r z : ℝ) (u : ℕ) :=
  let j := u/10%10+u%10
  let k := u%10
  (denominator:ℝ)^2 * unscaled n r z u - ((n+4).choose 4:ℝ) * denominator *
    (upperError r n j * (z^n)^k + (r^n)^j * upperError z n k)

set_option maxHeartbeats 3000000 in
theorem corrected_le {r z L M R : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hR : 0 ≤ R) {n : ℕ} (hn : 25 ≤ n) (i : Fin 6) :
    row (scale (corrected n r z) L M R) i ≤
      (denominator:ℝ)^2 * row (scale (unscaled n r z) L M R) i := by
  have hp : 0 ≤ z := by linarith
  have hq : 0 ≤ r := by linarith
  have e :
      row (scale (corrected n r z) L M R) i =
      (denominator:ℝ)^2 * row (scale (unscaled n r z) L M R) i -
      ((n+4).choose 4:ℝ) * denominator *
        (row (scale (leftPart (upperError r n)) L M (R*z^n)) i +
        row (scale (rightPart (upperError z n)) L (M*r^n) (R*r^n)) i) := by
    fin_cases i <;> norm_num [row,scale,corrected,leftPart,rightPart] <;> ring
  rw [e]
  exact sub_le_self _ (mul_nonneg (by positivity) (add_nonneg
    (left_nonneg _ (fun k => (error_bounds hr hn k).1) hl hm (by positivity) _)
    (right_nonneg _ (fun k => (error_bounds hz hn k).1) hl (by positivity) (by positivity) _)))

def negative : Fin 6 → ℕ → Bool
  | 0, u => u == 131 || u == 221 || u == 311
  | 1, u => u == 122 || u == 212 || u == 221 || u == 311
  | 2, u => u == 113 || u == 212 || u == 311
  | 3, u => u == 122 || u == 131 || u == 212 || u == 221
  | 4, u => u == 113 || u == 122 || u == 212 || u == 221
  | 5, u => u == 113 || u == 122 || u == 131

def width (a : ℝ) (m : ℕ) := enclosure a m true - enclosure a m false

def adjusted (n : ℕ) (r z : ℝ) (i : Fin 6) (u : ℕ) :=
  compareWeight n r z u true + if negative i u then
    ((n+4).choose 4:ℝ)*width r (n*(u/10%10+u%10))*width z (n*(u%10)) else 0

theorem correction_identity (n : ℕ) (r z : ℝ) (u : ℕ) :
    corrected n r z u = compareWeight n r z u true +
      ((n+4).choose 4:ℝ) * upperError r n (u/10%10+u%10) * upperError z n (u%10) := by
  simp only [corrected,compareWeight,envelope,unscaled,upperError,↓reduceIte]
  ring

theorem adjusted_rel {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) {n : ℕ} (hn : 25 ≤ n)
    (i : Fin 6) (u : ℕ) :
    if negative i u then corrected n r z u ≤ adjusted n r z i u
    else adjusted n r z i u ≤ corrected n r z u := by
  obtain ⟨p,l⟩ := error_bounds hr hn (u/10%10+u%10)
  obtain ⟨q,h⟩ := error_bounds hz hn (u%10)
  rw [adjusted,correction_identity]
  split
  · exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left l (by positivity)) h q
      (mul_nonneg (by positivity) (p.trans l)))
  · exact add_le_add le_rfl (by positivity)

set_option maxHeartbeats 3000000 in
theorem adjusted_le {r z L M R : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hR : 0 ≤ R) {n : ℕ} (hn : 25 ≤ n) (i : Fin 6) :
    row (scale (adjusted n r z i) L M R) i ≤
      (denominator:ℝ)^2 * row (scale (unscaled n r z) L M R) i := by
  refine le_trans ?_ (corrected_le hr hz hl hm hR hn i)
  have h (u : ℕ) :
      if negative i u then scale (corrected n r z) L M R u ≤ scale (adjusted n r z i) L M R u
      else scale (adjusted n r z i) L M R u ≤ scale (corrected n r z) L M R u := by
    have e := adjusted_rel hr hz hn i u
    unfold scale
    split at e <;> simp only [*,Bool.false_eq_true,↓reduceIte] <;> gcongr
  have pos (u : ℕ) (he : negative i u = false) :
      scale (adjusted n r z i) L M R u ≤ scale (corrected n r z) L M R u := by
    simpa only [he,Bool.false_eq_true,↓reduceIte] using h u
  have neg (u : ℕ) (he : negative i u = true) :
      scale (corrected n r z) L M R u ≤ scale (adjusted n r z i) L M R u := by
    simpa only [he,↓reduceIte] using h u
  fin_cases i <;> simp only [row] <;> gcongr <;> (first | apply pos | apply neg) <;> decide

end
end FormalChemResearch.RefinedBMV.Finite
