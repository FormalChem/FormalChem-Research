import Mathlib.Analysis.Real.Pi.Bounds
import Stage7CClosure.GeneralLength
import Stage7CClosure.GeneralScreening

noncomputable section
namespace Stage7C.General
open PerdewSunSchurPSD6 Full Dyad
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def sumY (s : Bool) (b : Block) (j : ℕ) :=
  Full.gram s b 0 (j+1) + Signed.isum (fun i => Full.gram s b (i+1) (j+1)) 14

def absY (b : Block) (j : ℕ) :=
  lengthBound (sumY false b j) (sumY true b j) * 2^248

def columnN (j : ℕ) := total (fun b => absY (block blocksY b) j) blocksY.length

def singleN := total (fun j => mul (columnN j) (cube (y j))) 14
def extraN := total (fun i => total (fun j =>
  mul (gy (i+1) (j+1)) (Dyad.div (sq (sq (y j))) (y i))) 14) 14

theorem single_checked : singleN ≤ 322500 * D := by decide +kernel
theorem extra_checked : extraN ≤ 6492000000 * D := by decide +kernel

def yf (t : ℝ) := field blocksY (Fin.val : YI → ℕ) t

theorem columnY (t : ℝ) (j : YI) :
    Up |∑ i : Option YI, yf t i j| (columnN j.val) := by
  unfold yf field Full.matrix
  rw [Finset.sum_comm]
  refine ⟨abs_nonneg _, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  unfold columnN
  suffices h : ∀ b : Block, Up |∑ i : Option YI, entry b (slot Fin.val i) (j.val+1) t| (absY b j.val) from
    (Up.sum (g := fun b => absY (block blocksY b) j.val) (fun b : Fin blocksY.length => h (block blocksY b.val))).2
  intro b
  refine ⟨abs_nonneg _,?_⟩
  let θ := (b.freq : ℝ)/8 * Real.log t
  have he : (∑ i : Option YI, entry b (slot Fin.val i) (j.val+1) t) =
      (Real.cos θ * (sumY false b j.val : ℝ) - Real.sin θ * (sumY true b j.val : ℝ))/2^104 := by
    rw [Fintype.sum_option]
    simp only [slot,entry,sumY,Signed.isum_fin,Int.cast_add,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_div,θ]
    ring
  rw [he]
  exact projected_bound θ _ _

theorem column_sum {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (∑ i : Option YI, ∑ j : YI, yf t i j * correction t u j) ≤ 25700*(u*t^3) := by
  have h : (∑ j : YI, |∑ i : Option YI, yf t i j| * rateY j^3) ≤ 322500 := by
    have hv := (Up.sum (g := fun j => mul (columnN j) (cube (y j))) (fun j : YI =>
      (columnY t j).mul (y_up j).three)).weaken single_checked
    simpa only [nat_val,Nat.cast_ofNat] using hv.2
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ u*t^3/(4*Real.pi))) ?_)
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (le_abs_self _).trans (by
      rw [abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (correction_le ht hu j) (abs_nonneg _))
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hz : 0 ≤ u*t^3 := by positivity
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d2.le hz,hz]

theorem extra_sum {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (∑ i : YI, ∑ j : YI, yf t (some i) j * extra t u i j) ≤ 541000000*(u*t^4) := by
  have h : (∑ i : YI, ∑ j : YI, Y (some i) (some j) * (rateY j^4 / rateY i)) ≤ 6492000000 := by
    suffices h : Up (∑ i : YI, ∑ j : YI, Y (some i) (some j) * (rateY j^4 / rateY i)) extraN by
      simpa only [nat_val,Nat.cast_ofNat] using (h.weaken extra_checked).2
    unfold extraN
    refine Up.sum fun i => Up.sum fun j => (y_weight_up _ _).mul ?_
    rw [show rateY j^4 = (rateY j^2)^2 by ring]
    exact (y_up j).two.two.div (y_lo i) (by rw [y_eq]; exact certificate.y_pos i)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ u*t^4/(4*Real.pi))) ?_)
  · simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (show |yf t (some i) j| ≤ Y (some i) (some j) from field_abs _ _ _ _ _)
      (extra_le ht hu i j) (abs_nonneg _) (y_weight_up _ _).1
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (show 0 ≤ u*t^4 by positivity)]

theorem y_le_all {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    u * (t * (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u)) ≤
    (∑ i : Option YI, shape u i * (yCoeff t i / (4*Real.pi))) * t^2 +
      25700*(u*t^3) + 541000000*(u*t^4) := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u) =
    ∑ b : Fin blocksY.length, cBlockRealNonDirect (decode Fin.val (block blocksY b.val))
      (yukawaEntry6 rateY) 1 t u by rfl,matrix_eq _ _ _ ht]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (le_refl _) (column_sum ht hu)) (extra_sum ht hu))
  have hd (i : Option YI) (j : YI) :
      u*(field blocksY Fin.val t i j*yukawaEntry6 rateY 1 t u i (some j)) =
        shape u i * (field blocksY Fin.val t i j * rateY j^2 / (4*Real.pi))*t^2 +
        yf t i j * correction t u j + yf t i j * i.elim 0 (fun k => extra t u k j) := by
    rw [mul_left_comm,expand_y ht hu]
    unfold yModel yf
    ring
  simp only [Finset.mul_sum,hd,Finset.sum_add_distrib,yCoeff,Finset.sum_div,Finset.sum_mul]
  conv_lhs => rhs; rw [Fintype.sum_option]
  simp only [Option.elim,mul_zero,Finset.sum_const_zero,zero_add]

end Stage7C.General
