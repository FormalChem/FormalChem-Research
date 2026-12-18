import FirstExit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def diagR (b : Fin d → ℝ) : Mat d := diagonal (Complex.ofReal ∘ b)
def mask (s : ℝ) (b : Fin d → ℝ) : Mat d :=
  diagR (fun i => if |b i| < s then 1 else 0)
def clipX (s : ℝ) (b : Fin d → ℝ) (X : Mat d) := mask s b * X * mask s b
def clipB (s : ℝ) (b : Fin d → ℝ) := diagR (fun i => if |b i| < s then b i else 0)
def ramp (s x : ℝ) := min (max (4/s * |x| - 1) 0) 1
def cutoff (s : ℝ) (b : Fin d → ℝ) := diagR (ramp s ∘ b)
def pairSize (b : Fin d → ℝ) (i j : Fin d) := max |b i| |b j|
def band (s : ℝ) (x : ℝ) : Prop := s/4 ≤ x ∧ x < s
instance (s x : ℝ) : Decidable (band s x) := by unfold band; infer_instance

def shellSq (s : ℝ) (b : Fin d → ℝ) (X : Mat d) : ℝ :=
  ∑ i, ∑ j, if band s (pairSize b i j) then ‖X i j‖^2 * (b j - b i)^2 else 0

def scaledSq (q : ℕ) (b : Fin d → ℝ) (X : Mat d) (i j : Fin d) :=
  ‖X i j‖^2 * (b j - b i)^2 * (pairSize b i j)^q

def below (q : ℕ) (s : ℝ) (b : Fin d → ℝ) (X : Mat d) :=
  ∑ i, ∑ j, if pairSize b i j < s then scaledSq q b X i j else 0

variable {s : ℝ} (b : Fin d → ℝ) (X : Mat d)

theorem shellSq_nonneg (s : ℝ) : 0 ≤ shellSq s b X := by
  unfold shellSq
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem below_nonneg (q : ℕ) (s : ℝ) : 0 ≤ below q s b X := by
  unfold below scaledSq pairSize
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem shell_overlap (q : ℕ) (hs : 0 < s) :
    s^q * shellSq s b X ≤ 4^q * (below q s b X - below q (s/4) b X) := by
  simp only [shellSq, below, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : pairSize b i j < s/4
  · have h' : pairSize b i j < s := by linarith
    simp [band, h, h', not_le.mpr h]
  by_cases h' : pairSize b i j < s
  · have ht := le_of_not_gt h
    rw [ite_eq_left (show band s (pairSize b i j) from ⟨ht, h'⟩), ite_eq_left h', ite_eq_right h,
      sub_zero, scaledSq, mul_left_comm (4^q : ℝ), ← mul_pow (4 : ℝ) (pairSize b i j), mul_comm (s^q)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (show s ≤ 4 * pairSize b i j by linarith) q) (by positivity)
  simp [band, h, h']

theorem diagR_herm : (diagR b).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    unfold IsSelfAdjoint
    ext i
    simp)

theorem diagR_comm (c : Fin d → ℝ) : diagR b * diagR c = diagR c * diagR b := by
  simp [diagR, diagonal_mul_diagonal, mul_comm]

theorem mask_bound (s : ℝ) : ‖mask s b‖ ≤ 1 := by
  rw [mask, diagR, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [Function.comp_apply, Complex.norm_real]
  split <;> simp

theorem compl_bound (s : ℝ) : ‖(1 : Mat d) - mask s b‖ ≤ 1 := by
  rw [mask, diagR, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [Function.comp_apply]
  split <;> simp

theorem clipB_bound (hs : 0 < s) : ‖clipB s b‖ ≤ s := by
  rw [clipB, diagR, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hs.le]
  intro i
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  split
  · exact le_of_lt (by assumption)
  exact (abs_zero.trans_le hs.le)

theorem clipX_bound (hX : ‖X‖ ≤ 1) (s : ℝ) : ‖clipX s b X‖ ≤ 1 := by
  have h : ‖mask s b * X‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (mask_bound _ _)).trans hX)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans (mask_bound _ _))

theorem clipX_herm (hX : X.IsHermitian) (s : ℝ) : (clipX s b X).IsHermitian := by
  have hp : (mask s b).IsHermitian := diagR_herm _
  change (clipX s b X)ᴴ = _
  simp only [clipX, Matrix.conjTranspose_mul, hp.eq, hX.eq, mul_assoc]

theorem clipX_entry (s : ℝ) (i j : Fin d) :
    clipX s b X i j = if pairSize b i j < s then X i j else 0 := by
  simp only [clipX, mask, diagR, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Function.comp_apply, pairSize, max_lt_iff]
  split_ifs <;> simp_all

theorem bracket_entry (i j : Fin d) :
    bracket X (diagR b) i j = X i j * ((b j - b i : ℝ) : ℂ) := by
  simp [bracket, diagR, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_sub, mul_comm]

theorem clip_bracket (s : ℝ) :
    bracket (clipX s b X) (clipB s b) = clipX s b (bracket X (diagR b)) := by
  ext i j
  unfold clipB
  rw [bracket_entry, clipX_entry, clipX_entry, bracket_entry]
  simp only [pairSize, max_lt_iff]
  split
  · rename_i h
    simp [h.1, h.2]
  · simp

theorem ramp_range (s x : ℝ) : 0 ≤ ramp s x ∧ ramp s x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem ramp_low (hs : 0 < s) (x : ℝ) (hx : |x| < s/4) : ramp s x = 0 := by
  have h : 4/s * |x| ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
  simp [ramp, max_eq_right (sub_nonpos.mpr h)]

theorem ramp_high (hs : 0 < s) (x : ℝ) (hx : s/2 ≤ |x|) : ramp s x = 1 := by
  have h : 2 ≤ 4/s * |x| := by rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  exact min_eq_right ((show 1 ≤ 4/s * |x| - 1 by linarith).trans (le_max_left _ _))

theorem ramp_lipschitz (hs : 0 < s) (x y : ℝ) :
    |ramp s x - ramp s y| ≤ 4/s * |x - y| := by
  have ht := abs_min_sub_min_le_max (max (4/s*|x|-1) 0) 1 (max (4/s*|y|-1) 0) 1
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max (4/s*|x|-1) 0 - max (4/s*|y|-1) 0))] at ht
  refine ht.trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4/s)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)

theorem cutoff_compl (hs : 0 < s) :
    cutoff s b * (1 - mask (s/2) b) * cutoff s b = 1 - mask (s/2) b := by
  unfold cutoff mask diagR
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Function.comp_apply]
  by_cases h : |b i| < s/2
  · simp [h]
  · simp [h, ramp_high hs _ (le_of_not_gt h)]

theorem crossing_bound (hs' : 0 < s) :
    hs (cutoff s b * clipX s b X - clipX s b X * cutoff s b) ≤
      4/s * Real.sqrt (shellSq s b X) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs_sq, mul_pow, Real.sq_sqrt (shellSq_nonneg _ _ _)]
  unfold shellSq
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have eq : (cutoff s b * clipX s b X - clipX s b X * cutoff s b) i j =
      (((ramp s (b i) - ramp s (b j) : ℝ) : ℂ)) * clipX s b X i j := by
    simp [cutoff, diagR, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_sub, mul_comm]
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, clipX_entry]
  by_cases h : pairSize b i j < s
  · rw [ite_eq_left h]
    by_cases hl : pairSize b i j < s/4
    · obtain ⟨hi,hj⟩ := max_lt_iff.mp hl
      simp [ramp_low hs' _ hi, ramp_low hs' _ hj, band, not_le.mpr hl]
    rw [ite_eq_left (show band s (pairSize b i j) from ⟨le_of_not_gt hl, h⟩)]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (ramp_lipschitz hs' _ _) (norm_nonneg (X i j))) 2).trans_eq ?_
    rw [abs_sub_comm, mul_pow, mul_pow, sq_abs]
    ring
  simp [h, band]

theorem charge_bound (hs' : 0 < s) :
    hs (cutoff s b * clipX s b (bracket X (diagR b))) ≤ Real.sqrt (shellSq s b X) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs_sq, Real.sq_sqrt (shellSq_nonneg _ _ _)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [cutoff, diagR, diagonal_mul, Function.comp_apply, Function.comp_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ramp_range _ _).1, clipX_entry, bracket_entry]
  by_cases h : pairSize b i j < s
  · rw [ite_eq_left h]
    by_cases hl : pairSize b i j < s/4
    · simp [ramp_low hs' _ (max_lt_iff.mp hl).1, band, not_le.mpr hl]
    rw [ite_eq_left (show band s (pairSize b i j) from ⟨le_of_not_gt hl, h⟩)]
    refine (pow_le_pow_left₀ (mul_nonneg (ramp_range _ _).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (ramp_range _ _).2) 2).trans_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp [h, band]

theorem shell_arc (hX : X.IsHermitian) (hn : ‖X‖ ≤ 1) (hs' : 0 < s) :
    Arc s (Real.sqrt (shellSq s b X)) (cutoff s b) (clipB s b) (clipX s b X) :=
  ⟨hs', Real.sqrt_nonneg _, diagR_herm _, diagR_herm _, clipX_herm _ _ hX _,
   clipB_bound _ hs', clipX_bound _ _ hn _, diagR_comm _ _, crossing_bound _ _ hs'⟩

theorem shell_mark (hX : X.IsHermitian) (hn : ‖X‖ ≤ 1) (hs' : 0 < s) :
    EndMark s (Real.sqrt (shellSq s b X)) (cutoff s b) (clipX s b (bracket X (diagR b))) := by
  refine ⟨?_, ?_, charge_bound b X hs'⟩
  · rw [← clip_bracket]
    have hb : (clipB s b).IsHermitian := diagR_herm _
    simp [bracket, Matrix.conjTranspose_mul, (clipX_herm b X hX s).eq, hb.eq]
  · rw [← clip_bracket, bracket, two_mul]
    have h := clipX_bound b X hn s
    have ht := clipB_bound b hs'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans ht)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans ht)

theorem clipX_nested (hs' : 0 < s) :
    mask (s/2) b * clipX s b X * mask (s/2) b = clipX (s/2) b X := by
  change clipX (s/2) b (clipX s b X) = _
  ext i j
  rw [clipX_entry, clipX_entry, clipX_entry]
  split
  · rename_i h
    rw [ite_eq_left (by linarith)]
  rfl

end
end RefinedBMV.Phase5R3
