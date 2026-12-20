import DyadicShells
import ShellStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


variable (b : Fin d → ℝ) (X : Mat d)

private theorem supported (s : ℝ) : clipX s b X * mask s b = clipX s b X := by
  ext i j
  rw [mask, diagR, mul_diagonal, Function.comp_apply]
  change clipX s b X i j * _ = clipX s b X i j
  rw [clipX_entry]
  split
  · rename_i h
    simp [(max_lt_iff.mp h).2]
  simp

private theorem clipB_same {s t : ℝ} (ht : t ≤ s) :
    mask t b * clipB s b = clipB t b := by
  unfold mask clipB diagR
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : |b i| < t
  · simp [h, h.trans_le ht]
  simp [h]

private theorem restricted_letters {s t : ℝ} (ht : t ≤ s) (u : List Bool)
    (T : Mat d) (hT : T * mask t b = T) :
    T * letters (clipX t b X) (clipB s b) u = T * letters (clipX t b X) (clipB t b) u := by
  induction u generalizing T with
  | nil => rfl
  | cons a u ih =>
    cases a
    · simp only [letters_cons, Bool.false_eq_true, ite_false, ← mul_assoc]
      apply ih
      rw [mul_assoc, supported]
    · have hb : T * clipB s b = T * clipB t b := by
        calc
          _ = T * mask t b * clipB s b := by rw [hT]
          _ = _ := by rw [mul_assoc, clipB_same b ht]
      simp only [letters_cons, ite_true, ← mul_assoc, hb]
      apply ih
      have he : clipB t b * mask t b = mask t b * clipB t b := diagR_comm _ _
      rw [mul_assoc, he, clipB_same b le_rfl]

def cutTrace (s : ℝ) (u v : List Bool) :=
  let C := clipX s b (bracket X (diagR b))
  marked C (clipX s b X) C (clipX s b X) (clipB s b) u v

private theorem cutTrace_step (hX : X.IsHermitian) (hx : ‖X‖ ≤ 1)
    (u v : List Bool) (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n) {s : ℝ} (h : 0 < s) :
    ‖cutTrace b X s u v - cutTrace b X (s/2) u v‖ ≤
      128 * (k : ℝ)^3 * 4^n * (below n s b X - below n (s/4) b X) := by
  have hc := compress_both (shell_arc b X hX hx h) (shell_mark b X hX hx h)
    (mask_bound b (s/2)) (show (mask (s/2) b).IsHermitian from diagR_herm _)
    (diagR_comm _ _) (compl_bound b _) (cutoff_compl b h) u v hk hn
  rw [clipX_nested _ _ h, clipX_nested _ _ h, Real.sq_sqrt (shellSq_nonneg _ _ _)] at hc
  let C := clipX (s/2) b (bracket X (diagR b))
  have ht : s/2 ≤ s := by linarith
  have he : marked C (clipX (s/2) b X) C (clipX (s/2) b X) (clipB s b) u v =
      cutTrace b X (s/2) u v := by
    unfold cutTrace marked
    rw [mul_assoc (C * _), restricted_letters b X ht u C (supported _ _ _),
      restricted_letters b X ht v C (supported _ _ _), ← mul_assoc]
  rw [he] at hc
  refine hc.trans ?_
  rw [mul_assoc (128 * _), mul_assoc (128 * _)]
  exact mul_le_mul_of_nonneg_left (shell_overlap b X n h) (by positivity)

private theorem cutTrace_induction (hX : X.IsHermitian) (hx : ‖X‖ ≤ 1)
    (u v : List Bool) (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n)
    (l : ℕ) (s : ℝ) (h : 0 < s) (hl : ∀ i, b i ≠ 0 → s ≤ 2^l * |b i|) :
    ‖cutTrace b X s u v‖ ≤
      128 * (k : ℝ)^3 * 4^n * (below n s b X + below n (s/2) b X) := by
  induction l generalizing s with
  | zero =>
    have he : clipB s b = 0 := by
      have hf : (fun i => if |b i| < s then b i else 0) = fun _ => 0 := by
        funext i
        by_cases hi : b i = 0
        · simp [hi]
        · have ht : s ≤ |b i| := by simpa using hl i hi
          simp [not_lt.mpr ht]
      rw [clipB, hf]
      simp [diagR, Function.comp_def]
    have hc : clipX s b (bracket X (diagR b)) = 0 := by
      rw [← clip_bracket, he]; simp [bracket]
    have hz : cutTrace b X s u v = 0 := by simp [cutTrace, marked, hc]
    rw [hz, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (below_nonneg _ _ _ _) (below_nonneg _ _ _ _))
  | succ l ih =>
    have h' := ih (s/2) (by positivity) (fun i hi => by
      have := hl i hi
      rw [pow_succ] at this
      linarith)
    rw [show s/2/2 = s/4 by ring] at h'
    have hh := cutTrace_step b X hX hx u v hk hn h
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hh h').trans_eq ?_)
    ring

theorem marked_diag (hX : X.IsHermitian) (hx : ‖X‖ ≤ 1)
    (u v : List Bool) (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n) :
    ‖marked (bracket X (diagR b)) X (bracket X (diagR b)) X (diagR b) u v‖ ≤
      256 * (k : ℝ)^3 * 4^n * ∑ i, ∑ j, scaledSq n b X i j := by
  let s := ‖b‖ + 1
  have hs : 0 < s := by unfold s; positivity
  have hb (i : Fin d) : |b i| < s :=
    (show |b i| ≤ ‖b‖ from norm_le_pi_norm b i).trans_lt (lt_add_one _)
  have hev : ∀ᶠ l : ℕ in atTop, ∀ i, b i ≠ 0 → s ≤ 2^l * |b i| := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : b i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (abs_pos.mpr hi)
    exact (ht.eventually (eventually_ge_atTop s)).mono fun l hl _ => hl
  obtain ⟨l,hl⟩ := hev.exists
  have h := cutTrace_induction b X hX hx u v hk hn l s hs hl
  have he (Y : Mat d) : clipX s b Y = Y := by
    ext i j
    rw [clipX_entry, pairSize, ite_eq_left (max_lt (hb i) (hb j))]
  have he' : clipB s b = diagR b := by simp [clipB, hb]
  simp only [cutTrace, he, he'] at h
  have hl' (t : ℝ) : below n t b X ≤ ∑ i, ∑ j, scaledSq n b X i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · unfold scaledSq pairSize; positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hl' s) (hl' (s/2)))
    (by positivity)).trans_eq ?_)
  ring

theorem marked_all {K B : Mat d} (hK : K.IsHermitian) (hn : ‖K‖ ≤ 1)
    (hB : B.IsHermitian) (k m : ℕ) :
    MarkedBound K B k m (256 * (k : ℝ)^3 * 4^(m-2) * energy m K B hB) := by
  intro u v hk hm
  let U := star hB.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hd : e B = diagR hB.eigenvalues := hB.conjStarAlgAut_star_eigenvectorUnitary
  have hx : (e K).IsHermitian := by
    change star (e K) = e K
    rw [← map_star, show star K = K from hK.eq]
  have hx' : ‖e K‖ ≤ 1 := by
    simpa only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul] using hn
  have hl (l : List Bool) : e (letters K B l) = letters (e K) (e B) l := by
    simp [letters, map_list_prod, List.map_map, Function.comp_def, apply_ite]
  have he (A : Mat d) : (e A).trace = A.trace := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rw [← he]
  simp only [bracket, map_mul, map_sub, hl, hd]
  exact (Complex.abs_re_le_norm _).trans
    (marked_diag hB.eigenvalues (e K) hx hx' u v hk
      (by omega : u.count true + v.count true = m-2))

end
end RefinedBMV.Phase5R3
