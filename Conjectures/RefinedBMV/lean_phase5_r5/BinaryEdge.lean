import BinaryKernel
import BinaryIdentity
import WalkBridge

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror Matrix
noncomputable section
set_option maxHeartbeats 1200000

theorem delta_scale (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (u : Fin 4 → ℝ)
    (hu : ∀ i, 0 ≤ u i) :
    deltaKernel n 4 (fun i => a * u i) = a ^ n * deltaKernel n 4 u := by
  have hp : (a ^ (4 : ℕ)) ^ ((n:ℝ) / (4 : ℕ)) = a ^ n := by
    rw [← Real.rpow_natCast_mul ha, show ((4 : ℕ) : ℝ) * ((n:ℝ)/(4 : ℕ)) = n by norm_num; ring,
      Real.rpow_natCast]
  have hh (c : Fin 4 → ℕ) (hc : c ∈ compositions n 4) :
      ∏ j, (a * u j) ^ c j = a ^ n * ∏ j, u j ^ c j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      mem_compositions.mp hc]
  simp only [deltaKernel, kappaKernel, Finset.sum_congr rfl hh, ← Finset.mul_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.mul_rpow (pow_nonneg ha _) (Finset.prod_nonneg fun i _ => hu i), hp]
  ring

private theorem scaled_delta (n : ℕ) (t : ℝ) (v : Fin 4 → ℝ) :
    edgeScale ((n:ℝ)-1) t * deltaKernel n 4 v =
    6 * ((t^4-1)^3 * homog n v) - edgeScale ((n:ℝ)-1) t *
      (∏ i, v i) ^ ((n:ℝ)/(4 : ℕ)) := by
  rw [deltaKernel, mul_sub]
  congr 1
  change edgeScale _ _ * (((compositions n 4).card : ℝ)⁻¹ * homog n v) = _
  have h : edgeScale ((n:ℝ)-1) t = 6 * ((compositions n 4).card : ℝ) * (t^4-1)^3 := by
    rw [choose3, edgeScale]
    ring
  rw [h]
  have := compositions_card_ne_zero n 4 (by decide)
  field_simp

theorem binary_forms (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let M := (n:ℝ)-1
    let b := t^4
    edgeScale M t * deltaKernel n 4 ![1,1,1,b] = firstForm M t (t^n) ∧
    edgeScale M t * deltaKernel n 4 ![1,1,b,b] = middleForm M t (t^n) ∧
    edgeScale M t * deltaKernel n 4 ![1,b,b,b] = lastForm M t (t^n) := by
  have hh := binary_homog n (t^4)
  have hp (j : ℕ) : ((t^4)^j) ^ ((n:ℝ)/(4 : ℕ)) = (t^n)^j := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ t^4),
      ← Real.rpow_natCast_mul ht.le, ← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hn : (t^4)^n = (t^n)^4 := pow_right_comm _ _ _
  dsimp only
  rw [scaled_delta, scaled_delta, scaled_delta, hh.1, hh.2.1, hh.2.2]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul]
  rw [show (t^4 : ℝ) ^ ((n:ℝ)/(4 : ℕ)) = t^n by simpa using hp 1,
    ← sq, hp 2, show (t^4)^2 * t^4 = (t^4)^3 by ring, hp 3]
  simp only [firstForm, middleForm, lastForm, pow_add, hn, pow_one]
  exact ⟨by ring, by ring, by ring⟩

def GoodPair (n : ℕ) (a b : ℝ) : Prop :=
  let p := deltaKernel n 4 ![a,a,a,b]
  let q := deltaKernel n 4 ![a,a,b,b]
  let r := deltaKernel n 4 ![a,b,b,b]
  0 < p ∧ 0 < 4*p*r - q^2

theorem pair_unit (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    GoodPair n 1 (Real.exp s ^ 4) := by
  have hm : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have h := binary_strict_exp hs hm
  have ht := Real.exp_pos s
  have h1 := Real.one_lt_exp_iff.mpr hs
  have he : 0 < edgeScale ((n : ℝ)-1) (Real.exp s) := by
    have : 0 < Real.exp s ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ h1 (by decide))
    unfold edgeScale
    positivity
  dsimp only at h
  obtain ⟨e,f,g⟩ := binary_forms n ht
  rw [sub_add_cancel, Real.exp_nat_mul, ← e, ← f, ← g] at h
  refine ⟨pos_of_mul_pos_right h.1 he.le, ?_⟩
  apply pos_of_mul_pos_right _ (sq_nonneg (edgeScale ((n:ℝ)-1) (Real.exp s)))
  convert h.2 using 1
  ring

theorem pair_lt (n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    GoodPair n a b := by
  let s := Real.log (b/a) / 4
  have h : 1 < b/a := (one_lt_div ha).mpr hab
  have hs : 0 < s := div_pos (Real.log_pos h) (by norm_num)
  have he : Real.exp s ^ 4 = b/a := by
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*s = Real.log (b/a) by unfold s; norm_num; ring,
      Real.exp_log (by linarith)]
  have hu := pair_unit n hn hs
  rw [he] at hu
  have h1 := delta_scale n a ha.le ![1,1,1,b/a] (by intro i; fin_cases i <;> simp; linarith)
  have h2 := delta_scale n a ha.le ![1,1,b/a,b/a] (by intro i; fin_cases i <;> simp <;> linarith)
  have h3 := delta_scale n a ha.le ![1,b/a,b/a,b/a] (by intro i; fin_cases i <;> simp <;> linarith)
  rw [show (fun i => a * ![1,1,1,b/a] i) = ![a,a,a,b] by
    funext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha.ne']] at h1
  rw [show (fun i => a * ![1,1,b/a,b/a] i) = ![a,a,b,b] by
    funext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha.ne']] at h2
  rw [show (fun i => a * ![1,b/a,b/a,b/a] i) = ![a,b,b,b] by
    funext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha.ne']] at h3
  unfold GoodPair at *
  dsimp only at *
  rw [h1,h2,h3]
  refine ⟨mul_pos (by positivity) hu.1, ?_⟩
  convert mul_pos (sq_pos_of_pos (pow_pos ha n)) hu.2 using 1
  ring

theorem binary_pair (n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : GoodPair n a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact pair_lt n hn ha h
  obtain ⟨hp, hq⟩ := pair_lt n hn hb h
  have hrev (x y z w : ℝ) :
      deltaKernel n 4 ![x,y,z,w] = deltaKernel n 4 ![w,z,y,x] := by
    rw [← Phase5R3.deltaKernel_perm n 4 ![x,y,z,w] Fin.revPerm]
    congr 1; funext i; fin_cases i <;> rfl
  have hr : 0 < deltaKernel n 4 ![b,a,a,a] := by
    apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 4) hp).le
    exact lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hq)
  unfold GoodPair
  dsimp only
  rw [hrev a a a b, hrev a a b b, hrev a b b b]
  exact ⟨hr, by simpa only [mul_right_comm (4:ℝ) (deltaKernel n 4 ![b,b,b,a])] using hq⟩

def edgeForm (p q r x y : ℝ) := p*x^2 + q*x*y + r*y^2

theorem edgeForm_pos {p q r x y : ℝ} (hp : 0 < p) (hd : 0 < 4*p*r-q^2)
    (h : x ≠ 0 ∨ y ≠ 0) : 0 < edgeForm p q r x y := by
  have eq : 4*p*edgeForm p q r x y = (2*p*x+q*y)^2 + (4*p*r-q^2)*y^2 := by
    unfold edgeForm; ring
  apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 4) hp).le
  rw [eq]
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    simp only [hy, mul_zero, add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

theorem binary_edge_posDef {n : ℕ} (hn : 1 ≤ n) {a : V}
    (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    {B : B3} (hB : ∀ i j, i ≠ j → B i j ≠ 0) : (edgeM (slots n a) B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (edgeM (slots n a) B)ᴴ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [edgeM]
  intro v hv
  let W := slots n a
  let E := fun i j => edge B i j *
    edgeForm (W i i i j) (W i i j j) (W i j j j) (v i) (v j)
  have hp (i j : Idx) (hij : i ≠ j) (h : v i ≠ 0 ∨ v j ≠ 0) : 0 < E i j := by
    have ht := binary_pair n hn (ha i) (ha j) (hi.ne hij)
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hB i j hij))) (edgeForm_pos ht.1 ht.2 h)
  have hl (i j : Idx) (hij : i ≠ j) : 0 ≤ E i j := by
    by_cases h : v i ≠ 0 ∨ v j ≠ 0
    · exact (hp i j hij h).le
    push Not at h
    simp [E, edgeForm, h]
  have e : star v ⬝ᵥ (edgeM (slots n a) B *ᵥ v) = E 0 1 + E 0 2 + E 1 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, E, edgeForm, W, edgeM]
    ring
  rw [e]
  have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i <;> simp [h]
  apply add_pos_of_pos_of_nonneg _ (hl 1 2 (by decide))
  rcases hnz with h | h | h
  · exact add_pos_of_pos_of_nonneg (hp 0 1 (by decide) (.inl h)) (hl 0 2 (by decide))
  · exact add_pos_of_pos_of_nonneg (hp 0 1 (by decide) (.inr h)) (hl 0 2 (by decide))
  · exact add_pos_of_nonneg_of_pos (hl 0 1 (by decide)) (hp 0 2 (by decide) (.inr h))

end
end RefinedBMV.Phase5R5
