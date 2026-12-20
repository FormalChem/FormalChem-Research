import Stage7CClosure.TailBounds
import Stage7CClosure.InteriorEval

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option exponentiation.threshold 1024

theorem fast_exp {x : ℝ} {a : ℕ} (hx : Lo x a) : Up (Real.exp (-x)) (fast a) := by
  unfold fast
  split
  · rename_i h
    simpa only [decay, ite_eq_left h] using hx.exp
  split
  · refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [val, div_self dpos.ne']
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.nonneg)
  let t := val a / 1024
  have ht : 0 ≤ t := div_nonneg (nn a) (by norm_num)
  have h0 : Up (Real.exp (-t)) (up (D*D*1024) (D*1024+a)) := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity : 0 < t+1) (Real.add_one_le_exp t)).trans ?_
    have hd := dpos
    have hu := up_spec (D*D*1024) (D*1024+a) (by push_cast; positivity)
    generalize up (D*D*1024) (D*1024+a) = q at hu ⊢
    push_cast at hu
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    unfold t val
    field_simp
    linarith only [hu]
  have hs := (sq_exp h0 10).2
  rw [show t * 2^10 = val a by unfold t; ring] at hs
  exact ⟨(Real.exp_pos _).le,(Real.exp_le_exp.mpr (neg_le_neg hx)).trans hs⟩

theorem short_up (a b c : ℕ) (ha : 0 < val a) (hb : 0 < val b)
    (hc : 0 < lowMul (4*piLo) c) :
    Up (posTailSpecBound certificate (val a) (val b) (val c)) (shortCost a b c) := by
  have hh := pi4_lo.mul (exact_lo c)
  have hp : 0 < val (lowMul (4*piLo) c) := div_pos (Nat.cast_pos.mpr hc) dpos
  rw [posTailSpecBound, inv_mul_eq_div]
  unfold shortCost
  refine Up.div (Up.add ?_ ?_) (exact_lo a) ha
  · refine herm_up _
      (fun i => s6Pi32 (rateE i) * Real.exp (-(rateE i * val c^2 / 2)))
      (fun j => s6Pi32 (rateE j) * val b^3 * Real.exp (-(rateE j * val a^2 * val c^2 / 2)))
      (fun i j => s6Pi32 (min (rateE i) (rateE j * val b^2)) *
        Real.exp (-(rateE i * rateE j * val a^2 / (rateE i + rateE j * val b^2) * val c^2 / 2)))
      rfl ?_ ?_ ?_ ?_ ?_ ?_
    · intro i k
      erw [s6HermPos_some_none, mul_comm _ (s6PolyBound _), mul_assoc]
      rfl
    · intro j k
      erw [s6HermPos_none_some, mul_comm _ (s6PolyBound _), mul_assoc]
      rfl
    · intro i j k q
      erw [s6HermPos_some_some, mul_comm _ (s6PolyBound _), mul_assoc]
      rfl
    · intro i
      exact (pref_up i).mul (fast_exp (half_lo ((p_lo i).mul (exact_lo c).two)))
    · intro j
      exact ((pref_up j).mul (exact_up b).three).mul
        (fast_exp (half_lo (((p_lo j).mul (exact_lo a).two).mul (exact_lo c).two)))
    · intro i j
      have hd : 0 < rateE i + rateE j * val b^2 :=
        add_pos_of_pos_of_nonneg (certificate.p_pos i)
          (mul_nonneg (certificate.p_pos j).le (sq_nonneg _))
      have h := (((p_lo i).mul (p_lo j)).mul (exact_lo a).two).div
        ((p_up i).add ((p_up j).mul (exact_up b).two)) hd
      exact (min_pref i j hb).mul (fast_exp (half_lo (h.mul (exact_lo c).two)))
  · refine yuk_up _ rfl ?_ ?_ ?_
    · intro i
      erw [s6YukPos_some_none, neg_mul]
      exact ((y_up i).two.div hh hp).mul (fast_exp ((y_lo i).mul (exact_lo c)))
    · intro j
      erw [s6YukPos_none_some, neg_mul]
      exact (((y_up j).mul (exact_up b)).two.div hh hp).mul
        (fast_exp (((y_lo j).mul (exact_lo a)).mul (exact_lo c)))
    · intro i j
      erw [s6YukPos_some_some, neg_mul]
      exact (((y_up i).mul ((y_up j).mul (exact_up b)).two).div pi4_lo pi4_pos).mul
        (fast_exp (((y_lo i).min ((y_lo j).mul (exact_lo a))).mul (exact_lo c)))

theorem block_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (F : Option ι → Option ι → ℝ)
    {a t u : ℝ} (ha : 0 < a) (ht : a < t) (h : ∀ i j, |K 1 t u i j| ≤ F i j) :
    cBlockReal B K 1 t u ≤ a⁻¹ * ∑ i, ∑ j, cBlockAbsWeight B i j * F i j := by
  refine (le_abs_self _).trans ((abs_cBlockReal_le B K (ha.trans ht)).trans ?_)
  refine mul_le_mul (inv_anti₀ ha ht.le) ?_ ?_ (inv_pos.mpr ha).le
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h i j) (cBlockAbsWeight_nonneg _ _ _)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (cBlockAbsWeight_nonneg _ _ _) (abs_nonneg _)

theorem kernel_le (cs : ComplexCertSpec) {a b c t u : ℝ}
    (ha : 0 < a) (ht : a < t) (ht' : t ≤ b) (hc : 0 < c) (hu : c ≤ u) :
    complexOffDiagKernel cs 1 t u ≤ posTailSpecBound cs a b c := by
  rw [complexOffDiagKernel, posTailSpecBound, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add
    (Finset.sum_le_sum fun i _ => block_le (cs.E i) _ _ ha ht
      (hermiteEntry6_abs_le_pos ha ht ht' hc hu))
    (Finset.sum_le_sum fun i _ => block_le (cs.Y i) _ _ ha ht
      (yukawaEntry6_abs_le_pos ha ht ht' hc hu))

end Stage7C.Dyad
