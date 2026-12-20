import AllNCubicMoments

namespace RefinedBMV.AllNCubic
open Set

noncomputable section

/-- Order-k derivative at zero of exp((B−εu)s)L(s)^d. -/
def gapMoment (k d : ℕ) (B ε u : ℝ) :=
  (k.descFactorial d:ℝ) * cubeMean d (fun t => (B-ε*t)^(k-d)) u

theorem gapMoment_nonneg {B ε u : ℝ} {k d : ℕ} (he : 0 ≤ ε) (h : 0 ≤ B-ε*(u+d)) :
    0 ≤ gapMoment k d B ε u := by
  apply mul_nonneg (Nat.cast_nonneg _)
  conv_lhs => rw [← cubeMean_const d 0 u]
  apply cubeMean_mono d continuous_const (by fun_prop)
  intro x hx
  exact pow_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hx.2 he]) _

/-- One additional coupled coordinate pays ε+B/(k−d), uniformly in the common d coordinates. -/
theorem gapMoment_raise {k d : ℕ} (hd : d < k) {B ε u : ℝ} (he : 0 ≤ ε) (hu : 0 ≤ u)
    (hbase : 0 < B-ε*(u+(d+1:ℕ))) :
    gapMoment k d B ε u ≤ (ε+B/((k-d:ℕ):ℝ))*gapMoment k (d+1) B ε u := by
  let j := k-(d+1)
  have hj : j+1 = k-d := by dsimp [j]; omega
  have hcast : ((j:ℝ)+1) = (k-d:ℕ) := by exact_mod_cast hj
  have hk' : 0 < ((k-d:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k-d)
  have hpow : cubeMean d (fun x => (B-ε*x)^(k-d)) u ≤
      (B+((k-d:ℕ):ℝ)*ε)*cubeMean (d+1) (fun x => (B-ε*x)^j) u := by
    rw [cubeMean_add_dim,← cubeMean_scale]
    apply cubeMean_mono d (by fun_prop)
      (continuous_const.mul (cubeMean_continuous (by fun_prop) 1))
    intro x hx
    have hhi : ε ≤ B-ε*x := by
      push_cast at hbase
      nlinarith [mul_le_mul_of_nonneg_left hx.2 he]
    have hb : 0 < B-ε*x := by
      push_cast at hbase
      nlinarith [mul_le_mul_of_nonneg_left hx.2 he]
    have ht := raise_integral_degree j hb he hhi
    rw [hj,hcast] at ht
    have eqMean : cubeMean 1 (fun t => ((B-ε*x)-ε*t)^j) 0 =
        cubeMean 1 (fun t => (B-ε*t)^j) x := by
      simp only [cubeMean,zero_add]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show B-ε*x-ε*t = B-ε*(x+t) by ring]
    rw [eqMean] at ht
    have hm : 0 ≤ cubeMean 1 (fun t => (B-ε*t)^j) x := by
      conv_lhs => rw [← cubeMean_const 1 0 x]
      apply cubeMean_mono 1 continuous_const (by fun_prop)
      intro t ht'
      apply pow_nonneg
      push_cast at hbase ht'
      nlinarith [mul_le_mul_of_nonneg_left ht'.2 he,mul_le_mul_of_nonneg_left hx.2 he]
    apply ht.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he (hu.trans hx.1)]) hm
  have hf := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) (k.descFactorial d))
  apply hf.trans_eq
  unfold gapMoment
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  dsimp only [j]
  field_simp [hk'.ne']
  ring

/-- Repeat the one-dimensional estimate using the smallest denominator along the raise. -/
theorem gapMoment_raise_to {k d t : ℕ} (ht : t ≤ d) (hd : d ≤ k) {B ε u : ℝ}
    (he : 0 ≤ ε) (hu : 0 ≤ u) (hb : 0 < B-ε*(u+d)) :
    gapMoment k t B ε u ≤ (ε+B/((k-d+1:ℕ):ℝ))^(d-t)*gapMoment k d B ε u := by
  let R := ε+B/((k-d+1:ℕ):ℝ)
  have hB : 0 ≤ B := by nlinarith [mul_nonneg he (add_nonneg hu (Nat.cast_nonneg (α := ℝ) d))]
  have hr : 0 ≤ R := add_nonneg he (div_nonneg hB (by positivity))
  have aux (j : ℕ) (hj : j ≤ d) : gapMoment k (d-j) B ε u ≤ R^j*gapMoment k d B ε u := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ha : d-(j+1)+1 = d-j := by omega
      have hle : ((d-j:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d j
      have hl : 0 < B-ε*(u+((d-(j+1)+1:ℕ):ℝ)) := by
        rw [ha]
        nlinarith [mul_le_mul_of_nonneg_left hle he]
      have hh := gapMoment_raise (k := k) (d := d-(j+1)) (by omega) he hu hl
      rw [ha] at hh
      have hden : (k-d+1:ℕ) ≤ k-(d-(j+1)) := by omega
      have hR : ε+B/((k-(d-(j+1)):ℕ):ℝ) ≤ R := by
        dsimp only [R]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hB (by positivity) (by exact_mod_cast hden))
      have hm := gapMoment_nonneg (k := k) (d := d-j) (B := B) (u := u) he
        (by rw [← ha]; exact hl.le)
      exact hh.trans <| (mul_le_mul_of_nonneg_right hR hm).trans <|
        (mul_le_mul_of_nonneg_left (ih (by omega)) hr).trans_eq (by rw [pow_succ']; ring)
  simpa only [Nat.sub_sub_self ht] using aux (d-t) (Nat.sub_le ..)

theorem shift_gapMoment_le {B A ε u v ρ : ℝ} {k d : ℕ}
    (hpos : ∀ x ∈ Icc 0 (d:ℝ), 0 ≤ A-ε*(v+x))
    (hgap : ∀ x ∈ Icc 0 (d:ℝ), A-ε*(v+x) ≤ ρ*(B-ε*(u+x))) :
    gapMoment k d A ε v ≤ ρ^(k-d)*gapMoment k d B ε u := by
  unfold gapMoment
  have h (w X : ℝ) :
      cubeMean d (fun t => (X-ε*t)^(k-d)) w = cubeMean d (fun t => (X-ε*(w+t))^(k-d)) 0 := by
    simpa only [zero_add,add_zero,add_comm] using cubeMean_shift d (fun t => (X-ε*t)^(k-d)) 0 w
  rw [h v A,h u B]
  rw [← mul_assoc, mul_comm (ρ^(k-d)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← cubeMean_scale]
  apply cubeMean_mono d (by fun_prop) (by fun_prop)
  intro x hx
  simp only [zero_add] at hx
  simpa only [mul_pow] using pow_le_pow_left₀ (hpos x hx) (hgap x hx) (k-d)

end
end RefinedBMV.AllNCubic
