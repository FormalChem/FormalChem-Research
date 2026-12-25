module

public import FormalChemResearch.UniversalIonization.PositiveKernel

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization.Certificate
open Real

variable {d : Data}

/-- Use r,t themselves in the cubic problem and their square roots in the
quadratic problem. Both then have the same positive definite remainder. -/
def remainder (d : Data) (r t : ℝ) :=
  r*t*harmonic (log r - log t) d.modes

theorem symmetric_remainder (r t : ℝ) : remainder d r t = remainder d t r := by
  unfold remainder
  rw [mul_comm r, ← harmonic_abs, abs_sub_comm, harmonic_abs]

theorem radial_pair (h : ∀ u, 0 ≤ u → 0 ≤ witness d u) (hk : (d.κ : ℝ) ≤ 1)
    (r t : ℝ) (ht : 0 ≤ t) (hle : t ≤ r) :
    remainder d r t + d.κ*(r^2+t^2)/2 ≤
      (r^2 + r*t*exp (-d.b*(log r - log t)))/2 := by
  rcases ht.eq_or_lt with h0 | hp
  · subst t
    simp only [remainder, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, zero_add]
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg r) hk
  have hr' := hp.trans_le hle
  have hw := h (log r - log t) (sub_nonneg.mpr (log_le_log hp hle))
  rw [witness, exp_sub, exp_log hp, exp_log hr', neg_sub, exp_sub, exp_log hp, exp_log hr'] at hw
  have hm := mul_nonneg (mul_pos hr' hp).le hw
  rw [mul_sub, mul_add, mul_sub, show r*t*((1-(d.κ : ℝ))/2*(r/t)) =
    (1-(d.κ : ℝ))/2*r^2 by field_simp, show r*t*((d.κ : ℝ)/2*(t/r)) =
      (d.κ : ℝ)/2*t^2 by field_simp] at hm
  unfold remainder
  linarith only [hm]

theorem pair_power (h : ∀ u, 0 ≤ u → 0 ≤ witness d u) (hk : (d.κ : ℝ) ≤ 1)
    {k : ℕ} (hb : d.b = (k : ℚ)+1) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    remainder d r t + d.κ*(r^2+t^2)/2 ≤ (r^(k+2)+t^(k+2))/(2*max r t ^ k) := by
  suffices hs : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      remainder d a b + d.κ*(a^2+b^2)/2 ≤ (a^(k+2)+b^(k+2))/(2*a^k) by
    rcases le_total t r with h' | h'
    · rw [max_eq_left h']; exact hs r t ht h'
    · rw [max_eq_right h', symmetric_remainder, add_comm (r^2), add_comm (r^(k+2))]
      exact hs t r hr h'
  intro a b hb0 hba
  have ha := hb0.trans hba
  refine (radial_pair h hk a b hb0 hba).trans ?_
  rcases ha.eq_or_lt with he | hp
  · have h0 := hb0.antisymm (hba.trans he.ge)
    subst a b
    simp
  rcases hb0.eq_or_lt with he | hp'
  · subst b
    simp only [mul_zero, zero_mul, add_zero, zero_pow (by omega : k+2 ≠ 0), pow_add]
    exact le_of_eq (by field_simp)
  have hpow : exp (-(d.b : ℝ)*(log a-log b)) = (b/a)^(k+1) := by
    rw [hb, neg_mul, ← mul_neg, neg_sub]
    push_cast
    rw [← Nat.cast_succ, Real.exp_nat_mul, exp_sub, exp_log hp, exp_log hp']
  rw [hpow, div_pow, pow_succ, pow_add, pow_add]
  exact le_of_eq (by field_simp; ring)

theorem quadratic_form {ι : Type*} [Fintype ι] (r p : ι → ℝ)
    (hc : ∀ q ∈ d.modes, 0 ≤ q.1) :
    0 ≤ ∑ i, ∑ j, p i*p j*remainder d (r i) (r j) := by
  unfold remainder
  generalize d.modes = xs at *
  induction xs with
  | nil => simp [harmonic]
  | cons q xs ih =>
    obtain ⟨c,w⟩ := q
    have hn : (0:ℝ) ≤ c := by exact_mod_cast hc (c,w) (List.mem_cons_self ..)
    let C := fun i => p i * r i * cos (w*log (r i))
    let S := fun i => p i * r i * sin (w*log (r i))
    have he (i j : ι) :
        p i*p j*(r i*r j*harmonic (log (r i)-log (r j)) ((c,w)::xs)) =
        c*(C i*C j + S i*S j) +
          p i*p j*(r i*r j*harmonic (log (r i)-log (r j)) xs) := by
      rw [harmonic, mul_sub (w : ℝ), cos_sub]
      unfold C S
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact add_nonneg (mul_nonneg hn (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
      (ih fun q hq => hc q (List.mem_cons_of_mem _ hq))

/-- Radial energy inequality for arbitrary finite positive atomic measures.
For k = 2 use the square roots of the physical radii. -/
theorem radial_bound {ι : Type*} [Fintype ι] (r p : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ q ∈ d.modes, 0 ≤ q.1) (hk : (d.κ : ℝ) ≤ 1)
    {k : ℕ} (hb : d.b = (k : ℚ)+1) (h : ∀ u, 0 ≤ u → 0 ≤ witness d u) :
    d.κ * (∑ i, p i) * (∑ i, p i*r i^2) ≤
      ∑ i, ∑ j, p i*p j*((r i^(k+2)+r j^(k+2))/(2*max (r i) (r j)^k)) := by
  have hq := quadratic_form r p hc
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (pair_power h hk hb _ _ (hr i) (hr j))
      (mul_nonneg (hp i) (hp j)))
  have he (i j : ι) :
      p i*p j*(remainder d (r i) (r j)+d.κ*(r i^2+r j^2)/2) =
      p i*p j*remainder d (r i) (r j) + d.κ/2*((p i*r i^2)*p j + p i*(p j*r j^2)) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  linarith only [hq]

end UniversalIonization.Certificate
