module

public import FormalChemResearch.UniversalIonization.Radial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization.Certificate
open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r : X → ℝ} {d : Data}

theorem product_square (f : X → ℝ) : 0 ≤ ∫ z, f z.1 * f z.2 ∂μ.prod μ := by
  rw [integral_prod_mul]
  exact mul_self_nonneg _

theorem remainder_positive (hr : Measurable r) (hi : Integrable r μ)
    (hc : ∀ p ∈ d.modes, 0 ≤ p.1) :
    Integrable (fun z => remainder d (r z.1) (r z.2)) (μ.prod μ) ∧
    0 ≤ ∫ z, remainder d (r z.1) (r z.2) ∂μ.prod μ := by
  unfold remainder
  generalize d.modes = xs at *
  induction xs with
  | nil => simp [harmonic]
  | cons q xs ih =>
    obtain ⟨c,w⟩ := q
    have hn : (0:ℝ) ≤ c := by exact_mod_cast hc (c,w) (List.mem_cons_self ..)
    obtain ⟨hj,hp⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    let C := fun x => r x * cos (w*log (r x))
    let S := fun x => r x * sin (w*log (r x))
    have ic : Integrable C μ := by
      apply hi.norm.mono' (by unfold C; fun_prop)
      filter_upwards with x
      unfold C
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (w*log (r x)))
    have is : Integrable S μ := by
      apply hi.norm.mono' (by unfold S; fun_prop)
      filter_upwards with x
      unfold S
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_sin_le_one (w*log (r x)))
    have he (x y : X) :
        r x*r y*harmonic (log (r x)-log (r y)) ((c,w)::xs) =
        c*(C x*C y + S x*S y) +
          r x*r y*harmonic (log (r x)-log (r y)) xs := by
      rw [harmonic, mul_sub (w : ℝ), cos_sub]
      unfold C S
      ring
    simp_rw [he]
    have ia := ((ic.mul_prod ic).add (is.mul_prod is)).const_mul (c : ℝ)
    simp only [Pi.add_apply] at ia
    refine ⟨ia.add hj, ?_⟩
    rw [integral_add ia hj, integral_const_mul, integral_add (ic.mul_prod ic) (is.mul_prod is)]
    exact add_nonneg (mul_nonneg hn (add_nonneg (product_square C) (product_square S))) hp

def pair (k : ℕ) (r : X → ℝ) (z : X × X) :=
  (r z.1^(k+2)+r z.2^(k+2))/(2*max (r z.1) (r z.2)^k)

theorem moment_bound (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hi : Integrable r μ)
    (hs : Integrable (fun x => r x ^ 2) μ) (hc : ∀ q ∈ d.modes, 0 ≤ q.1)
    (hk : (d.κ : ℝ) ≤ 1) {k : ℕ} (hb : d.b = (k : ℚ)+1)
    (h : ∀ u, 0 ≤ u → 0 ≤ witness d u) :
    d.κ * (∫ x, r x ^ 2 ∂μ) ≤ ∫ z, pair k r z ∂μ.prod μ := by
  have hle (x y : X) : r x^(k+2) ≤ r x^2*max (r x) (r y)^k := by
    rw [pow_add, mul_comm]
    gcongr
    · exact hn x
    · exact le_max_left _ _
  have hp : Integrable (pair k r) (μ.prod μ) := by
    apply ((hs.comp_fst μ).add (hs.comp_snd μ)).mono' (by apply Measurable.aestronglyMeasurable; unfold pair; fun_prop)
    filter_upwards with z
    have ha := hn z.1
    have hb' := hn z.2
    simp only [pair, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (by positivity)]
    rcases (show 0 ≤ 2*max (r z.1) (r z.2)^k by positivity).eq_or_lt with he | he
    · rw [← he, div_zero]; positivity
    apply (div_le_iff₀ he).mpr
    have ht := hle z.2 z.1
    rw [max_comm] at ht
    linarith only [hle z.1 z.2, ht, pow_nonneg ha (k+2), pow_nonneg hb' (k+2)]
  obtain ⟨hj,hj0⟩ := remainder_positive hr hi hc
  have ha := hs.mul_prod (integrable_const (μ := μ) (1 : ℝ))
  have hy := (integrable_const (μ := μ) (1 : ℝ)).mul_prod hs
  have hu := (ha.add hy).const_mul ((d.κ : ℝ)/2)
  simp only [Pi.add_apply] at hu
  have hm := integral_mono (hj.add hu) hp (fun z => by
    simp only [Pi.add_apply, pair, mul_one, one_mul]
    convert pair_power h hk hb _ _ (hn z.1) (hn z.2) using 1
    ring)
  simp only [Pi.add_apply] at hm
  rw [integral_add hj hu, integral_const_mul, integral_add ha hy,
    integral_prod_mul (fun x => r x ^ 2) (fun _ : X => 1),
    integral_prod_mul (fun _ : X => 1) (fun x => r x ^ 2)] at hm
  simp at hm
  linarith only [hm,hj0]

end UniversalIonization.Certificate
