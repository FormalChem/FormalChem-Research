module

public import FormalChemResearch.UniversalIonization.Shell.AdaptiveScreening

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Real MeasureTheory
noncomputable section
namespace AtomicIonization.Unconditional.Screening
open Adaptive

def costExponent (δ : ℝ) := 7/3 - δ
def scaleExponent (δ : ℝ) := -1/3 + δ/7
def chargeExponent (δ : ℝ) := 1 - 3*δ/7

theorem exponent_balance (δ : ℝ) (hδ : δ ≤ 2/3) :
    -(scaleExponent δ * 3) = chargeExponent δ ∧
    (scaleExponent δ + costExponent δ)/2 = chargeExponent δ ∧
    (1 - scaleExponent δ)/2 + 2/21 ≤ chargeExponent δ ∧
    5/3 ≤ costExponent δ ∧ 0 ≤ chargeExponent δ := by
  unfold scaleExponent costExponent chargeExponent
  exact ⟨by ring, by ring, by linarith, by linarith, by linarith⟩

theorem gain_over_uniform (δ : ℝ) : chargeExponent δ < 8/9 ↔ 7/27 < δ := by
  unfold chargeExponent
  constructor <;> intro h <;> linarith

theorem root_cost {Z n : ℝ} (hz : 0 < Z) (hn : n ≤ 2*Z) :
    √(Z*n*(4*Z^((4:ℝ)/3))) ≤ 2 * √2 * Z^((5:ℝ)/3) := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ Z*(2*Z)*(4*Z^((4:ℝ)/3)) := by gcongr
    _ = 8*(Z^2 * Z^((4:ℝ)/3)) := by ring
    _ = _ := by
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        ← rpow_mul_natCast hz.le, ← rpow_two, ← rpow_add hz]
      norm_num

theorem discrepancy_budget {Z n B C δ K : ℝ} (hz : 1 ≤ Z) (hn : n ≤ 2*Z)
    (hδ : δ ≤ 2/3) (hs : B ≤ C * Z^(costExponent δ))
    (h : K ≤ B + 4*Z^((4:ℝ)/3) + rate * √(Z*n*(4*Z^((4:ℝ)/3)))) :
    K ≤ K₀ C * Z^(costExponent δ) := by
  have hp : 0 < Z := by linarith
  have hr : 0 ≤ rate := by unfold rate mismatchRate; positivity
  have hκ : 0 ≤ kappa := by unfold kappa; positivity
  have hμ := (exponent_balance δ hδ).2.2.2.1
  have hm := Real.rpow_le_rpow_of_exponent_le hz hμ
  have hl := Real.rpow_le_rpow_of_exponent_le hz (by linarith : (4:ℝ)/3 ≤ costExponent δ)
  calc
    K ≤ C*Z^(costExponent δ) + 4*Z^(costExponent δ) +
        rate * (2*√2*Z^(costExponent δ)) := by
      refine h.trans (add_le_add (add_le_add hs (by gcongr)) ?_)
      exact mul_le_mul_of_nonneg_left ((root_cost hp hn).trans (by gcongr)) hr
    _ = _ := by unfold K₀ kappa; ring

theorem scaled_exterior {Z n K C a δ : ℝ} (hz : 1 ≤ Z) (ha : 0 < a)
    (hδ : δ ≤ 2/3) (hc : 0 ≤ C) (hk : K ≤ K₀ C * Z^(costExponent δ))
    (h : let R := a * Z^(scaleExponent δ)
         n ≤ Z + (1 + 8*sommerfeld/R^3 + field*√(R*K) + √(25*Z/(2*R)))) :
    n ≤ Z + constant a C * Z^(chargeExponent δ) := by
  obtain ⟨ht,hf,hi,_,hα⟩ := exponent_balance δ hδ
  have hp : 0 < Z := by linarith
  have hκ : 0 < K₀ C := by unfold K₀ kappa rate mismatchRate; positivity
  have hfield : 0 ≤ field := by unfold field; positivity
  let R := a * Z^(scaleExponent δ)
  have hr : 0 < R := by unfold R; positivity
  have htail : 8*sommerfeld/R^3 = (8*sommerfeld/a^3)*Z^(chargeExponent δ) := by
    unfold R
    rw [mul_pow, ← rpow_mul_natCast hp.le, ← ht, rpow_neg hp.le]
    norm_num
    ring
  have hmain : √(R*K) ≤ √(a * K₀ C) * Z^(chargeExponent δ) := by
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hr.le)).trans_eq ?_
    rw [show R*(K₀ C * Z^(costExponent δ)) =
      a*K₀ C * (Z^(scaleExponent δ) * Z^(costExponent δ)) by unfold R; ring,
      sqrt_mul (by positivity), ← rpow_add hp, sqrt_eq_rpow (Z ^ _),
      ← rpow_mul hp.le, ← div_eq_mul_one_div, hf]
  have hims : √(25*Z/(2*R)) ≤ √(25/(2*a))*Z^(chargeExponent δ) := by
    have hl := Real.rpow_le_rpow_of_exponent_le hz
      (by linarith only [hi] : (1-scaleExponent δ)/2 ≤ chargeExponent δ)
    rw [show 25*Z/(2*R) = 25/(2*a)*Z^(1-scaleExponent δ) by
          rw [rpow_sub hp, rpow_one]; unfold R; ring,
        sqrt_mul (by positivity), sqrt_eq_rpow (Z ^ _), ← rpow_mul hp.le,
        ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hl (sqrt_nonneg _)
  have hone := one_le_rpow hz hα
  unfold constant
  change n ≤ Z + (1 + 8*sommerfeld/R^3 + field*√(R*K) + √(25*Z/(2*R))) at h
  rw [htail] at h
  linarith only [h, hone, hims, mul_le_mul_of_nonneg_left hmain hfield]

-- B(Z) uses the signed negative trace. Its all-Z estimate is independent
-- of the many-body screening interface below.
structure AdaptiveShellSpectralInput (E : ℕ → ℕ → ℝ) (traceNeg direct : ℕ → ℝ)
    (δ C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ Z : ℕ, 1 ≤ Z →
    Coherent.discrepancy (E Z Z) (traceNeg Z) (direct Z) ≤ C * (Z:ℝ)^(costExponent δ)

-- The base tree does not include Stage 7. Parameterize its E and threshold
-- predicate, and expose the additional continuum inequalities separately.
structure ScreeningInput (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (E : ℕ → ℕ → ℝ)
    (HasEigenLeThreshold : ℕ → ℕ → Prop) (traceNeg direct : ℕ → ℝ) : Prop where
  particleCap : ∀ {Z N : ℕ}, 1 ≤ Z → HasEigenLeThreshold Z N → N ≤ 2*Z
  threshold : ∀ {Z N : ℕ}, 1 ≤ Z → 2 ≤ N → ¬ HasEigenLeThreshold Z N → E Z N = E Z (N-1)
  ground : ∀ {Z N : ℕ}, 1 ≤ Z → Z < N → HasEigenLeThreshold Z N →
    ∃ μ : Measure (Ω N), IsProbabilityMeasure μ ∧
      ∃ h : ConfigurationInput μ Z N (Coherent.discrepancy (E Z Z) (traceNeg Z) (direct Z)),
        ∀ R : ℝ, 0 < R → Nonempty (ExteriorInput μ Z N h.D R)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : ℕ → ℕ → ℝ}
  {HasEigenLeThreshold : ℕ → ℕ → Prop} {traceNeg direct : ℕ → ℝ} {δ C a : ℝ}

theorem constant_pos (ha : 0 < a) (C : ℝ) : 0 < constant a C := by
  unfold constant sommerfeld field
  positivity

theorem adaptive_shell (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct δ C)
    (hδ : 0 < δ ∧ δ ≤ 2/3) (ha : 0 < a)
    (Z N : ℕ) (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + constant a C * (Z:ℝ)^(1 - 3*δ/7) := by
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have hz' : 1 ≤ (Z:ℝ) := by exact_mod_cast hz
  rcases le_or_gt N Z with hn|hn
  · exact (show (N:ℝ) ≤ Z by exact_mod_cast hn).trans
      (le_add_of_nonneg_right (mul_nonneg (constant_pos ha C).le (by positivity)))
  have hcap : (N:ℝ) ≤ 2*Z := by exact_mod_cast state.particleCap hz h
  obtain ⟨μ,hμ,hc,he⟩ := state.ground hz hn h
  let _ := hμ
  have hk := discrepancy_budget hz' hcap hδ.2 (spec.bound Z hz) (discrepancy_estimate hp hc)
  have hr : 0 < a*(Z:ℝ)^(scaleExponent δ) := by positivity
  obtain ⟨hs⟩ := he _ hr
  exact scaled_exterior hz' ha hδ.2 spec.nonneg hk (exterior hr hc.intD hc.coulomb hcap hs)

theorem adaptive_57 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (2/3) C) (ha : 0 < a)
    (Z N : ℕ) (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + constant a C * (Z:ℝ)^((5:ℝ)/7) := by
  simpa only [show 1-3*((2:ℝ)/3)/7 = 5/7 by norm_num] using
    adaptive_shell state spec (by norm_num) ha Z N hz h

theorem adaptive_67 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (1/3) C) (ha : 0 < a)
    (Z N : ℕ) (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + constant a C * (Z:ℝ)^((6:ℝ)/7) := by
  simpa only [show 1-3*((1:ℝ)/3)/7 = 6/7 by norm_num] using
    adaptive_shell state spec (by norm_num) ha Z N hz h

theorem radial_input
    (comparison : ∀ Z : ℕ, 1 ≤ Z →
      Nonempty (Coherent.RadialComparison Z (E Z Z) (traceNeg Z) (direct Z))) :
    AdaptiveShellSpectralInput E traceNeg direct (1/3) Coherent.Cspec where
  nonneg := by norm_num [Coherent.Cspec]
  bound Z hz := by
    obtain ⟨h⟩ := comparison Z hz
    rw [show costExponent (1/3) = 2 by norm_num [costExponent], rpow_two]
    exact Coherent.spectral_bound h

theorem rational_bounds :
    sommerfeld ≤ 499649/5000 ∧ kappa ≤ 7537/2500 ∧ field ≤ 42459/5000 := by
  have hp := pi_gt_d6.le
  have hq := pi_lt_d6.le
  have h₂ : √2 ≤ 141421357/100000000 := sqrt_le_iff.mpr (by norm_num)
  have h₁ : √(16/3) ≤ 230940108/100000000 := sqrt_le_iff.mpr (by norm_num)
  have h₃ : √15 ≤ 387298335/100000000 := sqrt_le_iff.mpr (by norm_num)
  unfold sommerfeld kappa rate mismatchRate field
  refine ⟨?_, ?_, by linarith only [h₁,h₃]⟩
  · calc
      _ ≤ 81/8*(3.141593:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 2*(141421357/100000000)*(1/2+16/(9*(3.141592:ℝ))) := by gcongr
      _ ≤ _ := by norm_num

theorem constant_upper {k u v : ℝ} (ha : 0 < a) (hk : C+4+7537/2500 ≤ k)
    (hu : 0 ≤ u ∧ a*k ≤ u^2) (hv : 0 ≤ v ∧ 25/(2*a) ≤ v^2) :
    constant a C ≤ 1 + 8*(499649/5000)/a^3 + (42459/5000)*u + v := by
  obtain ⟨hA,hκ,hf⟩ := rational_bounds
  have hK : K₀ C ≤ k := by unfold K₀; linarith only [hκ,hk]
  have hu' : √(a * K₀ C) ≤ u :=
    sqrt_le_iff.mpr ⟨hu.1, (mul_le_mul_of_nonneg_left hK ha.le).trans hu.2⟩
  have hv' := sqrt_le_iff.mpr hv
  unfold constant
  gcongr

theorem pinned_K₀ : K₀ Coherent.Cspec ≤ 193087/2500 := by
  unfold K₀ Coherent.Cspec
  linarith only [rational_bounds.2.1]

theorem pinned_67 : constant (3299/1000) Coherent.Cspec ≤ 16077/100 := by
  refine (constant_upper (k := 193087/2500) (u := 1596238094/100000000)
    (v := 194654232/100000000) (by norm_num) (by norm_num [Coherent.Cspec])
    (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem conditional_57_constant (hc : C ≤ 1) : constant (4583/1000) C ≤ 63 := by
  refine (constant_upper (k := 20037/2500) (u := 606067888/100000000)
    (v := 165150571/100000000) (by norm_num) (by linarith only [hc])
    (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem bound_57 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (2/3) C) (hc : C ≤ 1)
    (Z N : ℕ) (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + 63 * (Z:ℝ)^((5:ℝ)/7) :=
  (adaptive_57 state spec (by norm_num : (0:ℝ) < 4583/1000) Z N hz h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (conditional_57_constant hc) (by positivity)))

theorem bound_67 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (1/3) Coherent.Cspec)
    (Z N : ℕ) (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + (16077/100) * (Z:ℝ)^((6:ℝ)/7) :=
  (adaptive_67 state spec (by norm_num : (0:ℝ) < 3299/1000) Z N hz h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right pinned_67 (by positivity)))

theorem real_asymptotic_neutrality_67
    (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (1/3) Coherent.Cspec)
    (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (Z : ℝ) + (16077/100) * (Z : ℝ) ^ ((6 : ℝ) / 7) < N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hn : (Z:ℝ) < N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have hzn : Z < N := by exact_mod_cast hn
  have hno : ¬ HasEigenLeThreshold Z N := fun h => hN.not_ge (bound_67 state spec Z N hZ h)
  exact ⟨state.threshold hZ (by omega) hno, hno⟩

-- Adjoin zero so that the supremum also handles an empty set of strict bindings.
def criticalNumber (E : ℕ → ℕ → ℝ) (Z : ℕ) :=
  sSup {N : ℕ | N = 0 ∨ E Z N < E Z (N-1)}

theorem critical_bound (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (Z : ℕ) (hz : 1 ≤ Z) {L : ℝ} (hl : (Z:ℝ) ≤ L)
    (h : ∀ N : ℕ, HasEigenLeThreshold Z N → (N:ℝ) ≤ L) :
    (criticalNumber E Z : ℝ) ≤ L := by
  let s := {N : ℕ | N = 0 ∨ E Z N < E Z (N-1)}
  have hs : s.Nonempty := ⟨0, Or.inl rfl⟩
  have hb : ∀ N ∈ s, (N:ℝ) ≤ L := by
    intro N hn
    by_cases hnz : N ≤ Z
    · exact (show (N:ℝ) ≤ Z by exact_mod_cast hnz).trans hl
    rcases hn with hzero | hn
    · omega
    · exact h N (by
        by_contra hno
        exact hn.ne (state.threshold hz (by omega) hno))
  exact hb _ (Nat.sSup_mem hs ⟨⌊L⌋₊, fun n h' => Nat.le_floor (hb n h')⟩)

theorem critical_67 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (comparison : ∀ Z : ℕ, 1 ≤ Z →
      Nonempty (Coherent.RadialComparison Z (E Z Z) (traceNeg Z) (direct Z)))
    (Z : ℕ) (hz : 1 ≤ Z) :
    (criticalNumber E Z : ℝ) ≤ Z + (16077/100) * (Z:ℝ)^((6:ℝ)/7) :=
  critical_bound state Z hz (le_add_of_nonneg_right (by positivity)) fun N => bound_67 state (radial_input comparison) Z N hz

theorem critical_57 (state : ScreeningInput Ω E HasEigenLeThreshold traceNeg direct)
    (spec : AdaptiveShellSpectralInput E traceNeg direct (2/3) C)
    (ha : 0 < a) (Z : ℕ) (hz : 1 ≤ Z) :
    (criticalNumber E Z : ℝ) ≤ Z + constant a C * (Z:ℝ)^((5:ℝ)/7) := by
  have hc := constant_pos ha C
  exact critical_bound state Z hz (le_add_of_nonneg_right (by positivity)) fun N => adaptive_57 state spec ha Z N hz

end AtomicIonization.Unconditional.Screening
