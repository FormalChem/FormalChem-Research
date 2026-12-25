module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Moreau–Yosida open-`ℝ³` witnesses

Cutoff-fiber quarter absorption, Coulomb-tail-matched exponential corridors with exact
residual identities, Zhislin asymptotic binding, exact exterior quartic–exponential trial
integrals, and the Dirichlet-to-Neumann variational witness excluding the hydrogen `2s`
data.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace FormalChemResearch.CoulombHKVRep.Analysis.OpenVRep

/-- Cutoff fiber quarter absorption. -/
theorem cutoff_fiber_quarter_absorption (G J E₁ E₂ : ℝ)
    (_hG : 0 ≤ G) (_hJ : 0 ≤ J) (_h₁ : 0 ≤ E₁) (_h₂ : 0 ≤ E₂)
    (hleft : (1 - 1 / 20) * G ≤ (3 / 4 + (5 / 4) * (1 / 20)) * J + E₁)
    (hright : J ≤ (1 + 1 / 20) * G + E₂) :
    G ≤ (320 / 31) * (E₁ + (13 / 16) * E₂) := by
  linarith only [hleft, hright]

private theorem radial_sqrt_deriv (r : ℝ) :
    HasDerivAt (fun x ↦ Real.sqrt (1 + x ^ 2)) (r / Real.sqrt (1 + r ^ 2)) r := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  convert h.sqrt (by positivity) using 1
  ring

private theorem corridor_deriv (α β r : ℝ) :
    let q := fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)
    HasDerivAt (fun x ↦ -α * q x + β * Real.log (q x))
      (r * (-α / q r + β / (q r) ^ 2)) r := by
  intro q
  have hq : 0 < q r := by unfold q; positivity
  have h : HasDerivAt q (r / q r) r := radial_sqrt_deriv r
  convert (h.const_mul (-α)).add ((h.log hq.ne').const_mul β) using 1
  ring

private theorem corridor_second (α β r : ℝ) :
    let q := fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)
    HasDerivAt (fun x ↦ x * (-α / q x + β / (q x) ^ 2))
      (-α / (q r) ^ 3 + β * (2 - (q r) ^ 2) / (q r) ^ 4) r := by
  intro q
  have hq : 0 < q r := by unfold q; positivity
  have h : HasDerivAt q (r / q r) r := radial_sqrt_deriv r
  have hsq : r ^ 2 = (q r) ^ 2 - 1 := by
    unfold q
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hdiv := ((hasDerivAt_const r (-α)).fun_div h hq.ne').fun_add
    ((hasDerivAt_const r β).fun_div (h.fun_pow 2) (by positivity))
  convert (hasDerivAt_id' r).mul hdiv using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
  field_simp
  ring_nf
  rw [hsq]
  ring

-- Rationalize `1/r - 1/q` before estimating any term.
private theorem corridor_identity (α β Z r q : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hsq : q ^ 2 = 1 + r ^ 2) (hZ : Z = α * (β + 1)) :
    (1 / 2) * ((-α / q ^ 3 + β * (2 - q ^ 2) / q ^ 4) +
      (2 / r) * (r * (-α / q + β / q ^ 2)) + (r * (-α / q + β / q ^ 2)) ^ 2) -
      α ^ 2 / 2 + Z / r =
      Z / (r * q * (q + r)) + ((β + β ^ 2 - α ^ 2) / 2) / q ^ 2 +
      ((2 * α * β - α) / 2) / q ^ 3 + ((2 * β - β ^ 2) / 2) / q ^ 4 := by
  have hrat : Z / r = Z / (r * q * (q + r)) + Z / q := by
    field_simp
    linarith only [congrArg (fun x : ℝ ↦ Z * x) hsq]
  rw [hrat, ← mul_assoc (2 / r) r, div_mul_cancel₀ _ hr.ne', mul_pow r,
    show r ^ 2 = q ^ 2 - 1 by linarith only [hsq], hZ]
  field_simp
  ring

private theorem corridor_bound (Z a b c r q : ℝ) (hr : 1 ≤ r) (hq : r ≤ q) :
    |Z / (r * q * (q + r)) + a / q ^ 2 + b / q ^ 3 + c / q ^ 4| ≤
      (|Z| + |a| + |b| + |c|) / r ^ 2 := by
  have hr' := zero_lt_one.trans_le hr
  have hq' := hr.trans hq
  have hsq := pow_le_pow_left₀ hr'.le hq 2
  have hden : r ^ 2 ≤ r * q * (q + r) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hq hr'.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [hq', hr]))
  have hterm (v d : ℝ) (hd : r ^ 2 ≤ d) : |v / d| ≤ |v| / r ^ 2 := by
    rw [abs_div, abs_of_pos ((pow_pos hr' 2).trans_le hd)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hr' 2) hd
  rw [add_div, add_div, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (hterm c _ (hsq.trans (pow_le_pow_right₀ hq' (by norm_num)))))
  refine (abs_add_le _ _).trans (add_le_add ?_
    (hterm b _ (hsq.trans (pow_le_pow_right₀ hq' (by norm_num)))))
  exact (abs_add_le _ _).trans (add_le_add (hterm Z _ hden) (hterm a _ hsq))

/-- The matched logarithmic coefficient cancels the entire first-order Coulomb tail. -/
theorem coulomb_tail_matched_corridor_cancellation (α Z : ℝ) (hα : 0 < α) :
    let β := Z / α - 1
    let q := fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)
    let ψ := fun x ↦ -α * q x + β * Real.log (q x)
    let a := (β + β ^ 2 - α ^ 2) / 2
    let b := (2 * α * β - α) / 2
    let c := (2 * β - β ^ 2) / 2
    let residual := fun r ↦
      (1 / 2) * (deriv (deriv ψ) r + (2 / r) * deriv ψ r + (deriv ψ r) ^ 2) -
        α ^ 2 / 2 + Z / r
    ∀ r : ℝ, 0 < r →
      HasDerivAt ψ (r * (-α / q r + β / (q r) ^ 2)) r ∧
      HasDerivAt (deriv ψ) (-α / (q r) ^ 3 + β * (2 - (q r) ^ 2) / (q r) ^ 4) r ∧
      residual r = Z / (r * q r * (q r + r)) + a / (q r) ^ 2 + b / (q r) ^ 3 + c / (q r) ^ 4 ∧
      (1 ≤ r → |residual r| ≤ (|Z| + |a| + |b| + |c|) / r ^ 2) := by
  intro β q ψ a b c residual r hr
  have h₁ (x : ℝ) : HasDerivAt ψ (x * (-α / q x + β / (q x) ^ 2)) x :=
    corridor_deriv α β x
  have h₂ : HasDerivAt (deriv ψ) (-α / (q r) ^ 3 + β * (2 - (q r) ^ 2) / (q r) ^ 4) r := by
    rw [show deriv ψ = _ from funext fun x ↦ (h₁ x).deriv]
    exact corridor_second α β r
  have heq : residual r = Z / (r * q r * (q r + r)) + a / (q r) ^ 2 +
      b / (q r) ^ 3 + c / (q r) ^ 4 := by
    unfold residual
    rw [h₂.deriv, (h₁ r).deriv]
    exact corridor_identity α β Z r (q r) hr (by unfold q; positivity)
      (Real.sq_sqrt (by positivity)) (by unfold β; rw [sub_add_cancel, mul_div_cancel₀ _ hα.ne'])
  refine ⟨h₁ r, h₂, heq, ?_⟩
  intro h
  rw [heq]
  exact corridor_bound Z a b c r (q r) h (Real.le_sqrt_of_sq_le (by linarith))

/-- Zhislin Coulomb asymptotic binding. -/
theorem zhislin_coulomb_asymptotic_binding (Z lam : ℝ) (N : ℕ) (C : ℝ)
    (hZ : lam * ((N : ℝ) - 1) < Z) (hC : 0 < C) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      -(Z - lam * ((N : ℝ) - 1)) / (3 * R) + C / R ^ 2 < 0 := by
  have h := sub_pos.mpr hZ
  refine ⟨3 * C / (Z - lam * ((N : ℝ) - 1)) + 1, by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hdom := (div_lt_iff₀ h).mp
    (show 3 * C / (Z - lam * ((N : ℝ) - 1)) < R by linarith only [hR])
  field_simp
  linarith only [hdom]

-- Differentiate a quartic times the exponential. Nonnegativity lets the improper
-- FTC supply integrability as well as the exact integral.
private theorem quartic_exp_integral (f : ℝ → ℝ) (a b c d e : ℝ)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    (h : ∀ x : ℝ, 0 ≤ x → f x =
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3 -
        (3 / 2) * (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4)) *
      Real.exp (-(3 / 2) * x)) :
    (∫ x in Set.Ioi (0 : ℝ), f x) = -a := by
  let P := fun x : ℝ ↦ a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4
  let F := fun x : ℝ ↦ P x * Real.exp (-(3 / 2) * x)
  have hder (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) : HasDerivAt F (f x) x := by
    have hP : HasDerivAt P (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
      have h₁ := ((hasDerivAt_id' x).const_mul b).const_add a
      have h₂ := h₁.add ((hasDerivAt_pow 2 x).const_mul c)
      have h₃ := h₂.add ((hasDerivAt_pow 3 x).const_mul d)
      convert h₃.add ((hasDerivAt_pow 4 x).const_mul e) using 1
      norm_num
      ring
    rw [h x hx]
    convert hP.fun_mul ((hasDerivAt_id' x).const_mul (-(3 / 2))).exp using 1
    unfold P
    ring
  have hlim (k : ℕ) (v : ℝ) :
      Tendsto (fun x : ℝ ↦ v * x ^ k * Real.exp (-(3 / 2) * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero, mul_assoc] using
      (tendsto_const_nhds (x := v)).mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (3 / 2) (by norm_num))
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, P, add_mul, pow_zero, pow_one, mul_one, add_zero] using
      ((((hlim 0 a).add (hlim 1 b)).add (hlim 2 c)).add (hlim 3 d)).add (hlim 4 e)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hF]
  simp [F, P]

private theorem trial_deriv (x : ℝ) :
    deriv (fun s : ℝ ↦ s * (1 + s) * Real.exp (-(3 / 4) * s)) x =
      (1 + (5 / 4) * x - (3 / 4) * x ^ 2) * Real.exp (-(3 / 4) * x) := by
  have h := hasDerivAt_id' x
  rw [((h.fun_mul (h.const_add 1)).fun_mul (h.const_mul (-(3 / 4))).exp).deriv]
  ring

private theorem trial_exp_sq (x : ℝ) :
    Real.exp (-(3 / 4) * x) ^ 2 = Real.exp (-(3 / 2) * x) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem trial_integrals :
    let u := fun s : ℝ ↦ s * (1 + s) * Real.exp (-(3 / 4) * s)
    (∫ s in Set.Ioi (0 : ℝ), (u s) ^ 2) = 496 / 81 ∧
      (1 / 2 : ℝ) * (∫ s in Set.Ioi (0 : ℝ), (deriv u s) ^ 2) = 37 / 54 ∧
      -(∫ s in Set.Ioi (0 : ℝ), (u s) ^ 2 / (1 + s)) = -16 / 9 := by
  intro u
  have hm := quartic_exp_integral (fun x ↦ (u x) ^ 2)
    (-496 / 81) (-248 / 27) (-62 / 9) (-28 / 9) (-2 / 3) (fun _ _ ↦ sq_nonneg _) (by
      intro x _
      unfold u
      rw [mul_pow, trial_exp_sq]
      ring)
  have hk := quartic_exp_integral (fun x ↦ (deriv u x) ^ 2)
    (-37 / 27) (-19 / 18) (11 / 24) (1 / 4) (-3 / 8) (fun _ _ ↦ sq_nonneg _) (by
      intro x _
      unfold u
      rw [trial_deriv, mul_pow, trial_exp_sq]
      ring)
  have hv := quartic_exp_integral (fun x ↦ (u x) ^ 2 / (1 + x))
    (-16 / 9) (-8 / 3) (-2) (-2 / 3) 0 (by
      intro x hx
      have : 0 < x := hx
      positivity) (by
      intro x hx
      unfold u
      rw [mul_pow, trial_exp_sq]
      field_simp
      ring)
  rw [hm, hk, hv]
  norm_num

/-- Exact exterior trial quotient and exclusion of the hydrogen `2s` data.
The reference energy `-1/2` must belong to the monotonicity interval to compare `M`
there. The upper bound on the exterior threshold alone already excludes `-1/8`. -/
theorem dtn_variational_witness_and_2s_exclusion :
    let u := fun s : ℝ ↦ s * (1 + s) * Real.exp (-(3 / 4) * s)
    let mass := ∫ s in Set.Ioi (0 : ℝ), (u s) ^ 2
    let T := (1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), (deriv u s) ^ 2
    let V := -(∫ s in Set.Ioi (0 : ℝ), (u s) ^ 2 / (1 + s))
    mass = 496 / 81 ∧ T = 37 / 54 ∧ V = -16 / 9 ∧
      (T + V) / mass = -177 / 992 ∧
      ((37 / 54 : ℝ) + (-16 / 9)) / (496 / 81) = -177 / 992 ∧
      (-177 / 992 : ℝ) < -1 / 8 ∧
      ∀ E_ext : ℝ, E_ext ≤ -177 / 992 →
        E_ext < -1 / 8 ∧ (-1 / 8 : ℝ) ∉ Set.Iio E_ext ∧
        ∀ D M : ℝ → ℝ, MonotoneOn D (Set.Iio E_ext) → MonotoneOn M (Set.Iio E_ext) →
          D (-1 / 2) = -1 → M (-1 / 2) = 5 / 4 → -1 / 2 < E_ext →
          ¬ ∃ E : ℝ, E < E_ext ∧ D E = -3 / 2 ∧ M E = 21 := by
  intro u mass T V
  obtain ⟨hm, ht, hv⟩ := trial_integrals
  change mass = _ at hm
  change T = _ at ht
  change V = _ at hv
  have hq : ((37 / 54 : ℝ) + (-16 / 9)) / (496 / 81) = -177 / 992 := by norm_num
  have hlt : (-177 / 992 : ℝ) < -1 / 8 := by norm_num
  refine ⟨hm, ht, hv, by rw [hm, ht, hv]; exact hq, hq, hlt, ?_⟩
  intro E_ext he
  have hcut := he.trans_lt hlt
  refine ⟨hcut, not_lt.mpr hcut.le, ?_⟩
  rintro D M hD hM hd hm' hbranch ⟨E, hE, hdE, hmE⟩
  rcases le_total (-1 / 2) E with h | h
  · linarith only [hD hbranch hE h, hd, hdE]
  · linarith only [hM hE hbranch h, hm', hmE]

end FormalChemResearch.CoulombHKVRep.Analysis.OpenVRep
