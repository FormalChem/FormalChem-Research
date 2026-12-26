module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part II: continuous-time C1 periodic orbits, general-n pulsing no-go and the
general-n Sabatier ceiling.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part2Envelope

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast
open Chemlib.Electrochemistry

noncomputable section

/-! ## §8. Continuous-time `C¹` periodic orbits -/

namespace ContinuousPeriodicOrbit

variable {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}

/-- Conservation of the circulation law integrated over one period: the cycle-averaged
edge fluxes on adjacent edges coincide, `avgFlux (i - 1) = avgFlux i`. -/
theorem avgFlux_sub_adjacent (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux (i - 1) = O.avgFlux i := by
  let f' : ℝ → ℝ := fun t => edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1) -
    edgeFlux (O.kp t) (O.km t) (O.θ t) i
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) O.T,
      HasDerivAt (fun s => O.θ s i) (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le O.T_pos.le] at ht
    exact O.deriv t ht i
  have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) O.T,
      DifferentiableAt ℝ (fun s => O.θ s i) x :=
    fun x hx => (hderiv x hx).differentiableAt
  have hsub : Set.uIoc (0 : ℝ) O.T ⊆ Set.uIcc (0 : ℝ) O.T := by
    rw [Set.uIoc_of_le O.T_pos.le, Set.uIcc_of_le O.T_pos.le]
    exact Set.Ioc_subset_Icc_self
  have hint_deriv : IntervalIntegrable (_root_.deriv (fun s => O.θ s i)) MeasureTheory.volume 0 O.T :=
    ((O.flux_integrable (i - 1)).sub (O.flux_integrable i)).congr (fun x hx =>
      (hderiv x (hsub hx)).deriv.symm)
  have hFTC := intervalIntegral.integral_deriv_eq_sub hdiff hint_deriv
  have hcongr_deriv :
      (∫ y in (0 : ℝ)..O.T, _root_.deriv (fun s => O.θ s i) y) =
        ∫ y in (0 : ℝ)..O.T, f' y := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (hderiv x hx).deriv
  rw [hcongr_deriv, O.periodic i, sub_self] at hFTC
  have hsplit :
      (∫ t in (0 : ℝ)..O.T, f' t) =
        (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) -
          ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i :=
    intervalIntegral.integral_sub (O.flux_integrable (i - 1)) (O.flux_integrable i)
  have hzero :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) -
          ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i = 0 := by
    rw [← hsplit, hFTC]
  have heq :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) (i - 1)) =
        ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i :=
    sub_eq_zero.mp hzero
  unfold avgFlux
  rw [heq]

/-- All cycle-averaged edge fluxes equal the edge-0 average. -/
theorem avgFlux_eq_zero (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux i = O.avgFlux 0 := by
  have hsucc : ∀ j : Fin m, O.avgFlux j = O.avgFlux (j + 1) := fun j => by
    have h := O.avgFlux_sub_adjacent (j + 1)
    simpa using h
  have hval : ∀ n : ℕ, ∀ hn : n < m, O.avgFlux ⟨n, hn⟩ = O.avgFlux 0 := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have hn' : n < m := Nat.lt_of_succ_lt hn
      have h := hsucc ⟨n, hn'⟩
      have hcast : (⟨n, hn'⟩ : Fin m) + 1 = ⟨n + 1, hn⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hn]
      rw [hcast] at h
      rw [← h, ih hn']
  exact hval i.val i.isLt

/-- The cycle-averaged occupation measure is nonnegative. -/
theorem meanOcc_nonneg (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    0 ≤ O.meanOcc i := by
  unfold meanOcc
  refine mul_nonneg (inv_nonneg.mpr O.T_pos.le) ?_
  exact intervalIntegral.integral_nonneg O.T_pos.le (fun t ht => O.nonneg t ht i)

/-- The cycle-averaged occupation measure sums to one. -/
theorem meanOcc_sum (O : ContinuousPeriodicOrbit Kp Km) : ∑ i, O.meanOcc i = 1 := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun t => O.θ t i) MeasureTheory.volume 0 O.T :=
    fun i _ => O.θ_integrable i
  have hsumint :
      (∫ t in (0 : ℝ)..O.T, (∑ i, O.θ t i)) =
        ∑ i, ∫ t in (0 : ℝ)..O.T, O.θ t i := by
    simpa using intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun i t => O.θ t i)
      hint
  have hcongr : (∫ t in (0 : ℝ)..O.T, (∑ i, O.θ t i)) =
      ∫ t in (0 : ℝ)..O.T, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le O.T_pos.le] at ht
    exact O.sum_eq_one t ht
  rw [hcongr, intervalIntegral.integral_const] at hsumint
  simp only [smul_eq_mul, sub_zero, mul_one] at hsumint
  unfold meanOcc
  rw [← Finset.mul_sum, ← hsumint, inv_mul_cancel₀ O.T_pos.ne']

/-- The cycle-averaged flux is dominated by the envelope flux of the cycle-averaged
occupation measure. -/
theorem avgFlux_le_envelope (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux 0 ≤ Kp i * O.meanOcc i - Km i * O.meanOcc (i + 1) := by
  have henv_int : IntervalIntegrable
      (fun t => Kp i * O.θ t i - Km i * O.θ t (i + 1)) MeasureTheory.volume 0 O.T :=
    ((O.θ_integrable i).const_mul (Kp i)).sub ((O.θ_integrable (i + 1)).const_mul (Km i))
  have hRHS : Kp i * O.meanOcc i - Km i * O.meanOcc (i + 1) =
      O.T⁻¹ * ∫ t in (0 : ℝ)..O.T, (Kp i * O.θ t i - Km i * O.θ t (i + 1)) := by
    unfold meanOcc
    rw [intervalIntegral.integral_sub ((O.θ_integrable i).const_mul (Kp i))
      ((O.θ_integrable (i + 1)).const_mul (Km i)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hRHS, ← O.avgFlux_eq_zero i]
  unfold avgFlux
  have hmono :
      (∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i) ≤
        ∫ t in (0 : ℝ)..O.T, (Kp i * O.θ t i - Km i * O.θ t (i + 1)) := by
    apply intervalIntegral.integral_mono_on O.T_pos.le (O.flux_integrable i) henv_int
    intro t ht
    unfold edgeFlux
    have h1 : O.kp t i * O.θ t i ≤ Kp i * O.θ t i :=
      mul_le_mul_of_nonneg_right (O.kp_le t ht i) (O.nonneg t ht i)
    have h2 : Km i * O.θ t (i + 1) ≤ O.km t i * O.θ t (i + 1) :=
      mul_le_mul_of_nonneg_right (O.km_ge t ht i) (O.nonneg t ht (i + 1))
    linarith
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr O.T_pos.le)

/-- A continuous periodic orbit induces a `PeriodicOccupation` with mean occupation
`O.meanOcc` and cycle-averaged flux `O.avgFlux 0`. -/
theorem toPeriodicOccupation (O : ContinuousPeriodicOrbit Kp Km) :
    PeriodicOccupation Kp Km O.meanOcc (O.avgFlux 0) where
  nonneg i := O.meanOcc_nonneg i
  sum_eq_one := O.meanOcc_sum
  flux_le i := O.avgFlux_le_envelope i

end ContinuousPeriodicOrbit

/-- **Continuous-time Universal Dynamic Envelope Bound.** The cycle-averaged flux of
any continuous-time `C¹` periodic solution of the chemical master equation, with
pointwise rates dominated by the envelope `(Kp, Km)`, cannot exceed the static
envelope flux `unicyclicNetFlux Kp Km`. -/
theorem continuousPeriodicOrbit_envelope_bound {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ}
    (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    (O : ContinuousPeriodicOrbit Kp Km) :
    O.avgFlux 0 ≤ unicyclicNetFlux Kp Km :=
  envelope_bound_of_periodicOccupation hp hm O.toPeriodicOccupation

/-- Every edge of a continuous periodic orbit has the same cycle-averaged flux, so the
bound holds edgewise. -/
theorem continuousPeriodicOrbit_envelope_bound_apply {m : ℕ} [NeZero m]
    {Kp Km : Fin m → ℝ} (hp : ∀ i, 0 < Kp i) (hm : ∀ i, 0 < Km i)
    (O : ContinuousPeriodicOrbit Kp Km) (i : Fin m) :
    O.avgFlux i ≤ unicyclicNetFlux Kp Km := by
  rw [O.avgFlux_eq_zero i]
  exact continuousPeriodicOrbit_envelope_bound hp hm O


/-! ## §9. General nonnegative step electron counts -/


/-! ## General electron counts -/

theorem cycleLength_pos {m : ℕ} [NeZero m] : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

theorem kFwd_mono_eta_of_nonneg {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kFwd η₁ i ≤ p.kFwd η₂ i := by
  unfold UnicyclicECatParams.kFwd bvForward
  apply mul_le_mul_of_nonneg_left _ (p.k0Fwd_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ p.α i * (p.n i * p.f) :=
    mul_nonneg (hα i) (mul_nonneg (hn i) p.f_pos.le)
  exact mul_le_mul_of_nonneg_left h hcoef

theorem kRev_anti_eta_of_nonneg {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, p.α i ≤ 1)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (i : Fin m) :
    p.kRev η₂ i ≤ p.kRev η₁ i := by
  unfold UnicyclicECatParams.kRev bvReverse
  apply mul_le_mul_of_nonneg_left _ (p.k0Rev_pos i).le
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (1 - p.α i) * (p.n i * p.f) :=
    mul_nonneg (sub_nonneg.mpr (hα i)) (mul_nonneg (hn i) p.f_pos.le)
  have h' : (1 - p.α i) * (p.n i * p.f) * η₁ ≤ (1 - p.α i) * (p.n i * p.f) * η₂ :=
    mul_le_mul_of_nonneg_left h hcoef
  nlinarith

/-- General nonnegative-step pure-potential pulsing No-Go (no `n_i = 1` restriction). -/
theorem pure_potential_pulsing_nogo_general_n {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ}
    (_hn : ∀ i, 0 ≤ p.n i) (_hntot : 0 < ∑ i, p.n i)
    (_hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1) (_hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax := by
  have h := universal_dynamic_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) hμ0 hsum hJ
  simpa only [UnicyclicECatParams.flux] using h

/-- Continuous-time pure-potential pulsing No-Go for arbitrary nonnegative step
electron counts and an arbitrary overpotential waveform `η : ℝ → ℝ` bounded on
`[0, T]` by `[ηmin, ηmax]` (no regularity or periodicity of `η` is needed beyond
integrability of the resulting edge fluxes). -/
theorem continuous_pure_potential_pulsing_nogo {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmin ηmax : ℝ} (_hη : 0 < ηmax)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1)
    {T : ℝ} (hT : 0 < T) {η : ℝ → ℝ} {θ : ℝ → Fin m → ℝ}
    (hη_range : ∀ t ∈ Set.Icc (0 : ℝ) T, ηmin ≤ η t ∧ η t ≤ ηmax)
    (hper : ∀ i, θ T i = θ 0 i)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ θ t i)
    (hsum : ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i, θ t i = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun s => θ s i)
        (edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) (i - 1) -
         edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) i) t)
    (hθint : ∀ i, IntervalIntegrable (fun t => θ t i) MeasureTheory.volume 0 T)
    (hfluxint : ∀ i, IntervalIntegrable
      (fun t => edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) i) MeasureTheory.volume 0 T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, edgeFlux (p.kFwd (η t)) (p.kRev (η t)) (θ t) 0 ≤
      p.flux ηmax := by
  let O : ContinuousPeriodicOrbit (p.kFwd ηmax) (p.kRev ηmax) :=
    { T := T
      T_pos := hT
      θ := θ
      kp := fun t => p.kFwd (η t)
      km := fun t => p.kRev (η t)
      periodic := hper
      nonneg := hnonneg
      sum_eq_one := hsum
      kp_le := fun t ht i =>
        kFwd_mono_eta_of_nonneg p hn (fun j => (hα j).1) (hη_range t ht).2 i
      km_ge := fun t ht i =>
        kRev_anti_eta_of_nonneg p hn (fun j => (hα j).2) (hη_range t ht).2 i
      deriv := hderiv
      θ_integrable := hθint
      flux_integrable := hfluxint }
  have h := continuousPeriodicOrbit_envelope_bound (p.kFwd_pos ηmax) (p.kRev_pos ηmax) O
  simpa only [ContinuousPeriodicOrbit.avgFlux, UnicyclicECatParams.flux] using h

/-! ### General-n Sabatier ceiling -/

def sabatierMeanExpGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  -(∑ i, Real.log (p.ν i)) / (m : ℝ) + p.β * p.meanEa -
    α * (p.nTotal / (m : ℝ)) * p.f * η

def sabatierDenomGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  (∑ d : Fin m, Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val) *
    ((m : ℝ) * Real.exp (sabatierMeanExpGen p α η))

def sabatierCeilingGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) : ℝ :=
  sabatierPrefactor p * Real.exp (α * (p.nTotal / (m : ℝ)) * p.f * η) *
    (1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η))

theorem sabatierCeilingGen_of_n_eq_one {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) (α η : ℝ) :
    sabatierCeilingGen p α η = p.sabatierCeiling α η := by
  have htot : p.nTotal = (m : ℝ) := by simp [UnicyclicECatParams.nTotal, hn]
  have hm : (m : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [sabatierCeilingGen, htot, div_self hm, sabatierCeiling_eq_prefactor_mul]
  simp only [mul_one, neg_mul, one_mul]

def diagonalExponentGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ)
    (d i : Fin m) : ℝ :=
  -Real.log (p.ν i) + p.β * (p.Ea i + p.G0 i - p.G0 (i - d) + α * p.dG0 i) -
    (p.cumElec (i - d) i + α * p.n i) * p.f * η

theorem sum_cumElec_sub {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (d : Fin m) :
    (∑ i : Fin m, p.cumElec (i - d) i) = (d.val : ℝ) * p.nTotal := by
  unfold UnicyclicECatParams.cumElec UnicyclicECatParams.nTotal
  have hinner : ∀ i : Fin m,
      (∑ r : Fin (cyclicDist (i - d) i), p.n (i - d + (r.val : Fin m))) =
      ∑ r : Fin d.val, p.n (i - d + (r.val : Fin m)) := by
    intro i
    refine Fintype.sum_equiv (finCongr (cyclicDist_sub i d)) _ _ ?_
    intro r
    simp [finCongr]
  simp only [hinner]
  rw [show (∑ i : Fin m, ∑ r : Fin d.val, p.n (i - d + (r.val : Fin m))) =
        ∑ r : Fin d.val, ∑ i : Fin m, p.n (i - d + (r.val : Fin m)) from Finset.sum_comm]
  have hshift : ∀ r : Fin d.val,
      (∑ i : Fin m, p.n (i - d + (r.val : Fin m))) = ∑ i, p.n i := by
    intro r
    let c : Fin m := (r.val : Fin m) - d
    have hfun : (fun i : Fin m => p.n (i - d + (r.val : Fin m))) = fun i => p.n (i + c) := by
      funext i; congr 1; simp [c]; abel
    rw [hfun]
    exact Equiv.sum_comp (Equiv.addRight c) p.n
  simp only [hshift]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem diagonalExponentGen_mean {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (α η : ℝ) (d : Fin m) :
    (∑ i, diagonalExponentGen p α η d i) / (m : ℝ) =
      sabatierMeanExpGen p α η -
        ((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η := by
  have hshift : (∑ i : Fin m, p.G0 (i - d)) = ∑ i, p.G0 i :=
    (Equiv.sum_comp (Equiv.subRight d) p.G0)
  have hcum := sum_cumElec_sub p d
  have hm : (m : ℝ) ≠ 0 := by exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum : (∑ i, diagonalExponentGen p α η d i) =
      -(∑ i, Real.log (p.ν i)) + p.β * (∑ i, p.Ea i)
        - ((d.val : ℝ) * p.nTotal + α * p.nTotal) * p.f * η := by
    have hstep : ∀ i : Fin m, diagonalExponentGen p α η d i =
        -Real.log (p.ν i) + p.β * p.Ea i + p.β * (p.G0 i - p.G0 (i - d))
          + p.β * α * p.dG0 i - p.cumElec (i - d) i * p.f * η - α * p.n i * p.f * η := by
      intro i; simp only [diagonalExponentGen]; ring
    calc (∑ i, diagonalExponentGen p α η d i)
        = (∑ i, -Real.log (p.ν i)) + (∑ i, p.β * p.Ea i)
            + (∑ i, p.β * (p.G0 i - p.G0 (i - d))) + (∑ i, p.β * α * p.dG0 i)
            - (∑ i, p.cumElec (i - d) i * p.f * η)
            - (∑ i, α * p.n i * p.f * η) := by
          simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
          rw [Finset.sum_neg_distrib]
          rw [show (∑ i, p.β * p.Ea i) = p.β * (∑ i, p.Ea i) by rw [Finset.mul_sum]]
          rw [show (∑ i, p.β * (p.G0 i - p.G0 (i - d))) = 0 by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self, mul_zero]]
          rw [show (∑ i, p.β * α * p.dG0 i) = 0 by
            rw [← Finset.mul_sum, UnicyclicECatParams.sum_dG0_eq_zero, mul_zero]]
          rw [show (∑ i, p.cumElec (i - d) i * p.f * η) = ((d.val : ℝ) * p.nTotal) * p.f * η by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hcum]]
          rw [show (∑ i, α * p.n i * p.f * η) = α * p.nTotal * p.f * η by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
            rfl]
          ring
  rw [hsum]
  unfold sabatierMeanExpGen UnicyclicECatParams.meanEa UnicyclicECatParams.nTotal
  field_simp [hm]
  ring

theorem denom_eq_diagonals_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) :
    p.denom η = ∑ d : Fin m, ∑ i : Fin m, Real.exp (diagonalExponentGen p α η d i) := by
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [UnicyclicECatParams.slopeX, UnicyclicECatParams.logTerm0, hα, diagonalExponentGen,
    UnicyclicECatParams.dG0]
  ring

theorem sabatierDenomGen_pos {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (α η : ℝ) :
    0 < sabatierDenomGen p α η := by
  unfold sabatierDenomGen
  exact mul_pos
    (Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) Finset.univ_nonempty)
    (mul_pos cycleLength_pos (Real.exp_pos _))

theorem geom_sum_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) {η : ℝ}
    (hη : 0 < η) :
    (∑ d : Fin m, Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val) =
      (1 - Real.exp (-p.nTotal * p.f * η)) /
        (1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η)) := by
  set nbar := p.nTotal / (m : ℝ) with hnbar
  have hmpos : 0 < (m : ℝ) := cycleLength_pos
  have hnbar_pos : 0 < nbar := div_pos p.n_total_pos hmpos
  have hq : 0 < 1 - Real.exp (-nbar * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -(p.nTotal / (m : ℝ)) * p.f * η < 0 := by
      rw [show -(p.nTotal / (m : ℝ)) * p.f * η =
        -(p.nTotal / (m : ℝ) * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hnbar_pos p.f_pos) hη)
    exact hneg
  rw [← Finset.sum_range, eq_div_iff hq.ne', geom_sum_mul_neg, ← Real.exp_nat_mul]
  congr 1
  have hnm : (m : ℝ) * nbar = p.nTotal := by rw [hnbar]; field_simp [hmpos.ne']
  rw [← hnm]
  ring

theorem sabatierDenomGen_le_denom {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) :
    sabatierDenomGen p α η ≤ p.denom η := by
  rw [sabatierDenomGen, denom_eq_diagonals_gen p hα, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  have hj := exp_equal_weight_jensen (diagonalExponentGen p α η d)
  rw [diagonalExponentGen_mean p α η d] at hj
  have hqeq : Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) ^ d.val =
      Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hqeq]
  calc Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) *
        ((m : ℝ) * Real.exp (sabatierMeanExpGen p α η))
      = (m : ℝ) * (Real.exp (-((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) *
          Real.exp (sabatierMeanExpGen p α η)) := by ring
    _ = (m : ℝ) * Real.exp (sabatierMeanExpGen p α η -
          ((d.val : ℝ) * (p.nTotal / (m : ℝ))) * p.f * η) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := hj

theorem sabatierCeilingGen_eq_ratio {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (α η : ℝ) (hη : 0 < η) :
    sabatierCeilingGen p α η =
      (1 - Real.exp (-p.nTotal * p.f * η)) / sabatierDenomGen p α η := by
  have hmpos : 0 < (m : ℝ) := cycleLength_pos
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hnbar_pos : 0 < p.nTotal / (m : ℝ) := div_pos p.n_total_pos hmpos
  have hq : 0 < 1 - Real.exp (-(p.nTotal / (m : ℝ)) * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -(p.nTotal / (m : ℝ)) * p.f * η < 0 := by
      rw [show -(p.nTotal / (m : ℝ)) * p.f * η =
        -(p.nTotal / (m : ℝ) * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hnbar_pos p.f_pos) hη)
    exact hneg
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  have he : Real.exp (sabatierMeanExpGen p α η) =
      p.geomMeanNu⁻¹ * (Real.exp (-p.β * p.meanEa))⁻¹ *
        (Real.exp (α * (p.nTotal / (m : ℝ)) * p.f * η))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, UnicyclicECatParams.geomMeanNu, ← Real.exp_neg,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold sabatierMeanExpGen
    ring
  rw [sabatierCeilingGen, sabatierDenomGen, geom_sum_gen p hη, he]
  have hnu : 0 < p.geomMeanNu := Real.exp_pos _
  simp only [neg_mul] at hdrive hq ⊢
  unfold sabatierPrefactor
  field_simp [hmne, hdrive.ne', hq.ne', hnu.ne', (Real.exp_pos (-p.β * p.meanEa)).ne',
    (Real.exp_pos (α * (p.nTotal / (m : ℝ)) * p.f * η)).ne']

theorem sabatier_global_ceiling_general_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η ≤ sabatierCeilingGen p α η := by
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  rw [p.flux_eq_exp_ratio, sabatierCeilingGen_eq_ratio p α η hη]
  exact div_le_div_of_nonneg_left hdrive.le (sabatierDenomGen_pos p α η)
    (sabatierDenomGen_le_denom p hα)

theorem pure_potential_pulsing_nogo_general_n_equal_alpha {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {α ηmax : ℝ}
    (hn : ∀ i, 0 ≤ p.n i) (hntot : 0 < ∑ i, p.n i)
    (hαeq : ∀ i, p.α i = α) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧ J ≤ sabatierCeilingGen p α ηmax := by
  have hα : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => by
    rw [hαeq i]; exact ⟨hα0, hα1⟩
  have h1 := pure_potential_pulsing_nogo_general_n p hn hntot hα hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact sabatier_global_ceiling_general_n p hαeq hη

