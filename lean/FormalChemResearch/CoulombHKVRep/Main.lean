module

public import FormalChemResearch.CoulombHKVRep.Model.FiniteHK
public import FormalChemResearch.CoulombHKVRep.Model.Gauge
public import FormalChemResearch.CoulombHKVRep.Model.ContinuumScaling
public import FormalChemResearch.CoulombHKVRep.Certificate.PShell
public import FormalChemResearch.CoulombHKVRep.Certificate.Star
public import FormalChemResearch.CoulombHKVRep.Reduction.Response
public import FormalChemResearch.CoulombHKVRep.Analysis.Fredholm
public import FormalChemResearch.CoulombHKVRep.Analysis.Bregman
public import FormalChemResearch.CoulombHKVRep.Analysis.SpectralBand
public import FormalChemResearch.CoulombHKVRep.Analysis.GlobalOpen
public import FormalChemResearch.CoulombHKVRep.Analysis.Interacting
public import FormalChemResearch.CoulombHKVRep.Analysis.PureEnsemble
public import FormalChemResearch.CoulombHKVRep.Analysis.OpenSpace
public import FormalChemResearch.CoulombHKVRep.Analysis.Carleman
public import FormalChemResearch.CoulombHKVRep.Analysis.OpenVRep

/-!
# Main: assembled headline theorems for quantitative Hohenberg–Kohn inversion

This module assembles the v4 `coulomb-hk-vrep` formal layer. Every headline theorem is a
kernel-checked consequence of the native `FormalChemResearch.CoulombHKVRep.*` modules and of
the `chemlib@v0.28.0` / `FormalChem@v0.6.2` upstream APIs. Continuum PDE hypotheses enter
only as explicit fields of `ResponseAt` and as explicit hypotheses of the abstract engines.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace BigOperators Matrix ContDiff
open Matrix MeasureTheory Set Filter Function Metric

namespace FormalChemResearch.CoulombHKVRep.Main

open FormalChem.QuantumChemistry.HohenbergKohnAndHuckel
open FormalChem.QuantumChemistry.VirialTheorem
open FormalChemResearch.CoulombHKVRep.Model.FiniteHK
open FormalChemResearch.CoulombHKVRep.Model.Gauge
open FormalChemResearch.CoulombHKVRep.Model.ContinuumScaling
open FormalChemResearch.CoulombHKVRep.Certificate.PShell
open FormalChemResearch.CoulombHKVRep.Certificate.Star
open FormalChemResearch.CoulombHKVRep.Reduction.Response
open FormalChemResearch.CoulombHKVRep.Analysis.Fredholm
open FormalChemResearch.CoulombHKVRep.Analysis.Bregman
open FormalChemResearch.CoulombHKVRep.Analysis.SpectralBand
open FormalChemResearch.CoulombHKVRep.Analysis.GlobalOpen
open FormalChemResearch.CoulombHKVRep.Analysis.Interacting
open FormalChemResearch.CoulombHKVRep.Analysis.PureEnsemble
open FormalChemResearch.CoulombHKVRep.Analysis.OpenSpace
open FormalChemResearch.CoulombHKVRep.Analysis.Carleman
open FormalChemResearch.CoulombHKVRep.Analysis.OpenVRep

/-! ### Upstream finite Hohenberg–Kohn and gauge reduction -/

/-- First Hohenberg–Kohn theorem on the finite lattice (upstream `FormalChem`). -/
theorem finite_hk_first_potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    {v v' : ι → ℝ} {ψ ψ' : ι → ℂ} {E E' : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (hψ' : Hermitian.IsGroundState T v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ i = Hermitian.density ψ' i)
    (hsupp : ∀ i, ψ' i ≠ 0) :
    ∀ i, v i - v' i = E - E' :=
  hk_first_potential_bridge hT hψ hψ' hρ hsupp

/-- Second Hohenberg–Kohn theorem (Levy–Lieb variational principle) for finite lattices. -/
theorem finite_hk_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} {v : ι → ℝ} {ψ : ι → ℂ} {E : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (ρ : ι → ℝ) (hρsum : ∑ i, ρ i = 1)
    (hρne : ∃ φ : ι → ℂ, ∀ i, Hermitian.density φ i = ρ i) :
    E ≤ Hermitian.levyLieb T ρ + ∑ i, v i * ρ i ∧
      Hermitian.levyLieb T (Hermitian.density ψ) + ∑ i, v i * Hermitian.density ψ i = E :=
  hk_second_bridge hψ ρ hρsum hρne

/-- Zero-component counterexample: a vanishing amplitude leaves the potential undetermined. -/
theorem finite_hk_counterexample :
    let D := Matrix.diagonal (![0, 1] : Fin 2 → ℂ)
    let x := (![1, 0] : Fin 2 → ℂ)
    D.IsHermitian ∧ Hermitian.IsGroundState D (fun _ => 0) x 0 ∧
      Hermitian.IsGroundState D ![0, 5] x 0 ∧
      ¬∃ c : ℝ, ∀ i, (fun _ => 0 : Fin 2 → ℝ) i - (![0, 5] : Fin 2 → ℝ) i = c :=
  hk_counterexample_bridge

/-- Gauge-fixed first Hohenberg–Kohn theorem: equal full-support densities determine the
zero-mean potential. -/
theorem finite_hk_gauge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    {v v' : ι → ℝ} {ψ ψ' : ι → ℂ} {E E' : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (hψ' : Hermitian.IsGroundState T v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ i = Hermitian.density ψ' i)
    (hsupp : ∀ i, ψ' i ≠ 0) :
    zeroMean v = zeroMean v' :=
  hk_first_potential_gauge hT hψ hψ' hρ hsupp

/-- The derivative of a gauge-invariant density map annihilates constant directions. -/
theorem gauge_deriv_const {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : (ι → ℝ) → F) (v : ι → ℝ) (χ : (ι → ℝ) →L[ℝ] F)
    (hD : HasFDerivAt D χ v)
    (hinv : ∀ (u : ι → ℝ) (c : ℝ), D (fun i => u i + c) = D u) (c : ℝ) :
    χ (fun _ => c) = 0 :=
  gauge_invariant_fderiv_const D v χ hD hinv c

/-- Seven-mode star fed into the upstream first Hohenberg–Kohn theorem. -/
theorem star_hk_first_potential_headline (v' : Fin 7 → ℝ) (ψ' : Fin 7 → ℂ) (E' : ℝ)
    (hψ' : Hermitian.IsGroundState ((H_coul_7).map (Rat.castHom ℂ)) v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ' i = Hermitian.density psiGroundC i) :
    ∀ i, 0 - v' i = -1 - E' :=
  star_hk_first_potential v' ψ' E' hψ' hρ

/-- Seven-mode star fed into the upstream second Hohenberg–Kohn theorem. -/
theorem star_hk_second_headline (ρ : Fin 7 → ℝ) (hρsum : ∑ i, ρ i = 1)
    (hρne : ∃ φ : Fin 7 → ℂ, ∀ i, Hermitian.density φ i = ρ i) :
    (-1 : ℝ) ≤ Hermitian.levyLieb ((H_coul_7).map (Rat.castHom ℂ)) ρ ∧
      Hermitian.levyLieb ((H_coul_7).map (Rat.castHom ℂ))
        (fun i => Hermitian.density psiGroundC i) = -1 :=
  star_hk_second ρ hρsum hρne

/-! ### Certificate layer -/

/-- Sharp finite-model quantitative Hohenberg–Kohn constant `2/125` of the seven-mode star. -/
theorem star_sharp_quantitative_hk (u : Fin 6 → ℝ) :
    (2/125 : ℝ) ^ 2 * ∑ i, (u i) ^ 2 ≤
      ∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2 :=
  S_coul_6_quantitative_hk u

/-- Exact eigenmodes of the six-mode star response. -/
theorem star_eigenmodes_headline :
    S_coul_6_real *ᵥ (fun _ => 1) = (fun _ => 2/125) ∧
      ∀ u : Fin 6 → ℝ, ∑ i, u i = 0 → S_coul_6_real *ᵥ u = (2/5 : ℝ) • u :=
  S_coul_6_eigenmodes

/-- No pure `p`-shell state has an isotropic density matrix. -/
theorem pshell_no_isotropic (c : Fin 3 → ℂ) (s : ℝ) (hs : s ≠ 0) :
    purePShellMatrix c ≠ s • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  no_isotropic_pure_pshell_complex c s hs

/-- Smooth non-analytic switch-on with sign branching in the two-site Bloch model. -/
theorem bloch_smooth_switch_headline :
    ContDiff ℝ ∞ expNegInvGlue ∧ ¬ AnalyticAt ℝ expNegInvGlue 0 ∧
    (∀ t > 0, expNegInvGlue t ≠ (-expNegInvGlue) t) ∧
    ∃ ε > (0 : ℝ), ∃ x y z : ℝ → ℝ,
      let I := Set.Ioo (-ε) ε
      (x 0, y 0, z 0) = (0, 1, 0) ∧
      (∀ t ∈ I, t ≤ 0 → x t = (-x) t ∧ expNegInvGlue t = (-expNegInvGlue) t) ∧
      ContDiffOn ℝ ∞ x I ∧ ContDiffOn ℝ ∞ y I ∧ ContDiffOn ℝ ∞ z I ∧
      BlochOn I 1 expNegInvGlue x y z ∧ BlochOn I 1 (-expNegInvGlue) (-x) y z :=
  lattice_bloch_smooth_switch

/-! ### Response reduction and Fredholm engine -/

/-- The response derivative of a `ResponseAt` datum is a continuous linear equivalence. -/
theorem response_equiv_headline {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E → F} {v : E} {T : F ≃L[ℝ] E} (h : ResponseAt D v T) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = h.χ :=
  response_is_equiv h

/-- Quantitative coercivity of the response derivative. -/
theorem response_coercive_headline {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E → F} {v : E} {T : F ≃L[ℝ] E} (h : ResponseAt D v T) :
    ∃ c > 0, ∀ u : E, c * ‖u‖ ≤ ‖h.χ u‖ :=
  response_coercive h

/-- Fredholm equivalence from a compact perturbation of an equivalence. -/
theorem fredholm_headline {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : E ≃L[ℝ] E) (K : E →L[ℝ] E) (hk : IsCompactOperator K)
    (hi : Function.Injective (M.toContinuousLinearMap + K)) :
    Function.Bijective (M.toContinuousLinearMap + K) ∧
      ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = M.toContinuousLinearMap + K :=
  fredholm_compact_perturb_equiv M K hk hi

/-- Local real-analytic inverse and quantitative Lipschitz bound for the response. -/
theorem local_analytic_hk_headline {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E → F} {v : E} {T : F ≃L[ℝ] E} (h : ResponseAt D v T) :
    ∃ g : OpenPartialHomeomorph E F, (g : E → F) = D ∧ v ∈ g.source ∧
      D v ∈ g.target ∧ AnalyticAt ℝ g.symm (D v) ∧
      (∀ ρ ∈ g.target, g.symm ρ ∈ g.source ∧ D (g.symm ρ) = ρ ∧
        ∀ u ∈ g.source, D u = ρ → u = g.symm ρ) ∧
      ∃ O : Set F, IsOpen O ∧ D v ∈ O ∧ O ⊆ g.target ∧ ∃ L > 0,
        ∀ x ∈ O, ∀ y ∈ O, ‖g.symm x - g.symm y‖ ≤ L * ‖T (x - y)‖ :=
  banach_local_quantitative_hk_analytic h

/-- Analyticity of the exchange–correlation potential at a simultaneous non-degenerate
reference. -/
theorem vxc_headline {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Dlam Dks : E → F} {v₀ vs₀ : E} {ρ₀ : F}
    {Tlam Tks : F ≃L[ℝ] E} (hl : ResponseAt Dlam v₀ Tlam) (hs : ResponseAt Dks vs₀ Tks)
    (el : Dlam v₀ = ρ₀) (es : Dks vs₀ = ρ₀) (H : F →L[ℝ] E) :
    ∃ gl gs : OpenPartialHomeomorph E F, (gl : E → F) = Dlam ∧ (gs : E → F) = Dks ∧
      v₀ ∈ gl.source ∧ vs₀ ∈ gs.source ∧
      ∃ O : Set F, IsOpen O ∧ ρ₀ ∈ O ∧ O ⊆ gl.target ∩ gs.target ∧
        ∀ ρ ∈ O, AnalyticAt ℝ (fun r ↦ gs.symm r - gl.symm r - H r) ρ ∧
          DifferentiableAt ℝ (fun r ↦ gs.symm r - gl.symm r - H r) ρ :=
  vxc_analytic_and_fderiv hl hs el es H

/-- A single inverse Lipschitz constant for the compact stratum. -/
theorem compact_stratum_headline {E F : Type*} [MetricSpace E] [MetricSpace F] {K : Set E}
    {D : E → F} (hk : IsCompact K) (hd : Continuous D) (hi : Set.InjOn D K)
    (hloc : ∀ v ∈ K, ∃ r > 0, ∃ c > 0,
      ∀ x ∈ Metric.ball v r, ∀ y ∈ Metric.ball v r, c * dist x y ≤ dist (D x) (D y)) :
    ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L * dist (D x) (D y) :=
  global_quantitative_hk_on_compact hk hd hi hloc

/-- Peetre lower bound from injectivity and compact-perturbation factorization. -/
theorem peetre_headline {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : E →L[ℝ] F) (hi : Function.Injective S)
    (L : F →L[ℝ] E) (M : E ≃L[ℝ] E) (K : E →L[ℝ] E) (hk : IsCompactOperator K)
    (hf : L.comp S = M.toContinuousLinearMap + K) :
    ∃ c > 0, ∀ u : E, c * ‖u‖ ≤ ‖S u‖ :=
  peetre_bounded_below S hi L M K hk hf

/-- Spectral-band lower bound for the weighted Bakry–Émery symmetrization. -/
theorem weighted_bakry_emery_headline {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : H ≃L[ℝ] H) (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (hS : S.toContinuousLinearMap = (2 : ℝ) • ContinuousLinearMap.id ℝ H + K)
    (e : ℕ → H) (he: Orthonormal ℝ e) :
    Tendsto (fun n => ‖S (e n) - (2 : ℝ) • e n‖) atTop (𝓝 0) ∧
      (1 / 2 : ℝ) ≤ ‖(S.symm : H →L[ℝ] H)‖ :=
  weighted_bakry_emery_inv_lower_bound S K hK hS e he

/-- The unweighted operator at zero infimum cannot be an equivalence. -/
theorem unweighted_not_equiv_headline {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (M K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (hex : ∃ f : ℕ → H, (∀ n, ‖f n‖ = 1) ∧
      (∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℝ) atTop (𝓝 0)) ∧
      Tendsto (fun n => ‖M (f n)‖) atTop (𝓝 0)) :
    ¬ ∃ A : H ≃L[ℝ] H, A.toContinuousLinearMap = M + K :=
  unweighted_zero_inf_not_equiv M K hK hex

/-! ### Bregman, Carleman, Moreau–Yosida, and pure/ensemble -/

/-- Two-state Bregman identity with the Rayleigh–Ritz gap. -/
theorem bregman_headline
    (E1 E2 E1_of_2 E2_of_1 int_v1_r1 int_v1_r2 int_v2_r1 int_v2_r2 : ℝ)
    (h12 : E1_of_2 = E2 + (int_v1_r2 - int_v2_r2))
    (h21 : E2_of_1 = E1 + (int_v2_r1 - int_v1_r1))
    (hrr1 : E1 ≤ E1_of_2) (hrr2 : E2 ≤ E2_of_1) :
    -((int_v1_r1 - int_v2_r1) - (int_v1_r2 - int_v2_r2)) =
        (E1_of_2 - E1) + (E2_of_1 - E2) ∧
      0 ≤ -((int_v1_r1 - int_v2_r1) - (int_v1_r2 - int_v2_r2)) :=
  bregman_eq_rayleigh_ritz_gap E1 E2 E1_of_2 E2_of_1 int_v1_r1 int_v1_r2 int_v2_r1 int_v2_r2
    h12 h21 hrr1 hrr2

/-- Carleman sublevel optimization. -/
theorem carleman_sublevel_headline
    (I D C1 C2 α : ℝ) (_hI : 0 ≤ I) (hD : 0 < D) (hC1 : 0 < C1)
    (hC2 : 0 < C2) (hα : 0 < α)
    (hsub : ∀ ε : ℝ, 0 < ε →
      I ≤ C1 * ε ^ (-2 : ℝ) * D ^ ((1 : ℝ) / 2) + C2 * ε ^ α) :
    I ≤ 2 * C1 ^ (α / (2 + α)) * C2 ^ (2 / (2 + α)) *
      D ^ (α / (2 * (2 + α))) :=
  carleman_sublevel_holder_opt I D C1 C2 α _hI hD hC1 hC2 hα hsub

/-- Linear-rate Moreau–Yosida convergence on `H^2`. -/
theorem moreau_yosida_headline {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H ≃L[ℝ] H) (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (v₀ vε ρ₀ ρε : H) (ε L : ℝ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hprox : T (ρε - ρ₀) = ε • T.symm vε)
    (hmono : 0 ≤ ⟪v₀ - vε, ρε - ρ₀⟫_ℝ)
    (hHK : ‖vε - v₀‖ ≤ L * ‖T (ρε - ρ₀)‖) :
    ‖vε - v₀‖ ≤ ε * L * ‖T.symm v₀‖ :=
  moreau_yosida_h2_linear_convergence T hsymm v₀ vε ρ₀ ρε ε L hε hL hprox hmono hHK

/-- Pure-state real density matrix: positive semidefinite with rank at most `2h`. -/
theorem pure_ensemble_rank_headline (d h : ℕ) (x y : Fin h → Fin d → ℝ) :
    let C := ∑ ν : Fin h, (Matrix.vecMulVec (x ν) (x ν) + Matrix.vecMulVec (y ν) (y ν))
    C.IsHermitian ∧ (∀ v : Fin d → ℝ, 0 ≤ dotProduct v (C.mulVec v)) ∧
      C.rank ≤ 2 * h ∧
      ((∑ ν : Fin h, ((∑ i : Fin d, (x ν i) ^ 2) + (∑ i : Fin d, (y ν i) ^ 2))) = 1 →
        C.trace = 1) :=
  pure_state_real_density_psd_and_rank_le d h x y

/-- Levy–Lieb strict gap from the spectral gap. -/
theorem open_space_gap_headline
    (g N δ₀ distρ q E_excess : ℝ) (hg : 0 < g) (hN : 0 < N) (hq : 0 ≤ q)
    (hgap : g * q ^ 2 ≤ E_excess) (hdist : δ₀ ≤ distρ + 2 * N * q) :
    (g / (4 * N ^ 2)) * (max 0 (δ₀ - distρ)) ^ 2 ≤ E_excess ∧
      (distρ = 0 → 0 ≤ δ₀ → (g * δ₀ ^ 2) / (4 * N ^ 2) ≤ E_excess) :=
  levy_lieb_strict_gap_from_spectral_gap g N δ₀ distρ q E_excess hg hN hq hgap hdist

/-- Univariate monic-polynomial sublevel measure bound (algebraic measure-bound step supporting the paper's analytic Carleman closure). -/
theorem carleman_measure_headline (P : Polynomial ℝ) (hm : P.Monic)
    (n : ℕ) (hn : 1 ≤ n) (hdeg : P.natDegree = n) (t : ℝ) (ht : 0 < t)
    (K : Set ℝ) (hK : IsCompact K) (hsub : K ⊆ {x | |P.eval x| ≤ t}) :
    volume K < ⊤ ∧ (volume K).toReal ≤ 2 * Real.exp 1 * t ^ ((1 : ℝ) / n) :=
  monic_poly_sublevel_measure_bound P hm n hn hdeg t ht K hK hsub

/-! ### Continuum scaling and virial bridge -/

/-- Coulomb virial identities: `2 T + V = 0`, `T + V = -T`, `T + V = V / 2`. -/
theorem coulomb_virial_headline {T V : ℝ} (h : HasDerivAt (scaledEnergy (-1) T V) 0 1) :
    2 * T + V = 0 ∧ T + V = -T ∧ T + V = V / 2 :=
  coulomb_virial_identities h

/-- The hydrogenic orbital family attains its minimum exactly at `ζ = Z`. -/
theorem hydrogenic_headline {Z : ℝ} (hZ : 0 < Z) :
    let E := fun ζ => kinetic (orbital ζ) + potential Z (orbital ζ)
    E Z = -(Z ^ 2) / 2 ∧ E Z = -kinetic (orbital Z) ∧
      E Z = potential Z (orbital Z) / 2 ∧
      IsMinOn E (Ioi 0) Z ∧ (∀ ζ ∈ Ioi (0 : ℝ), E ζ = E Z ↔ ζ = Z) :=
  hydrogenic_minimum hZ

/-- Density dilation preserves total particle number. -/
theorem density_scale_mass_headline (a : ℝ) (ha : 0 < a)
    (rho : FormalChem.QuantumChemistry.VirialTheorem.Space → ℝ) :
    (∫ x, FormalChem.QuantumChemistry.CoordinateScaling.scale a rho x) = ∫ x, rho x :=
  density_scale_mass a ha rho

end FormalChemResearch.CoulombHKVRep.Main
