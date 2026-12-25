module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Global torus and open-`ℝ³` engines

The `3 × 3` Gram inequality with equality characterization, the Bochner–Hardy absorption
margin, harmonic-map Sobolev exponents, the Bregman–Neumann nonlinear Lipschitz bound,
Friedrichs lower-form coercivity, Agmon two-particle exponent margins, nodal-plane exponential
blow-up, the `L^p` Moreau–Yosida norm bound and strong convergence, connected-clopen
surjectivity, and the global diffeomorphism criterion.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace
open Filter Topology

namespace FormalChemResearch.CoulombHKVRep.Analysis.GlobalOpen

/-- Subtracting the mean diagonal entry gives the exact deficit in the Gram bound. -/
theorem gram3_trace_sq_ge_third_sq_trace (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 3 : ℝ) * G.trace ^ 2 ≤ ∑ i, ∑ j, (G i j) ^ 2 ∧
      ((1 / 3 : ℝ) * G.trace ^ 2 = ∑ i, ∑ j, (G i j) ^ 2 ↔
        ∃ c : ℝ, G = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let c := G.trace / 3
  let A := G - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hdecomp :
      (∑ i, ∑ j, (G i j) ^ 2) = (1 / 3 : ℝ) * G.trace ^ 2 + ∑ i, ∑ j, (A i j) ^ 2 := by
    norm_num [A, c, Matrix.trace, Matrix.one_apply, Fin.sum_univ_three]
    ring
  have hnonneg : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  refine ⟨by linarith only [hdecomp, hnonneg], ?_⟩
  constructor
  · intro heq
    have hzero : ∑ i, ∑ j, (A i j) ^ 2 = 0 := by linarith only [heq, hdecomp]
    have hrows := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin 3) _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).mp hzero
    have hA : A = 0 := by
      ext i j
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin 3) _ => sq_nonneg (A i j))).mp
        (hrows i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hij
    exact ⟨c, sub_eq_zero.mp hA⟩
  · rintro ⟨k, rfl⟩
    have htrace : (k • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * k := by
      simp [Matrix.trace_smul, Matrix.trace_one, mul_comm]
    have hc : c = k := by dsimp [c]; rw [htrace]; ring
    rw [hdecomp]
    simp [A, hc]

/-- The margin at the chosen Bochner exponent, followed by absorption of the remainder. -/
theorem bochner_hardy_margin_alpha_two (α ε : ℝ) (hα : α = 2) (hε : ε = 1 / 6) :
    (2 * α - 1) / α ^ 2 = 3 / 4 ∧ (2 / 3 : ℝ) < (2 * α - 1) / α ^ 2 ∧
      (3 - ε) / 4 - 2 / 3 = 1 / 24 ∧ (0 : ℝ) < (3 - ε) / 4 - 2 / 3 ∧
      ∀ {G F B R C₀ : ℝ}, (3 - ε) / 4 * G ≤ 2 / 3 * F + R →
        F ≤ G + 2 * B → 2 / 3 * (2 * B) + R ≤ 1 / 48 * G + C₀ →
        1 / 48 * G ≤ C₀ ∧ G ≤ 48 * C₀ := by
  subst α
  subst ε
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro G F B R C₀ hBochner hHardy hRemainder
  constructor <;> linarith only [hBochner, hHardy, hRemainder]

/-- Harmonic-map Sobolev exponent inequalities for `p ∈ (2, 3)`. -/
theorem stage3_harmonic_map_sobolev_exponents (p : ℝ) (hp₂ : 2 < p) (hp₃ : p < 3) :
    let q := 3 * p / (3 - p)
    let p' := p / (p - 1)
    6 < q ∧ 3 < 2 * p' ∧ 2 * p' < 4 ∧ 2 * p' < 6 ∧
      6 / q < 1 ∧ 3 / 2 < p ∧ 3 < q / 2 := by
  intro q p'
  have hdenom : 0 < p - 1 := by linarith
  have hq : 6 < q := (lt_div_iff₀ (sub_pos.mpr hp₃)).2 (by linarith)
  have hp' : 2 * p' = (2 * p) / (p - 1) := by dsimp [p']; ring
  have hp'₃ : 3 < 2 * p' := by
    rw [hp', lt_div_iff₀ hdenom]
    linarith
  have hp'₄ : 2 * p' < 4 := by
    rw [hp', div_lt_iff₀ hdenom]
    linarith
  exact ⟨hq, hp'₃, hp'₄, by linarith, (div_lt_one (by linarith : 0 < q)).2 hq,
    by linarith, by linarith⟩

private theorem le_div_of_mul_sq_le_mul (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a * x ^ 2 ≤ x * y) : x ≤ y / a := by
  apply (le_div_iff₀ ha).2
  rcases hx.eq_or_lt with hzero | hxpos
  · simpa [← hzero] using hy
  · apply le_of_mul_le_mul_right _ hxpos
    simpa only [pow_two, mul_assoc, mul_comm x a, mul_comm y x] using h

/-- Nonlinear Lipschitz bound from the Bregman–Neumann cancellation step. -/
theorem bregman_neumann_nonlinear_lipschitz
    (D n_w n_q c₁₂ lambda_min β : ℝ) (hnw : 0 ≤ n_w) (hnq : 0 ≤ n_q)
    (hc : 0 < c₁₂) (hlambda : 0 < lambda_min) (hβ : 0 ≤ β)
    (hlower : c₁₂ ^ 2 / (2 * (1 + β) ^ 2) * lambda_min * n_w ^ 2 ≤ D)
    (hupper : D ≤ n_w * n_q) :
    n_w ≤ 2 * (1 + β) ^ 2 / (c₁₂ ^ 2 * lambda_min) * n_q := by
  have hβpos : 0 < 1 + β := by positivity
  have hcoef : 0 < c₁₂ ^ 2 / (2 * (1 + β) ^ 2) * lambda_min := by positivity
  have hw := le_div_of_mul_sq_le_mul _ _ _ hcoef hnw hnq (hlower.trans hupper)
  convert hw using 1
  field_simp [hc.ne', hlambda.ne', hβpos.ne']

private theorem tendsto_zero_of_tendsto_sq {u : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ u n)
    (hsq : Tendsto (fun n => u n ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  have hroot : (fun n => Real.sqrt (u n ^ 2)) = u :=
    funext fun n => Real.sqrt_sq (hnonneg n)
  have hlim : Tendsto (fun n => Real.sqrt (u n ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rwa [hroot, Real.sqrt_zero] at hlim

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem compact_form_eventually_ge (q : H → ℝ) (S : Submodule ℝ H) (K : H →L[ℝ] H)
    (hdom : ∀ f ∈ S, 2 * ‖f‖ ^ 2 + ⟪f, K f⟫_ℝ ≤ q f) (hK : IsCompactOperator K)
    (e : ℕ → H) (he : Orthonormal ℝ e) (heS : ∀ n, e n ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 2 - ε ≤ q (e n) := by
  apply eventually_atTop.mp
  by_contra h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨s, hs, hKs⟩ := hK.image_closedBall_subset_compact 1
  have hmem (n : ℕ) : K (e (φ n)) ∈ s :=
    hKs ⟨e (φ n), by simp [Metric.mem_closedBall, he.norm_eq_one], rfl⟩
  obtain ⟨x, _, ψ, hψ, hlim⟩ := hs.tendsto_subseq hmem
  have hsq : Tendsto (fun n => ‖⟪e n, x⟫_ℝ‖ ^ 2) atTop (𝓝 0) :=
    (he.inner_products_summable x).tendsto_atTop_zero
  have hnorm : Tendsto (fun n => ‖⟪e n, x⟫_ℝ‖) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_sq (fun _ => norm_nonneg _) hsq
  have hhalf : 0 < ε / 2 := by positivity
  have hsmall : ∀ᶠ n in atTop, ‖⟪e (φ (ψ n)), x⟫_ℝ‖ < ε / 2 :=
    (tendsto_order.mp (hnorm.comp (hφ.comp hψ).tendsto_atTop)).2 _ hhalf
  have hclose : ∀ᶠ n in atTop, dist (K (e (φ (ψ n)))) x < ε / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim _ hhalf)
  obtain ⟨n, hnsmall, hnclose⟩ := (hsmall.and hclose).exists
  have herror := norm_inner_le_norm (𝕜 := ℝ) (e (φ (ψ n))) (K (e (φ (ψ n))) - x)
  rw [he.norm_eq_one, one_mul, ← dist_eq_norm, inner_sub_right, Real.norm_eq_abs] at herror
  have hleft := (abs_lt.mp (herror.trans_lt hnclose)).1
  have hright := (abs_lt.mp (by simpa only [Real.norm_eq_abs] using hnsmall :
    |⟪e (φ (ψ n)), x⟫_ℝ| < ε / 2)).1
  have hform := hdom (e (φ (ψ n))) (heS _)
  rw [he.norm_eq_one] at hform
  exact hbad (ψ n) (by linarith only [hform, hleft, hright])

/-- The inverse bound on the form domain and the eventual floor on orthonormal sequences. -/
theorem friedrichs_lower_form_coercivity
    (q : H → ℝ) (S : Submodule ℝ H) (K : H →L[ℝ] H)
    (hdom : ∀ f ∈ S, 2 * ‖f‖ ^ 2 + ⟪f, K f⟫_ℝ ≤ q f) :
    (∀ (f g : H) (lambda₀ : ℝ), f ∈ S → 0 < lambda₀ → lambda₀ * ‖f‖ ^ 2 ≤ q f →
      q f ≤ ‖f‖ * ‖g‖ → ‖f‖ ≤ lambda₀⁻¹ * ‖g‖) ∧
    (IsCompactOperator K → ∀ (e : ℕ → H), Orthonormal ℝ e → (∀ n, e n ∈ S) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 2 - ε ≤ q (e n)) := by
  refine ⟨?_, compact_form_eventually_ge q S K hdom⟩
  intro f g lambda₀ _ hlambda hfloor hupper
  rw [← div_eq_inv_mul]
  exact le_div_of_mul_sq_le_mul _ _ _ hlambda (norm_nonneg f) (norm_nonneg g) (hfloor.trans hupper)

end InnerProduct

/-- Two-particle Agmon exponent margins. -/
theorem agmon_two_particle_hs_exponent_margins
    (α₁ α₂ αlow : ℝ) (hlow : 0 < αlow)
    (h₁ : αlow < 3 / 2 * α₁) (h₂ : αlow < 2 * α₂) (h₃ : αlow < α₂ + α₁ / 2) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      0 < 4 * (1 - δ) * α₁ - 2 * (αlow + ε) ∧
      0 < 4 * (1 - δ) * α₂ - 2 * (αlow + ε) ∧
      0 < 4 * (1 - δ) * α₂ + 2 * (1 - δ) * α₁ - 4 * (αlow + ε) ∧
      0 < 6 * (1 - δ) * α₁ - 4 * (αlow + ε) := by
  let A := min (min (2 * α₁) (2 * α₂)) (min (α₂ + α₁ / 2) (3 / 2 * α₁))
  have hA : αlow < A := lt_min (lt_min (by linarith) h₂) (lt_min h₃ h₁)
  have hApos : 0 < A := hlow.trans hA
  let ε := (A - αlow) / 4
  let δ := ε / A
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ : 0 < δ := div_pos hε hApos
  have hδ₁ : δ < 1 := (div_lt_one hApos).2 (by dsimp [ε]; linarith)
  have hscale : (1 - δ) * A = A - ε := by
    dsimp [δ]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hApos.ne']
  have hmarg : αlow + ε < (1 - δ) * A := by
    rw [hscale]
    dsimp [ε]
    linarith
  have hscaled {a : ℝ} (ha : A ≤ a) : αlow + ε < (1 - δ) * a :=
    hmarg.trans_le (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hδ₁.le))
  have ha₁ := hscaled ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ := hscaled ((min_le_left _ _).trans (min_le_right _ _))
  have ha₃ := hscaled ((min_le_right _ _).trans (min_le_left _ _))
  have ha₄ := hscaled ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, ε, hδ, hδ₁, hε, ?_, ?_, ?_, ?_⟩
  · nlinarith only [ha₁]
  · nlinarith only [ha₂]
  · nlinarith only [ha₃]
  · nlinarith only [ha₄]

/-- The spin-singlet Agmon exponent margin is unconditional when `αlow = α₁ ≤ α₂`. -/
theorem agmon_two_electron_singlet_unconditional
    (α₁ α₂ αlow : ℝ) (h₁ : 0 < α₁) (h₁₂ : α₁ ≤ α₂) (hlow : αlow = α₁) :
    0 < αlow ∧ αlow < 3 / 2 * α₁ ∧ αlow < 2 * α₂ ∧ αlow < α₂ + α₁ / 2 := by
  subst αlow
  exact ⟨h₁, by linarith, by linarith, by linarith⟩

private theorem tendsto_inv_pow_mul_exp (n : ℕ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun R : ℝ => c * (R ^ n)⁻¹ * Real.exp (b * R)) atTop atTop := by
  simpa [Real.rpow_natCast, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using
    (tendsto_exp_mul_div_rpow_atTop (n : ℝ) b hb).const_mul_atTop hc

/-- Nodal-plane exponential blow-up limits. -/
theorem nodal_plane_exponential_blowup
    (α₁ α₂ ε c : ℝ) (hα : α₂ < α₁) (_hε : 0 < ε) (hsmall : ε < (α₁ - α₂) / 4)
    (hc : 0 < c) :
    Tendsto (fun R : ℝ => c * (R ^ 4)⁻¹ * Real.exp (2 * (α₁ - α₂ - 2 * ε) * R))
        atTop atTop ∧
      Tendsto (fun R : ℝ => c * R⁻¹ * Real.exp ((1 / 2) * (α₁ - α₂ - 2 * ε) * R))
        atTop atTop := by
  have hrate : 0 < α₁ - α₂ - 2 * ε := by linarith only [hα, hsmall]
  exact ⟨tendsto_inv_pow_mul_exp 4 _ c (by positivity) hc,
    by simpa only [pow_one] using
      tendsto_inv_pow_mul_exp 1 ((1 / 2) * (α₁ - α₂ - 2 * ε)) c (by positivity) hc⟩

/-- `L^p` norm bound for the Moreau–Yosida regularization. -/
theorem moreau_yosida_lp_norm_bound
    {E : Type*} [NormedAddCommGroup E] (J : E → ℝ) (vstar vε : E)
    (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) (hstar : ∀ v, J v ≤ J vstar)
    (hmax : ∀ v, J v - (ε / p) * ‖v‖ ^ p ≤ J vε - (ε / p) * ‖vε‖ ^ p) :
    ‖vε‖ ≤ ‖vstar‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
  apply le_of_mul_le_mul_left _ (div_pos hε hp)
  linarith only [hmax vstar, hstar vε]

/-- Weak convergence plus norm boundedness gives strong `L^p` convergence. -/
theorem moreau_yosida_lp_strong_convergence_from_weak_and_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : ℕ → H) (vstar : H)
    (hweak : ∀ y : H, Tendsto (fun n => ⟪v n, y⟫_ℝ) atTop (𝓝 ⟪vstar, y⟫_ℝ))
    (hnorm : ∀ n, ‖v n‖ ≤ ‖vstar‖) :
    Tendsto (fun n => ‖v n - vstar‖) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => 2 * ‖vstar‖ ^ 2 - 2 * ⟪v n, vstar⟫_ℝ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 2 * ‖vstar‖ ^ 2 - 2 * ⟪v n, vstar⟫_ℝ) atTop
        (𝓝 (2 * ‖vstar‖ ^ 2 - 2 * ⟪vstar, vstar⟫_ℝ)) :=
      tendsto_const_nhds.sub ((hweak vstar).const_mul 2)
    rwa [real_inner_self_eq_norm_sq, sub_self] at hlim
  have hsq : Tendsto (fun n => ‖v n - vstar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hupper
    rw [norm_sub_sq_real]
    have h := pow_le_pow_left₀ (norm_nonneg (v n)) (hnorm n) 2
    linarith only [h]
  exact tendsto_zero_of_tendsto_sq (fun _ => norm_nonneg _) hsq

/-- Connectedness and absence of boundary points give inclusion in an open set. -/
theorem connected_clopen_surjectivity {X : Type*} [TopologicalSpace X]
    (O V : Set X) (hO : IsConnected O) (hV : IsOpen V) (hOV : (O ∩ V).Nonempty)
    (hfrontier : O ∩ frontier V = ∅) : O ⊆ V := by
  refine hO.isPreconnected.subset_of_closure_inter_subset hV hOV ?_
  intro x hx
  by_contra hxV
  have hxfrontier : x ∈ O ∩ frontier V := ⟨hx.2, hx.1, by simpa [hV.interior_eq]⟩
  simp [hfrontier] at hxfrontier

/-- The homeomorphism onto the image has the given map as its forward map. -/
theorem global_diffeo_from_local_homeo_and_injective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (U : Set X) (f : X → Y)
    (hinj : Set.InjOn f U) (hlocal : IsLocalHomeomorph (U.domRestrict f)) :
    IsOpen (f '' U) ∧ ∃ e : U ≃ₜ f '' U, ∀ x : U, (e x : Y) = f x := by
  have hemb := hlocal.isOpenEmbedding_of_injective (Set.injOn_iff_injective.mp hinj)
  have hrange := Set.range_domRestrict f U
  refine ⟨hrange ▸ hemb.isOpen_range, ?_⟩
  exact ⟨hemb.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), fun _ => rfl⟩

end FormalChemResearch.CoulombHKVRep.Analysis.GlobalOpen
