module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Set
open scoped ContDiff
noncomputable section

/-- The top of ℕ∞ gives smoothness. The top of WithTop ℕ∞ would impose analyticity. -/
def radialTests (𝕂 : Type) [RCLike 𝕂] : Submodule 𝕂 (ℝ → 𝕂) where
  carrier := {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ u 0 = 0}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, rfl⟩
  add_mem' := by
    rintro u v ⟨hu, hu', hu0⟩ ⟨hv, hv', hv0⟩
    exact ⟨hu.add hv, hu'.add hv', by simp [hu0, hv0]⟩
  smul_mem' := by
    rintro c u ⟨hu, hu', hu0⟩
    exact ⟨hu.const_smul c, hu'.comp_left (g := (c • ·)) (smul_zero c), by simp [hu0]⟩

abbrev RadialTestReal := radialTests ℝ
abbrev RadialTestComplex := radialTests ℂ

def radialPotential (Z β : ℝ) (S : ℝ → ℝ) (ell : ℕ) (τ r : ℝ) : ℝ :=
  ell * ((ell : ℝ) + 1) / (2 * r^2) - Z * β / (r * (β + r^2)) -
    r^2 / (2 * (β + r^2)^2) + (S r - τ) / (β + r^2)

def radialDensity {𝕂 : Type} [RCLike 𝕂] (Z β : ℝ) (S : ℝ → ℝ)
    (ell : ℕ) (τ : ℝ) (u : ℝ → 𝕂) (r : ℝ) : ℝ :=
  ‖deriv u r‖^2 / 2 + radialPotential Z β S ell τ r * ‖u r‖^2

def radialFormReal (Z β : ℝ) (S : ℝ → ℝ) (ell : ℕ) (τ : ℝ) (u : RadialTestReal) : ℝ :=
  ∫ r in Ioi (0 : ℝ), radialDensity Z β S ell τ u.val r

def radialFormComplex (Z β : ℝ) (S : ℝ → ℝ) (ell : ℕ) (τ : ℝ) (u : RadialTestComplex) : ℝ :=
  ∫ r in Ioi (0 : ℝ), radialDensity Z β S ell τ u.val r

variable {Z β : ℝ} {S : ℝ → ℝ} {ell : ℕ} {τ : ℝ}

/-- On the positive axis replace u by r times its continuous divided difference.
This absorbs both inverse powers of r, including the centrifugal singularity. -/
theorem radialDensity_integrableOn {𝕂 : Type} [RCLike 𝕂] (hβ : 0 < β) (hS : Continuous S)
    (u : radialTests 𝕂) :
    IntegrableOn (radialDensity Z β S ell τ u.val) (Ioi 0) := by
  obtain ⟨hu, hc, h0⟩ := u.property
  have hd : Continuous (deriv u.val) := hu.continuous_deriv (by simp)
  have hs : Continuous (dslope u.val 0) :=
    continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨hu.continuous.continuousOn, hu.differentiable (by simp) 0⟩)
  let V := fun r : ℝ => ell * ((ell : ℝ) + 1) / 2 - Z * β * r / (β + r^2) -
    r^4 / (2 * (β + r^2)^2) + (S r - τ) * r^2 / (β + r^2)
  have hV : Continuous V := by
    unfold V
    fun_prop (disch := intros; positivity)
  let F := fun r : ℝ => ‖deriv u.val r‖^2 / 2 + V r * ‖dslope u.val 0 r‖^2
  have hF : Continuous F := ((hd.norm.pow 2).div_const 2).add (hV.mul (hs.norm.pow 2))
  have hcF : HasCompactSupport F := by
    refine HasCompactSupport.intro ((hc.isCompact.union hc.deriv.isCompact).insert 0) ?_
    intro x hx
    simp only [mem_insert_iff, mem_union, not_or] at hx
    simp [F, dslope_of_ne _ hx.1, slope_def_module, h0,
      image_eq_zero_of_notMem_tsupport hx.2.1, image_eq_zero_of_notMem_tsupport hx.2.2]
  refine (hF.integrable_of_hasCompactSupport (μ := volume) hcF).integrableOn.congr_fun ?_
    measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  have he : ‖u.val r‖ = r * ‖dslope u.val 0 r‖ := by
    simpa [h0, norm_smul, abs_of_pos hr] using
      (congrArg norm (sub_smul_dslope u.val 0 r)).symm
  have ha : 0 < β + r^2 := by positivity
  dsimp only [F, V, radialDensity, radialPotential]
  rw [he]
  field_simp

def radialPart (p : ℂ →L[ℝ] ℝ) (u : RadialTestComplex) : RadialTestReal :=
  ⟨p ∘ u.val, p.contDiff.comp u.property.1, u.property.2.1.comp_left (map_zero p),
    by simp [u.property.2.2]⟩

abbrev radialRe := radialPart Complex.reCLM
abbrev radialIm := radialPart Complex.imCLM

theorem radialFormComplex_eq_add (hβ : 0 < β) (hS : Continuous S) (u : RadialTestComplex) :
    radialFormComplex Z β S ell τ u =
      radialFormReal Z β S ell τ (radialRe u) + radialFormReal Z β S ell τ (radialIm u) := by
  unfold radialFormReal radialFormComplex
  rw [← integral_add (radialDensity_integrableOn hβ hS (radialRe u))
    (radialDensity_integrableOn hβ hS (radialIm u))]
  apply integral_congr_ae
  filter_upwards with r
  have hd (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p u).val r = p (deriv u.val r) :=
    (p.hasFDerivAt.comp_hasDerivAt r
      ((u.property.1.differentiable (by simp) r).hasDerivAt)).deriv
  simp only [radialDensity, radialRe, radialIm, hd, Complex.sq_norm,
    Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  simp only [radialPart, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring


/-- Suprema are over finite-dimensional negative subspaces only. -/
def negIndexReal (Q : RadialTestReal → ℝ) : ℕ∞ :=
  ⨆ (V : Submodule ℝ RadialTestReal) (_ : FiniteDimensional ℝ V)
    (_ : ∀ x : V, x ≠ 0 → Q x.val < 0), (Module.finrank ℝ V : ℕ∞)

def negIndexComplex (Q : RadialTestComplex → ℝ) : ℕ∞ :=
  ⨆ (V : Submodule ℂ RadialTestComplex) (_ : FiniteDimensional ℂ V)
    (_ : ∀ x : V, x ≠ 0 → Q x.val < 0), (Module.finrank ℂ V : ℕ∞)

theorem negIndexComplex_le_of_kernel {k : ℕ} {Q : RadialTestComplex → ℝ}
    (T : RadialTestComplex →ₗ[ℂ] (Fin k → ℂ)) (h : ∀ u, T u = 0 → 0 ≤ Q u) :
    negIndexComplex Q ≤ k := by
  refine iSup_le fun V => iSup_le fun _ => iSup_le fun hV => ?_
  have hi : Function.Injective (T.comp V.subtype) := by
    intro x y hxy
    change T x.val = T y.val at hxy
    by_contra hn
    have hz : T (x - y : V).val = 0 := by
      change T (x.val - y.val) = 0
      rw [map_sub, hxy, sub_self]
    exact (h _ hz).not_gt (hV _ (sub_ne_zero.mpr hn))
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  exact_mod_cast hd

def complexifyRadialMap {k : ℕ} (T : RadialTestReal →ₗ[ℝ] (Fin k → ℝ)) :
    RadialTestComplex →ₗ[ℂ] (Fin k → ℂ) where
  toFun u i := ⟨T (radialRe u) i, T (radialIm u) i⟩
  map_add' u v := by
    have h (p : ℂ →L[ℝ] ℝ) : radialPart p (u + v) = radialPart p u + radialPart p v :=
      Subtype.ext (funext fun _ => map_add p _ _)
    funext i
    simp only [radialRe, radialIm, h, map_add, Pi.add_apply]
    rfl
  map_smul' c u := by
    have h₁ : radialRe (c • u) = c.re • radialRe u - c.im • radialIm u := by
      apply Subtype.ext
      funext r
      exact Complex.mul_re c (u.val r)
    have h₂ : radialIm (c • u) = c.re • radialIm u + c.im • radialRe u := by
      apply Subtype.ext
      funext r
      exact Complex.mul_im c (u.val r)
    funext i
    simp only [h₁, h₂, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    apply Complex.ext
    · rw [Complex.mul_re]
    · rw [Complex.mul_im]

theorem negIndexComplex_le_of_real_kernel {k : ℕ}
    {QR : RadialTestReal → ℝ} {QC : RadialTestComplex → ℝ}
    (hsplit : ∀ u, QC u = QR (radialRe u) + QR (radialIm u))
    (T : RadialTestReal →ₗ[ℝ] (Fin k → ℝ)) (h : ∀ u, T u = 0 → 0 ≤ QR u) :
    negIndexComplex QC ≤ k := by
  apply negIndexComplex_le_of_kernel (complexifyRadialMap T)
  intro u hu
  rw [hsplit]
  exact add_nonneg (h _ (funext fun i => congrArg Complex.re (congrFun hu i)))
    (h _ (funext fun i => congrArg Complex.im (congrFun hu i)))

theorem negIndexComplex_mono_ell {ell₀ : ℕ} (hβ : 0 < β) (hS : Continuous S) (he : ell₀ ≤ ell) :
    negIndexComplex (radialFormComplex Z β S ell τ) ≤
      negIndexComplex (radialFormComplex Z β S ell₀ τ) := by
  have hle (u : RadialTestComplex) :
      radialFormComplex Z β S ell₀ τ u ≤ radialFormComplex Z β S ell τ u := by
    refine setIntegral_mono_on (radialDensity_integrableOn hβ hS u)
      (radialDensity_integrableOn hβ hS u) measurableSet_Ioi ?_
    intro r _
    unfold radialDensity radialPotential
    gcongr
  refine iSup_le fun V => iSup_le fun hfd => iSup_le fun hV => ?_
  exact le_iSup_of_le V (le_iSup_of_le hfd (le_iSup_of_le
    (fun x hx => (hle x.val).trans_lt (hV x hx)) le_rfl))

end
end AtomicIonization.Unconditional
