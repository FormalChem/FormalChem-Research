module

public import FormalChemResearch.UniversalIonization.SecondPeriod.FluorineExteriorCert

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.FluorineExterior

open Finset MeasureTheory Set
open scoped BigOperators

noncomputable section

def evaluateNodes : RadialState →ₗ[ℝ] (Fin 768 → ℝ) where
  toFun fg := samples fg.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evaluateNodes_apply (x : RadialState) :
    evaluateNodes x = samples x.val.1 := rfl

/-- Every strictly negative finite-dimensional subspace has dimension at most `m`. -/
def RadialIndexLE (ell : ℕ) (τ : ℝ) (m : ℕ) : Prop :=
  ∀ V : Submodule ℝ RadialState,
    (∀ x : V, x ≠ 0 → radialEnergy ell τ x < 0) → Module.finrank ℝ V ≤ m

private theorem finrank_le_of_compare
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (evaluation : E →ₗ[ℝ] F) (A : QuadraticForm ℝ F)
    (q : E → ℝ) (hcompare : ∀ x, A (evaluation x) ≤ q x)
    (V : Submodule ℝ E) (hV : ∀ x : V, x ≠ 0 → q x < 0) :
    Module.finrank ℝ V ≤ sigNeg A := by
  let T := evaluation.comp V.subtype
  have hneg (x : V) (hx : x ≠ 0) : A (T x) < 0 :=
    (hcompare x).trans_lt (hV x hx)
  have hinj : Function.Injective T := by
    refine (LinearMap.ker_eq_bot (f := T)).mp ?_
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hn := hneg x hne
    rw [LinearMap.mem_ker.mp hx, map_zero] at hn
    exact (lt_irrefl _ hn)
  rw [← LinearMap.finrank_range_of_inj hinj]
  apply le_sigNeg_of_negDef
  intro y hy
  obtain ⟨x, hxy⟩ := y.property
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    exact Subtype.ext (hxy.symm.trans (map_zero T))
  change 0 < -A y.val
  rw [← hxy]
  exact neg_pos.mpr (hneg x hx)

set_option maxRecDepth 4096 in
theorem radial_index_of_certificate {ell : ℕ} {τ : ℚ} {m : ℕ}
    (hτ : (τ : ℝ) ≤ -1813/1000) (cert : SturmCertificate ell τ m) :
    RadialIndexLE ell τ m := by
  intro V hV
  rw [← cert.inertia]
  refine finrank_le_of_compare (E := RadialState) (F := Fin 768 → ℝ)
    evaluateNodes (comparisonMatrix ell τ) (radialEnergy ell (τ : ℝ)) ?_ V hV
  intro x
  rw [evaluateNodes_apply]
  exact exterior_matrix_comparison (ell := ell) (τ := τ) hτ cert.cells x

theorem radial_index_mono_ell {ell₀ ell m : ℕ} {τ : ℝ}
    (hell : ell₀ ≤ ell) (h : RadialIndexLE ell₀ τ m) : RadialIndexLE ell τ m := by
  intro V hV
  apply h V
  intro x hx
  refine lt_of_le_of_lt ?_ (hV x hx)
  unfold radialEnergy
  apply integral_mono_ae (radialDensity_integrable ell₀ τ x) (radialDensity_integrable ell τ x)
  apply ae_of_all
  intro r
  unfold radialDensity
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (potential_mono_ell hell r) _) (sq_nonneg _)) _

structure ExteriorIndexBounds : Prop where
  s_ground : RadialIndexLE 0 (-8683/1000) 0
  s_second : RadialIndexLE 0 (-2594/1000) 1
  s_floor : RadialIndexLE 0 (-1813/1000) 2
  p_ground : RadialIndexLE 1 (-4857/1000) 0
  p_floor : RadialIndexLE 1 (-1813/1000) 1
  higher_floor : ∀ ell : ℕ, 2 ≤ ell → RadialIndexLE ell (-1813/1000) 0

theorem exterior_index_bounds : ExteriorIndexBounds := by
  have hs := radial_index_of_certificate (by norm_num) s_ground_certificate
  have hs' := radial_index_of_certificate (by norm_num) s_second_certificate
  have hs'' := radial_index_of_certificate (by norm_num) s_floor_certificate
  have hp := radial_index_of_certificate (by norm_num) p_ground_certificate
  have hp' := radial_index_of_certificate (by norm_num) p_floor_certificate
  have hd := radial_index_of_certificate (by norm_num) d_floor_certificate
  push_cast at hs hs' hs'' hp hp' hd
  exact ⟨hs, hs', hs'', hp, hp', fun _ hell => radial_index_mono_ell hell hd⟩

/-- An ordered family of scalar levels and its finite orthonormal spectral spans.
The span condition is the quadratic-form identity for a channel eigenbasis. -/
structure RadialLevels where
  energy : ℕ → ℕ → ℝ
  mono : ∀ ell, Monotone (energy ell)
  span : ∀ ell n, ∃ T : (Fin (n+1) → ℝ) →ₗ[ℝ] RadialState,
    Function.Injective T ∧ ∀ τ : ℝ, ∀ c : Fin (n+1) → ℝ,
      radialEnergy ell τ (T c) = ∑ i : Fin (n+1), (energy ell i - τ)*(c i)^2

theorem radial_level_lower (levels : RadialLevels) {ell n m : ℕ} {τ : ℝ}
    (h : RadialIndexLE ell τ m) (hn : m ≤ n) : τ ≤ levels.energy ell n := by
  by_contra! hlt
  obtain ⟨T, hT, hdiag⟩ := levels.span ell n
  have hneg (x : LinearMap.range T) (hx : x ≠ 0) : radialEnergy ell τ x < 0 := by
    obtain ⟨c, hc⟩ := x.property
    have hc0 : ∃ j, c j ≠ 0 := by
      by_contra! hzero
      apply hx
      have hz : c = 0 := funext hzero
      exact Subtype.ext (hc.symm.trans (by rw [hz, map_zero]; rfl))
    obtain ⟨j, hj⟩ := hc0
    rw [← hc, hdiag τ c]
    have hcoeff (i : Fin (n+1)) : levels.energy ell i - τ < 0 :=
      sub_neg.mpr ((levels.mono ell (by omega : i.val ≤ n)).trans_lt hlt)
    have ht := sum_lt_sum (s := univ) (g := fun _ => (0 : ℝ))
      (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hcoeff i).le (sq_nonneg (c i)))
      ⟨j, mem_univ _, mul_neg_of_neg_of_pos (hcoeff j) (sq_pos_of_ne_zero hj)⟩
    simpa using ht
  have hdim := h (LinearMap.range T) hneg
  rw [LinearMap.finrank_range_of_inj hT, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- A spin orbital is labeled by its angular channel, radial rank (zero based),
and a spin-angular index smaller than the multiplicity for its channel. -/
structure Orbital where
  ell : ℕ
  radial : ℕ
  spinAngular : ℕ
  valid : spinAngular < 2*(2*ell+1)

private theorem occupation_card {N : ℕ} (pick : Fin N → Orbital) (hpick : Function.Injective pick)
    (ell n : ℕ) :
    (univ.filter fun i => (pick i).ell = ell ∧ (pick i).radial = n).card ≤ 2*(2*ell+1) := by
  rw [← card_range (2*(2*ell+1))]
  apply card_le_card_of_injOn (fun i => (pick i).spinAngular)
  · intro i hi
    have he := (mem_filter.mp hi).2.1
    exact mem_range.mpr (by simpa only [he] using (pick i).valid)
  · intro i hi j hj hs
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply hpick
    cases h₁ : pick i
    cases h₂ : pick j
    simp only [h₁, h₂] at hi' hj' hs
    congr <;> omega

def occupationDeficit {N : ℕ} (pick : Fin N → Orbital)
    (ell n : ℕ) (d : ℝ) (i : Fin N) : ℝ :=
  if (pick i).ell = ell ∧ (pick i).radial = n then d else 0

private theorem deficit_sum_ge {N : ℕ} (pick : Fin N → Orbital)
    (hpick : Function.Injective pick) (ell n : ℕ) (d : ℝ) (hd : d ≤ 0) :
    (2*(2*ell+1) : ℕ)*d ≤ ∑ i, occupationDeficit pick ell n d i := by
  simp only [occupationDeficit, ← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonpos_right _ hd
  exact_mod_cast occupation_card pick hpick ell n

/-- Any thirteen distinct spin-counted orbitals obey the bound, including the
thirteen lowest levels when selected in increasing order. -/
theorem fluorine_exterior_sum_ge (levels : RadialLevels) (counts : ExteriorIndexBounds)
    (pick : Fin 13 → Orbital) (hpick : Function.Injective pick) :
    (-11427/200 : ℝ) ≤ ∑ i, levels.energy (pick i).ell (pick i).radial := by
  let floor : ℝ := -1813/1000
  let s₀ : ℝ := -8683/1000 - floor
  let s₁ : ℝ := -2594/1000 - floor
  let p₀ : ℝ := -4857/1000 - floor
  have hpoint (i : Fin 13) :
      floor + occupationDeficit pick 0 0 s₀ i + occupationDeficit pick 0 1 s₁ i +
        occupationDeficit pick 1 0 p₀ i ≤ levels.energy (pick i).ell (pick i).radial := by
    generalize hE : (pick i).ell = ell
    generalize hR : (pick i).radial = n
    have heq : ∀ l k d, occupationDeficit pick l k d i = (if ell = l ∧ n = k then d else 0) := by
      intro l k d
      simp only [occupationDeficit, hE, hR]
    simp only [heq]
    rcases ell with _ | _ | ell
    · rcases n with _ | _ | n
      · simpa [floor, s₀] using radial_level_lower levels counts.s_ground (n := 0) (by omega)
      · simpa [floor, s₁] using radial_level_lower levels counts.s_second (n := 1) (by omega)
      · simpa [floor] using radial_level_lower levels counts.s_floor (n := n+2) (by omega)
    · rcases n with _ | n
      · simpa [floor, p₀] using radial_level_lower levels counts.p_ground (n := 0) (by omega)
      · simpa [floor] using radial_level_lower levels counts.p_floor (n := n+1) (by omega)
    · simpa [floor] using
        radial_level_lower levels (counts.higher_floor (ell+2) (by omega)) (n := n) (by omega)
  have hs₀ := deficit_sum_ge pick hpick 0 0 s₀ (by dsimp [s₀, floor]; norm_num)
  have hs₁ := deficit_sum_ge pick hpick 0 1 s₁ (by dsimp [s₁, floor]; norm_num)
  have hp₀ := deficit_sum_ge pick hpick 1 0 p₀ (by dsimp [p₀, floor]; norm_num)
  have hs := sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num [s₀, s₁, p₀, floor] at hs₀ hs₁ hp₀ hs
  linarith

theorem certified_fluorine_exterior_sum_ge (levels : RadialLevels)
    (pick : Fin 13 → Orbital) (hpick : Function.Injective pick) :
    (-11427/200 : ℝ) ≤ ∑ i, levels.energy (pick i).ell (pick i).radial :=
  fluorine_exterior_sum_ge levels exterior_index_bounds pick hpick

end
end AtomicIonization.SecondPeriod.FluorineExterior
