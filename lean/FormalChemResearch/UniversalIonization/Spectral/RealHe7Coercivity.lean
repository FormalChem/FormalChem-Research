module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Reduction
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7AngularDensity
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Decompose

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian HeSpatial MeasureTheory

attribute [local irreducible] qZ E corr

/-- Both terms use the same neutral ground state and its projected moments. -/
theorem real_he3_scalar_coercivity :
    ∀ ψ : TriH, alt ψ → ∃ (u : H1) (f : OrbH) (η : TriH),
      Ground u ∧ perpZ 2 (v1 f) ∧ remOrth 2 u η ∧ ψ = addUp u f + η ∧
      (43/5000 : ℝ) * gradSq f +
        (7161428250691/1000000000000000 : ℝ) * ‖v3 η‖^2 ≤ qZ 2 ψ := by
  obtain ⟨φ, hφ, ht, hx, hr, _⟩ := real_he_projected_moments
  have h : Good φ := ⟨hφ, ht, hx, hr⟩
  obtain ⟨u, hu⟩ := hφ.coreBound
  have hg : Ground u := ⟨hu.1, by simpa only [Nat.cast_ofNat] using hu.2.2.1⟩
  have hT : 0 ≤ Tφ 2 φ := by
    have hm : 0 ≤ waveMass (residualZ (2 : ℕ) φ) := integral_nonneg fun _ => sq_nonneg _
    unfold Tφ
    positivity
  have hT' : Tφ 2 φ ≤ 819/800 := by
    rw [Tφ, Nat.cast_ofNat, he_residual_mass hu]
    linarith only [ht]
  have hδ : (7161428250691/1000000000000000 : ℝ) ≤ -(9269/3200 : ℝ) - E 2 2 := by
    linarith only [real_he_22_upper]
  intro ψ hψ
  obtain ⟨f, η, hf, hη, rfl⟩ := core_valence_two hu ht ψ hψ
  refine ⟨u, f, η, hg, hf, hη, rfl, ?_⟩
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hδ (sq_nonneg _)))
    (tri_reduction φ u h hu.2.2.2 η f hη hf)
  have hgrad : 0 ≤ gradSq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := mul_le_mul (angular_h1 f hf) hT' hT (by positivity)
  linarith only [hc]

end AtomicIonization.Unconditional
