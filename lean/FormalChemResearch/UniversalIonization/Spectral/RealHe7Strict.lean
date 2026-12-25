module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Coercivity
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Spin

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian

attribute [local irreducible] qZ E formEnergy fermionGraphValue

private theorem he3_component (ψ : TriH) (hψ : alt ψ) :
    0 ≤ qZ 2 ψ ∧ (qZ 2 ψ ≤ 0 → v3 ψ = 0) := by
  obtain ⟨u, f, η, _, _, _, rfl, h⟩ := real_he3_scalar_coercivity ψ hψ
  have hg : 0 ≤ gradSq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨le_trans (by positivity) h, fun hq => ?_⟩
  have hz := h.trans hq
  have hf : f = 0 := orb_grad_zero (by linarith only [hz, hg, sq_nonneg ‖v3 η‖])
  have hη : ‖v3 η‖^2 = 0 := by linarith only [hz, hg, sq_nonneg ‖v3 η‖]
  rw [v3_add, addUp_val, hf, show v1 0 = 0 from rfl, map_zero, zero_add]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hη)

/-- Vanishing total shifted energy would force every ordered spin component
to vanish, including the components with three equal spins. -/
theorem real_he3_strict_form :
    ∀ F : fermionGraph 3, fermionGraphValue 3 F ≠ 0 →
      E 2 2 * ‖fermionGraphValue 3 F‖ ^ 2 < formEnergy 2 (graphFormVector F) := by
  intro F hF
  obtain ⟨ha, he, hm⟩ := spin_components 2 F
  rw [Nat.cast_ofNat] at he
  have hc (s : Spins 3) := he3_component _ (ha s)
  rw [← sub_pos, ← he]
  by_contra! h
  apply pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)
  rw [← hm]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hq := (Finset.single_le_sum (fun t _ => (hc t).1) hs).trans h
  rw [(hc s).2 hq, norm_zero, zero_pow (by decide)]

end AtomicIonization.Unconditional
