module

public import FormalChem.QuantumChemistry.VirialTheorem

public import FormalChemResearch.UniversalIonization.Spectral.RealEigenstate
public import FormalChemResearch.UniversalIonization.Spectral.RealFluorineExterior
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenFilling

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open OAI.CoulombAtom RealHamiltonian Filter
open scoped InnerProductSpace Topology

noncomputable section
variable {N : ℕ}

attribute [local irreducible] H E fermionGraph fermionGraphValue graphFormVector
  graphComponent coulombFormOperator energy formEnergy

set_option maxHeartbeats 650000 in
/-- Below threshold, choose a minimizer. At threshold, the given eigenvalue
is squeezed between the two equal spectral bottoms. -/
private theorem ground_graph_pair {Z : ℕ} (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (h : HasEigenLeThreshold Z N) :
    ∃ u : fermionSpace N, ‖u‖ ^ 2 = 1 ∧ (u, (E Z N : ℂ) • u) ∈ (H Z N).graph := by
  rcases (real_hvz_mono Z N hN).lt_or_eq with hg | hg
  · obtain ⟨_, F, _, _, _, hn, hp, _⟩ := strict_binding_ground_state Z hZ N hN hg
    exact ⟨fermionGraphValue N F, hn, hp⟩
  obtain ⟨e, he, F, hn, hw⟩ := normalized_threshold_eigenstate h
  have hp : (fermionGraphValue N F, (e : ℂ) • fermionGraphValue N F) ∈ (H Z N).graph := by
    refine (H_graph Z N _ _).mpr ⟨F, rfl, fun G => ?_⟩
    exact (hw G).trans (inner_smul_right (fermionGraphValue N G) (fermionGraphValue N F) (e : ℂ)).symm
  have hne : fermionGraphValue N F ≠ 0 := by
    intro hz
    simp [hz] at hn
  have heq := le_antisymm (eigenvalue_ge_E hne hp) (he.trans_eq hg.symm)
  exact ⟨fermionGraphValue N F, hn, heq.symm ▸ hp⟩

set_option maxHeartbeats 650000 in
theorem normalized_threshold_ground_state {Z : ℕ} (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (h : HasEigenLeThreshold Z N) :
    ∃ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
      WeakEigen Z (E Z N) F ∧ E Z N ≤ E Z (N - 1) ∧
      formEnergy Z (graphFormVector F) = E Z N ∧
      formEnergy Z (graphFormVector F) = energy Z N ∧
      formMass (graphFormVector F) = 1 ∧ SobolevFermion (graphFormVector F) := by
  obtain ⟨u, hn, hp⟩ := ground_graph_pair hZ hN h
  obtain ⟨F, hv, hw⟩ := (H_graph Z N _ _).mp hp
  have he : formEnergy Z (graphFormVector F) = E Z N := by
    rw [← coulombFormOperator_inner, hw F, hv]
    exact (inner_real_smul_self u (E Z N)).trans (by rw [hn, mul_one])
  refine ⟨F, hv ▸ hn, ?_, real_hvz_mono Z N hN, he, he.trans (E_eq_variational Z N),
    ?_, graphFormVector_sobolev F⟩
  · intro G
    rw [hv]
    exact (hw G).trans (inner_smul_right (fermionGraphValue N G) u (E Z N : ℂ))
  · simp only [formMass, graphFormVector_value_eq, graph_mass_integral, hv, hn]

open Fluorine in
private theorem dilation_lower {Z : ℝ} (hZ : 0 ≤ Z) (hN : 1 ≤ N)
    {u : FormVector N} (hu : SobolevFermion u) (hm : formMass u = 1)
    (he : formEnergy Z u = energy Z N) {c : ℝ} (hc : 0 < c) :
    formKinetic u + (formRepulsion u - Z * formNuclear u) ≤
      c ^ 2 * formKinetic u + c * (formRepulsion u - Z * formNuclear u) := by
  have hi := inv_pos.mpr hc
  have h := (dilateForm_sobolev hi hu).energy_mul_mass_le hZ
  rw [← he, formEnergy_parts, dilateForm_mass hi, hm, mul_one, formEnergy_parts,
    dilateForm_kinetic hi hN, dilateForm_nuclear hi hN, dilateForm_repulsion hi hN,
    pow_sub₀ _ hi.ne' (show 2 ≤ 3 * N by omega),
    pow_sub₀ _ hi.ne' (show 1 ≤ 3 * N by omega), pow_one,
    ← inv_pow, inv_inv] at h
  apply le_of_mul_le_mul_right _ (pow_pos hi (3 * N))
  linarith only [h]

private theorem quadratic_stationary (T W : ℝ)
    (h : ∀ c : ℝ, 0 < c → T + W ≤ c ^ 2 * T + c * W) : 2 * T + W = 0 := by
  have hm : IsLocalMin (FormalChem.QuantumChemistry.VirialTheorem.scaledEnergy (-1) T W) 1 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with c hc
    simpa only [FormalChem.QuantumChemistry.VirialTheorem.scaledEnergy, neg_neg,
      Real.rpow_one, one_pow, one_mul] using h c hc
  have hd := FormalChem.QuantumChemistry.VirialTheorem.scaledEnergy_hasDerivAt (-1) T W
  rw [hm.hasDerivAt_eq_zero hd] at hd
  exact (FormalChem.QuantumChemistry.VirialTheorem.coulomb_identities hd).1

/-- The normalized Rayleigh quotient is stationary at unit dilation. -/
theorem ground_state_virial {Z : ℝ} (hZ : 0 ≤ Z) (hN : 1 ≤ N) {F : fermionGraph N}
    (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) :
    2 * formKinetic (graphFormVector F) + formRepulsion (graphFormVector F) =
      Z * formNuclear (graphFormVector F) := by
  have h := quadratic_stationary _ _ fun _ hc =>
    dilation_lower hZ hN (graphFormVector_sobolev F) hm he hc
  linarith only [h]

theorem ground_state_virial_filling {Z : ℝ} (hZ : 0 < Z) (hN : 1 ≤ N) {F : fermionGraph N}
    (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) :
    Z / 3 * formNuclear (graphFormVector F) + formRepulsion (graphFormVector F) ≤
      (8 / 9 : ℝ) * (11449 / 10000) * Z ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hf := real_hydrogen_shell_filling hN (graphFormVector_sobolev F)
    (lam := 2 / 3 * Z) (by positivity)
  rw [hm] at hf
  linarith only [hf, ground_state_virial hZ.le hN hm he]

end
end AtomicIonization.Unconditional
