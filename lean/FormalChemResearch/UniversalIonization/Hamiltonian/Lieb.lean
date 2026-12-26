module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Sector
public import FormalChemResearch.UniversalIonization.Hamiltonian.Charge
public import FormalChemResearch.UniversalIonization.Hamiltonian.PairLimit

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open OAI.CoulombAtom
open scoped InnerProductSpace

attribute [local irreducible] H E energy formEnergy fermionGraph fermionGraphValue
  coulombFormOperator graphFormVector

set_option maxHeartbeats 650000 in
theorem real_lieb_bound (Z N : ℕ) (hZ : 1 ≤ Z) (hN : (2 * Z + 1 : ℝ) ≤ N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hplateau := energy_eq_at_lieb_bound Z N hZ hN
  refine ⟨hplateau, ?_⟩
  rintro ⟨e, he, u, hu, hgraph⟩
  have hground := (eigenvalue_ge_E hu hgraph).antisymm (he.trans hplateau.ge)
  have h3 : 3 ≤ N := by
    have h1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    exact_mod_cast (show (3 : ℝ) ≤ N by linarith)
  cases N with
  | zero => omega
  | succ n =>
    let a : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
    have hn : ‖a • u‖ ^ 2 = 1 := by simp [a, norm_smul, hu]
    have hv := (H Z (n+1)).graph.smul_mem a hgraph
    change (a • u, a • (e : ℂ) • u) ∈ (H Z (n+1)).graph at hv
    rw [smul_comm a (e : ℂ)] at hv
    obtain ⟨F, hvF, hF⟩ := (H_graph Z (n+1) (a • u) ((e : ℂ) • a • u)).mp hv
    have hm : ‖fermionGraphValue (n+1) F‖ ^ 2 = 1 := hvF ▸ hn
    have henergy : formEnergy (Z : ℝ) (graphFormVector F) = energy Z (n+1) := by
      calc
        _ = (⟪F, coulombFormOperator Z (n+1) F⟫_ℂ).re :=
          (coulombFormOperator_inner (Z : ℝ) (n+1) F).symm
        _ = (⟪fermionGraphValue (n+1) F, (e : ℂ) • a • u⟫_ℂ).re := congrArg Complex.re (hF F)
        _ = (⟪a • u, (e : ℂ) • a • u⟫_ℂ).re := congrArg
          (fun x : fermionSpace (n+1) => (⟪x, (e : ℂ) • a • u⟫_ℂ).re) hvF
        _ = e * ‖a • u‖ ^ 2 := inner_real_smul_self (a • u) e
        _ = e := (congrArg (e * ·) hn).trans (mul_one e)
        _ = _ := hground.symm.trans (E_eq_variational Z (n+1))
    exact (not_lt_of_ge hN) (ground_particle_lt (Nat.cast_nonneg Z) h3 F hm henergy)

end AtomicIonization.RealHamiltonian
